/-! # Data: keys, stores, indexes and cursors

Transcribes the "Keys", "Key generators", "Database operations" and cursor parts of w3c/IndexedDB `index.bs`
(30 Oct 2026). Everything here happens inside one transaction, one operation at a time.

JS values never get here. A stored value is a number standing for it, and the caller has already evaluated the
indexes' key paths. A number or date is an `Int` that orders exactly like the double: the double's bits
without the sign, negated for negative numbers. So -0 and 0 are the same key, and NaN can't occur. -/
namespace Idb.Data

inductive Key
  | num (n : Int)
  | date (n : Int)
  | str (units : List Nat)
  | bin (bytes : List Nat)
  | arr (keys : List Key)
  deriving Repr, Inhabited

def cmpList : List Nat → List Nat → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else cmpList as bs

def cmpInt (a b : Int) : Ordering := if a < b then .lt else if b < a then .gt else .eq

def Key.rank : Key → Nat | .num _ => 0 | .date _ => 1 | .str _ => 2 | .bin _ => 3 | .arr _ => 4

mutual
/-- "Compare two keys". -/
def cmp : Key → Key → Ordering
  | .num a, .num b => cmpInt a b
  | .date a, .date b => cmpInt a b
  | .str a, .str b => cmpList a b
  | .bin a, .bin b => cmpList a b
  | .arr a, .arr b => cmpKeys a b
  | a, b => if a.rank < b.rank then .lt else .gt
def cmpKeys : List Key → List Key → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | a :: as, b :: bs => match cmp a b with | .eq => cmpKeys as bs | o => o
end

def lt (a b : Key) : Bool := cmp a b == .lt
def eq (a b : Key) : Bool := cmp a b == .eq
def le (a b : Key) : Bool := !lt b a

structure Range where
  lower : Option Key := none
  upper : Option Key := none
  lowerOpen : Bool := false
  upperOpen : Bool := false
  deriving Repr, Inhabited

/-- "In a key range". -/
def Range.has (r : Range) (k : Key) : Bool :=
  (match r.lower with | none => true | some l => lt l k || (eq l k && !r.lowerOpen)) &&
  (match r.upper with | none => true | some u => lt k u || (eq u k && !r.upperOpen))

structure IndexDef where
  unique : Bool
  multi : Bool
  deriving Repr, Inhabited

/-- What an index's key path gave for a value: nothing usable, a key, or (multiEntry) a list of distinct subkeys. -/
inductive IndexKey | invalid | one (k : Key) | many (ks : List Key)
  deriving Repr, Inhabited

/-- An index record: its key, and as its value the primary key. -/
abbrev Entry := Key × Key

structure Index where
  spec : IndexDef
  records : List Entry := []
  deriving Repr, Inhabited

structure Store where
  generator : Option Nat := none            -- the key generator's current number
  records : List (Key × Nat) := []
  indexes : List Index := []
  deriving Repr, Inhabited

/-! ## Storing and deleting -/

def insertRecord (k : Key) (v : Nat) : List (Key × Nat) → List (Key × Nat)
  | [] => [(k, v)]
  | (k', v') :: rs => if lt k k' then (k, v) :: (k', v') :: rs else (k', v') :: insertRecord k v rs

def entryLt (a b : Entry) : Bool := lt a.1 b.1 || (eq a.1 b.1 && lt a.2 b.2)

def insertEntry (e : Entry) : List Entry → List Entry
  | [] => [e]
  | e' :: es => if entryLt e e' then e :: e' :: es else e' :: insertEntry e es

/-- "Delete records from an object store". -/
def Store.delete (s : Store) (r : Range) : Store :=
  { s with
    records := s.records.filter fun x => !r.has x.1
    indexes := s.indexes.map fun i => { i with records := i.records.filter fun e => !r.has e.2 } }

def only (k : Key) : Range := { lower := some k, upper := some k }

def IndexKey.keys : IndexKey → List Key | .invalid => [] | .one k => [k] | .many ks => ks

/-- The indexes' part of "store a record into an object store". `none` is a ConstraintError. -/
def storeInIndex (i : Index) (ik : IndexKey) (primary : Key) : Option Index :=
  if i.spec.unique && ik.keys.any (fun k => i.records.any fun e => eq e.1 k) then none
  else some { i with records := ik.keys.foldl (fun es k => insertEntry (k, primary) es) i.records }

def storeInIndexes : List Index → List IndexKey → Key → Option (List Index)
  | i :: is, ik :: iks, k => do return (← storeInIndex i ik k) :: (← storeInIndexes is iks k)
  | is, _, _ => some is

def intToFloat (n : Int) : Float :=
  if n < 0 then - Float.ofBits n.natAbs.toUInt64 else Float.ofBits n.natAbs.toUInt64
def natToKey (n : Nat) : Key := .num (Int.ofNat (Float.ofNat n).toBits.toNat)
def maxGenerated : Nat := 9007199254740992

/-- "Possibly update the key generator". -/
def updateGenerator (current : Nat) : Key → Nat
  | .num n =>
    let v := min (intToFloat n) (Float.ofNat maxGenerated)
    if v.floor ≥ Float.ofNat current then v.floor.toUInt64.toNat + 1 else current
  | _ => current

/-- "Store a record into an object store". `none` is a ConstraintError; the caller keeps the old store, so
everything is reverted, the key generator included. -/
def Store.put (s : Store) (key : Option Key) (v : Nat) (iks : List IndexKey) (noOverwrite : Bool) :
    Option (Store × Key) := do
  let (s, key) ← match key, s.generator with
    | none, some n => if n > maxGenerated then none else some ({ s with generator := some (n + 1) }, natToKey n)
    | some k, some n => some ({ s with generator := some (updateGenerator n k) }, k)
    | some k, none => some (s, k)
    | none, none => none
  if noOverwrite && s.records.any (fun x => eq x.1 key) then none else
  let s := s.delete (only key)
  let s := { s with records := insertRecord key v s.records }
  return ({ s with indexes := ← storeInIndexes s.indexes iks key }, key)

/-! ## Reading -/

/-- A record as a reader sees it: key, primary key, value. In a store, the first two are the same. -/
structure Rec where
  key : Key
  primary : Key
  value : Nat
  deriving Repr, Inhabited

def Store.valueOf (s : Store) (k : Key) : Nat := ((s.records.find? fun x => eq x.1 k).map (·.2)).getD 0

/-- `index = none` reads the store itself. -/
def Store.source (s : Store) (index : Option Nat) : List Rec :=
  match index with
  | none => s.records.map fun (k, v) => ⟨k, k, v⟩
  | some i => ((s.indexes[i]?.map (·.records)).getD []).map fun (k, p) => ⟨k, p, s.valueOf p⟩

inductive Direction | next | nextunique | prev | prevunique
  deriving Repr, DecidableEq, Inhabited

def Direction.forward : Direction → Bool | .next | .nextunique => true | _ => false
def Direction.unique : Direction → Bool | .nextunique | .prevunique => true | _ => false

/-- The first record of every run of records with equal keys. -/
def firsts : List Rec → List Rec
  | [] => []
  | [r] => [r]
  | r :: r' :: rs => if eq r.key r'.key then firsts (r :: rs) else r :: firsts (r' :: rs)
termination_by rs => rs.length

/-- "Retrieve multiple items", with two amendments. #516: `prev` gives descending order, as WPT wants.
#480: the `unique` directions give what a cursor visits, instead of reading past the end of the list. -/
def getAll (rs : List Rec) (r : Range) (count : Nat) (d : Direction) : List Rec :=
  let rs := rs.filter fun x => r.has x.key
  let rs := if d.unique then firsts rs else rs
  let rs := if d.forward then rs else rs.reverse
  if count = 0 then rs else rs.take count

structure Cursor where
  store : Nat
  index : Option Nat
  range : Range
  direction : Direction
  keyOnly : Bool
  position : Option Key := none
  objectStorePosition : Option Key := none
  gotValue : Bool := false
  deriving Repr, Inhabited

/-- One round of the loop in "iterate a cursor". -/
def Cursor.find (c : Cursor) (rs : List Rec) (key primaryKey : Option Key) : Option Rec :=
  let fwd := c.direction.forward
  let before a b := if fwd then lt a b else lt b a
  let ok (x : Rec) : Bool :=
    (match key with | none => true | some k => !before x.key k) &&
    (match key, primaryKey with
      | some k, some p => (eq x.key k && !before x.primary p) || before k x.key
      | _, _ => true) &&
    (match c.position with
      | none => true
      | some pos => before pos x.key ||
        (c.index.isSome && !c.direction.unique && eq x.key pos &&
          (match c.objectStorePosition with | some o => before o x.primary | none => false))) &&
    c.range.has x.key
  match c.direction with
  | .next | .nextunique => rs.find? ok
  | .prev => rs.reverse.find? ok
  | .prevunique => do let t ← rs.reverse.find? ok; rs.find? fun x => eq x.key t.key

/-- "Iterate a cursor". -/
def Cursor.iterate (c : Cursor) (rs : List Rec) (key primaryKey : Option Key) : Nat → Cursor × Option Rec
  | 0 => (c, none)
  | n + 1 =>
    match c.find rs key primaryKey with
    | none => ({ c with gotValue := false }, none)
    | some r =>
      let c' := { c with position := some r.key, objectStorePosition := some r.primary, gotValue := true }
      if n = 0 then (c', some r) else c'.iterate rs key primaryKey n

/-! ## Operations, as `transaction.objectStore(...)...` calls. Exceptions are part of the result. -/

inductive Op
  | put (store : Nat) (key : Option Key) (v : Nat) (iks : List IndexKey) (noOverwrite : Bool)
  | delete (store : Nat) (r : Range)
  | clear (store : Nat)
  | get (store : Nat) (index : Option Nat) (r : Range)
  | getKey (store : Nat) (index : Option Nat) (r : Range)
  | count (store : Nat) (index : Option Nat) (r : Range)
  | getAll (store : Nat) (index : Option Nat) (r : Range) (count : Nat) (d : Direction)
  | openCursor (store : Nat) (index : Option Nat) (r : Range) (d : Direction) (keyOnly : Bool)
  | continue (key : Option Key)
  | continuePrimaryKey (key primaryKey : Key)
  | advance (n : Nat)
  | update (v : Nat) (iks : List IndexKey)
  | deleteAtCursor
  deriving Repr, Inhabited

inductive Out
  | done | none | skipped
  | key (k : Key) | value (v : Nat) | count (n : Nat) | recs (rs : List Rec) | cursor (r : Rec)
  | error (name : String) | throws (name : String)
  deriving Repr, Inhabited

structure State where
  stores : List Store
  cursor : Option Cursor := .none
  deriving Repr, Inhabited

def State.store (s : State) (n : Nat) : Store := (s.stores[n]?).getD {}
def State.setStore (s : State) (n : Nat) (st : Store) : State := { s with stores := s.stores.set n st }

def State.move (s : State) (c : Cursor) (key primaryKey : Option Key) (n : Nat) : State × Out :=
  match c.iterate ((s.store c.store).source c.index) key primaryKey n with
  | (c, some r) => ({ s with cursor := some c }, .cursor r)
  | (c, .none) => ({ s with cursor := some c }, .none)

def storeResult (s : State) (n : Nat) : Option (Store × Key) → State × Out
  | .none => (s, .error "ConstraintError")
  | some (st, k) => (s.setStore n st, .key k)

/-- `continue(key)` must move forwards: "DataError" otherwise. -/
def badTarget (c : Cursor) (k : Key) : Bool :=
  match c.position with
  | .none => false
  | some p => if c.direction.forward then le k p else le p k

def run (s : State) : Op → State × Out
  | .put n key v iks add => storeResult s n ((s.store n).put key v iks add)
  | .delete n r => (s.setStore n ((s.store n).delete r), .done)
  | .clear n =>
    let st := s.store n
    (s.setStore n { st with records := [], indexes := st.indexes.map fun i => { i with records := [] } }, .done)
  | .get n i r => (s, match ((s.store n).source i).find? (r.has ·.key) with | some x => .value x.value | _ => .none)
  | .getKey n i r => (s, match ((s.store n).source i).find? (r.has ·.key) with | some x => .key x.primary | _ => .none)
  | .count n i r => (s, .count (((s.store n).source i).filter (r.has ·.key)).length)
  | .getAll n i r c d => (s, .recs (getAll ((s.store n).source i) r c d))
  | .openCursor n i r d ko =>
    match s.move { store := n, index := i, range := r, direction := d, keyOnly := ko } .none .none 1 with
    | (s, .none) => ({ s with cursor := .none }, .none)   -- the request's result is null, so script gets no cursor
    | x => x
  | op =>
    match s.cursor with
    | .none => (s, .skipped)
    | some c =>
      let wrongKind := match op with
        | .continuePrimaryKey _ _ => c.index.isNone || c.direction.unique | _ => false
      if wrongKind then (s, .throws "InvalidAccessError") else
      if !c.gotValue then (s, .throws "InvalidStateError") else
      match op with
      | .continue key =>
        if (key.map (badTarget c)).getD false then (s, .throws "DataError") else s.move c key .none 1
      | .continuePrimaryKey k p =>
        let back a b := if c.direction.forward then lt a b else lt b a
        let pos := c.position.getD k
        let opos := c.objectStorePosition.getD p
        if back k pos || (eq k pos && (back p opos || eq p opos)) then (s, .throws "DataError")
        else s.move c (some k) (some p) 1
      | .advance n => s.move c .none .none n
      | .update v iks =>
        if c.keyOnly then (s, .throws "InvalidStateError") else
        match c.objectStorePosition with
        | some k => storeResult s c.store ((s.store c.store).put (some k) v iks false)
        | .none => (s, .skipped)
      | .deleteAtCursor =>
        if c.keyOnly then (s, .throws "InvalidStateError") else
        match c.objectStorePosition with
        | some k => (s.setStore c.store ((s.store c.store).delete (only k)), .done)
        | .none => (s, .skipped)
      | _ => (s, .skipped)

def runAll (s : State) : List Op → List Out
  | [] => []
  | op :: ops => let (s, o) := run s op; o :: runAll s ops

end Idb.Data
