import Idb.Tx
import Idb.DataProofs.Order
/-! # The joined model: transactions on real stores

`Idb/Tx.lean` with the stores of `Idb/Data.lean`: sorted records, indexes (unique, multiEntry) and key generators.

* An operation is performed by `Data.run`, so what is proved about that carries over.
* `ext n p v` stands for the indexes' key paths: what the indexes of store `n` extract from value `v`, stored at `p`.
* A change is remembered for each record: its old value and its old index entries, and the generator's old number. This is
  the spec's "all the changes made to the database by the transaction are reverted", taken literally; `Opts.undoLog`
  selects it. The other reading, putting back a copy from the start, stays available for comparison.
* Left out: cursors. A cursor lives as long as its request, and its request is placed again for every step, which the
  programs of `Tx.lean` cannot say. `update()` and `delete()` on a cursor are a `put` and a `delete` with a known key. -/
namespace Idb.Joined
open Data (Key IndexKey Range Direction Out)

instance : DecidableEq Key := fun a b => decidable_of_iff _ (Data.eq_iff (a := a) (b := b))
deriving instance DecidableEq for Data.IndexDef, Data.Index, Data.Store, Data.Rec, Data.Out

mutual
def hashKey : Key → UInt64
  | .num n => mixHash 1 (hash n) | .date n => mixHash 2 (hash n) | .str u => mixHash 3 (hash u) | .bin b => mixHash 4 (hash b)
  | .arr ks => mixHash 5 (hashKeys ks)
def hashKeys : List Key → UInt64 | [] => 7 | k :: ks => mixHash (hashKey k) (hashKeys ks)
end
instance : Hashable Key := ⟨hashKey⟩
deriving instance Hashable for Data.IndexDef, Data.Index, Data.Store, Data.Rec, Data.Out

inductive Op
  | put (key : Option Key) (v : Nat) (noOverwrite : Bool)   -- `add` if `noOverwrite`
  | delete (r : Range)
  | clear
  | get (index : Option Nat) (r : Range)
  | getKey (index : Option Nat) (r : Range)
  | count (index : Option Nat) (r : Range)
  | getAll (index : Option Nat) (r : Range) (count : Nat) (d : Direction)

def Op.isRead : Op → Bool | .put .. | .delete _ | .clear => false | _ => true

abbrev Extract := Nat → Key → Nat → List IndexKey

/-- The key a record will be stored at. -/
def keyFor (s : Data.Store) (key : Option Key) : Key := key.getD (Data.natToKey (s.generator.getD 0))

/-- As an operation of `Idb/Data.lean`, on the only store there. -/
def Op.toData (ext : Extract) (n : Nat) (s : Data.Store) : Op → Data.Op
  | .put key v no => .put 0 key v (ext n (keyFor s key) v) no
  | .delete r => .delete 0 r
  | .clear => .clear 0
  | .get i r => .get 0 i r
  | .getKey i r => .getKey 0 i r
  | .count i r => .count 0 i r
  | .getAll i r c d => .getAll 0 i r c d

def result : Out → Tx.Result Out
  | .error _ => .err .constraint
  | o => .value o

def perform (ext : Extract) (n : Nat) (op : Op) (s : Data.Store) : Data.Store × Tx.Result Out :=
  let (st, out) := Data.run { stores := [s] } (op.toData ext n s)
  (st.store 0, result out)

/-! ## Changes -/

/-- What a store holds for one primary key: the value, and for each index the keys that lead to it. -/
abbrev Row := Option Nat × List (List Key)

def row (s : Data.Store) (p : Key) : Row :=
  ((s.records.find? fun x => Data.eq x.1 p).map (·.2),
   s.indexes.map fun i => (i.records.filter fun e => Data.eq e.2 p).map (·.1))

structure Change where
  generator : Option Nat          -- the generator's old number
  rows : List (Key × Row)         -- the old rows of the records that changed
  deriving DecidableEq, Hashable

def diff (old new : Data.Store) : Change where
  generator := old.generator
  rows := ((old.records ++ new.records).map (·.1)).filterMap fun p =>
    if row old p = row new p then none else some (p, row old p)

/-- Put one record back as it was, with its index entries. -/
def putBack (s : Data.Store) (p : Key) : Row → Data.Store
  | (none, _) => s.delete (Data.only p)
  | (some v, kss) =>
    let s := s.delete (Data.only p)
    { s with
      records := Data.insertRecord p v s.records
      indexes := s.indexes.zipWith (fun i ks => { i with records := ks.foldl (fun es k => Data.insertEntry (k, p) es) i.records }) kss }

def revert (c : Change) (s : Data.Store) : Data.Store :=
  c.rows.foldl (fun s (p, r) => putBack s p r) { s with generator := c.generator }

/-- The real stores, for the transactions of `Idb/Tx.lean`. -/
@[reducible] def tables (ext : Extract) : Tx.Backend where
  Store := Data.Store
  Op := Op
  Val := Out
  Change := Change
  isRead := Op.isRead
  perform := perform ext
  diff := diff
  revert := revert

end Idb.Joined
