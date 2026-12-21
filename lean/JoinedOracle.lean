import Idb.Joined
import Idb.JoinedStatements
import Idb.DataProofs.WellFormed
import Lean.Data.Json
import Std.Data.HashSet
/-! Runs the joined model: reads one program per line as JSON, and writes for several choices of options every outcome, and
how many worlds break one of the three parts of "all or nothing". Nothing is assumed about the parts here; this is the
check that came before the proofs, on real stores.

`"stores": "plain"` has the stores of `Oracle.lean`, so that the outcomes can be compared with it. With `"real"`, store 0
has a key generator, a unique index and a multiEntry index, and an operation on a missing key uses the generator. -/
open Idb Idb.Joined Lean
open Tx (Instr TxDef Opts Err Ev Task Step)

/-- The unique index has the value mod 4, or nothing for a multiple of 5; the multiEntry index two or one subkeys. -/
def ext : Extract := fun n _ v =>
  if n = 0 then [if v % 5 = 0 then .invalid else .one (Data.natToKey (v % 4)),
    .many (if v % 2 = 0 then [Data.natToKey 0] else [Data.natToKey 1, Data.natToKey (2 + v % 3)])] else []

local instance (priority := high) : Tx.Backend := tables ext

def nat (j : Json) (i : Nat) : Except String Nat := do (← j.getArrVal? i).getNat?

def instr (j : Json) : Except String Instr := do
  match ← (← j.getArrVal? 0).getStr? with
  | "open" => return .openTx (← nat j 1) | "place" => return .place (← nat j 1)
  | "commit" => return .commit (← nat j 1) | "abort" => return .abort (← nat j 1)
  | "prevent" => return .prevent | "throw" => return .throw
  | s => throw s!"instruction {s}"

def script (j : Json) : Except String (List Instr) := do (← j.getArr?).toList.mapM instr

def key (j : Json) (i : Nat) : Except String (Option Data.Key) := do
  match ← j.getArrVal? i with | .null => return none | k => return some (Data.natToKey (← k.getNat?))

def range (j : Json) (i : Nat) : Except String Data.Range := do
  match ← key j i with | none => return {} | some k => return Data.only k

def op (o : Json) : Except String Op := do
  match ← (← o.getArrVal? 0).getStr? with
  | "put" => return .put (← key o 1) (← nat o 2) false | "add" => return .put (← key o 1) (← nat o 2) true
  | "get" => return .get none (← range o 1) | "delete" => return .delete (← range o 1) | "clear" => return .clear
  | "getKey" => return .getKey (some (← nat o 2)) (← range o 1) | "count" => return .count (some (← nat o 2)) (← range o 1)
  | "getAll" => return .getAll (some (← nat o 2)) (← range o 1) 0 .next
  | s => throw s!"operation {s}"

def prog (j : Json) : Except String Tx.Prog := do
  let txs ← (← (← j.getObjVal? "txs").getArr?).toList.mapM fun t =>
    return { scope := (← t.getObjValAs? (Array Nat) "scope").toList, rw := ← t.getObjValAs? Bool "rw" }
  let reqs ← (← (← j.getObjVal? "reqs").getArr?).toList.mapM fun j => do
    return ({ tx := ← j.getObjValAs? Nat "tx", store := ← j.getObjValAs? Nat "store", op := ← op (← j.getObjVal? "op"),
              onSuccess := ← script (← j.getObjVal? "onsuccess"), onError := ← script (← j.getObjVal? "onerror") } : Tx.ReqDef)
  return { txs, reqs, main := ← script (← j.getObjVal? "main") }

def errName : Err → String
  | .constraint => "ConstraintError" | .abort => "AbortError" | .inactive => "TransactionInactiveError"
  | .invalidState => "InvalidStateError" | .readOnly => "ReadOnlyError"

def showKey : Data.Key → String
  | .num n => toString (Data.intToFloat n).toUInt64 | _ => "?"

def showOut : Data.Out → String
  | .value v => toString v | .none => "-" | .count n => s!"#{n}" | .recs rs => s!"[{rs.map fun r => (showKey r.primary, r.value)}]"
  | _ => "ok"

def show' : Ev → String
  | .placeThrew r e => s!"r{r}!{errName e}" | .commitThrew t => s!"commit{t}!InvalidStateError"
  | .abortThrew t => s!"abort{t}!InvalidStateError"
  | .success r (.value v) => s!"r{r}={showOut v}" | .success r _ => s!"r{r}=ok" | .error r e => s!"r{r}~{errName e}"
  | .complete t => s!"T{t}:complete" | .aborted t e => s!"T{t}:abort:{(e.map errName).getD "null"}"

def ending (w : Tx.World) : String :=
  let stuck := w.txs.filter (·.st ≠ .finished) |>.map fun x => s!"T{x.id}:NEVER"
  let stores := w.stores.map fun (n, s) => s!"S{n}\{{",".intercalate (s.records.map fun (k, v) => s!"{showKey k}:{v}")}}" ++
    (s.generator.map (s!"g{·}")).getD ""
  " ".intercalate (w.log.reverse.map show' ++ stuck ++ stores)

/-! ## The three parts, as tests -/

def sorted {α} (lt : α → α → Bool) : List α → Bool | a :: b :: l => lt a b && sorted lt (b :: l) | _ => true

/-- Part 1. -/
def matchesIndexes (n : Nat) (s : Data.Store) : Bool :=
  sorted (Data.lt ·.1 ·.1) s.records && (s.indexes.zipIdx.all fun (i, j) =>
    let want := s.records.flatMap fun (p, v) => (Data.nthKeys (ext n p v) j).map (·, p)
    sorted Data.entryLt i.records && i.records.all want.contains && want.all i.records.contains &&
    (!i.spec.unique || i.records.all fun e => i.records.all fun e' => e.1 ≠ e'.1 || e = e'))

def addsUp (p : Tx.Prog) (stores : Tx.Stores) (w : Tx.World) : Bool :=
  w.txs.any (·.st ≠ .finished) ||
  let rs := w.serial p
  let (S, out) := Tx.replay p stores rs
  w.stores = S && w.log.all fun
    | .success r res => r ∉ rs || out.contains (r, res) | .error r e => r ∉ rs || out.contains (r, .err e) | _ => true

structure Found where
  outcomes : Std.HashSet String := {}
  states : Nat := 0
  finished : Bool := true
  bad : List (String × String) := []   -- the part, and an outcome or world that breaks it
  counts : Nat × Nat × Nat := (0, 0, 0)

/-- Each world goes with the transactions that had an error event which nobody handled. -/
partial def explore (p : Tx.Prog) (o : Opts) (stores : Tx.Stores) (limit : Nat) : Found :=
  let init := (Tx.init p stores, ([] : List Nat))
  go [init] (Std.HashSet.emptyWithCapacity.insert init) {}
where go (todo : List (Tx.World × List Nat)) (seen : Std.HashSet (Tx.World × List Nat)) (f : Found) : Found :=
  match todo with
  | [] => { f with states := seen.size }
  | (w, un) :: todo =>
    if seen.size > limit then { f with states := seen.size, finished := false } else
    let f := if w.stores.all fun (n, s) => matchesIndexes n s then f else { f with bad := ("1", ending w) :: f.bad.take 3, counts.1 := f.counts.1 + 1 }
    let f := if addsUp p stores w then f else { f with bad := ("2", ending w) :: f.bad.take 3, counts.2.1 := f.counts.2.1 + 1 }
    let f := if un.all fun t => !w.log.contains (.complete t) then f else { f with bad := ("3", ending w) :: f.bad.take 3, counts.2.2 := f.counts.2.2 + 1 }
    let un := match w.main with
      | .after t (some _) :: _ => if w.canceled || un.contains t then un else t :: un
      | _ => un
    let ws := Tx.next p o w
    if ws.isEmpty then go todo seen { f with outcomes := f.outcomes.insert (ending w) } else
    let (todo, seen) := ws.foldl (init := (todo, seen)) fun (todo, seen) w' =>
      if seen.contains (w', un) then (todo, seen) else ((w', un) :: todo, seen.insert (w', un))
    go todo seen f

def options : List (String × Opts) :=
  [("literal", Tx.literal), ("literalUndo", { undoLog := true }), ("onlyThrowUndo", { throwTerminates := true, undoLog := true }),
   ("amended", Tx.amended), ("amendedUndo", { Tx.amended with undoLog := true }),
   ("corrected", Tx.corrected), ("correctedUndo", { Tx.corrected with undoLog := true })]

def answer (line : String) : Except String Json := do
  let j ← Json.parse line
  let p ← prog j
  let index (unique multi) : Data.Index := { spec := ⟨unique, multi⟩ }
  let stores : Tx.Stores := if (← j.getObjValAs? String "stores") = "real" then
      [(0, { generator := some 1, indexes := [index true false, index false true] }), (1, {})]
    else [(0, { records := [(Data.natToKey 0, 100)] }), (1, {})]
  return Json.mkObj (options.map fun (name, o) =>
    let f := explore p o stores 60000
    (name, Json.mkObj [("outcomes", toJson (f.outcomes.toArray.qsort (· < ·))), ("states", f.states), ("finished", f.finished),
      ("bad", toJson f.bad), ("counts", toJson [f.counts.1, f.counts.2.1, f.counts.2.2])]))

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let tasks := (input.splitOn "\n" |>.filter (· ≠ "")).map fun l => Task.spawn fun _ => answer l
  for t in tasks do
    match t.get with
    | .ok j => IO.println j.compress
    | .error e => IO.println (Json.mkObj [("error", e)]).compress
