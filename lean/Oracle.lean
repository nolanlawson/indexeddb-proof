import Idb
import Lean.Data.Json
import Std.Data.HashSet
/-! Reads one program per line as JSON, and writes every outcome the model allows. -/
open Idb.Tx Lean

def nat (j : Json) (i : Nat) : Except String Nat := do (← j.getArrVal? i).getNat?

def instr (j : Json) : Except String Instr := do
  match ← (← j.getArrVal? 0).getStr? with
  | "open" => return .openTx (← nat j 1) | "place" => return .place (← nat j 1)
  | "commit" => return .commit (← nat j 1) | "abort" => return .abort (← nat j 1)
  | "prevent" => return .prevent | "throw" => return .throw
  | s => throw s!"instruction {s}"

def script (j : Json) : Except String (List Instr) := do (← j.getArr?).toList.mapM instr

def reqDef (j : Json) : Except String ReqDef := do
  let o ← j.getObjVal? "op"
  let op ← match ← (← o.getArrVal? 0).getStr? with
    | "put" => pure <| Small.Op.put (← nat o 1) (← nat o 2) | "add" => pure <| Small.Op.add (← nat o 1) (← nat o 2)
    | "get" => pure <| Small.Op.get (← nat o 1) | "delete" => pure <| Small.Op.delete (← nat o 1)
    | s => throw s!"operation {s}"
  return { tx := ← j.getObjValAs? Nat "tx", store := ← j.getObjValAs? Nat "store", op,
           onSuccess := ← script (← j.getObjVal? "onsuccess"), onError := ← script (← j.getObjVal? "onerror") }

def prog (j : Json) : Except String Prog := do
  let txs ← (← (← j.getObjVal? "txs").getArr?).toList.mapM fun t =>
    return { scope := (← t.getObjValAs? (Array Nat) "scope").toList, rw := ← t.getObjValAs? Bool "rw" }
  return { txs, reqs := ← (← (← j.getObjVal? "reqs").getArr?).toList.mapM reqDef, main := ← script (← j.getObjVal? "main") }

def errName : Err → String
  | .constraint => "ConstraintError" | .abort => "AbortError" | .inactive => "TransactionInactiveError"
  | .invalidState => "InvalidStateError" | .readOnly => "ReadOnlyError"

def show' : Ev → String
  | .placeThrew r e => s!"r{r}!{errName e}" | .commitThrew t => s!"commit{t}!InvalidStateError"
  | .abortThrew t => s!"abort{t}!InvalidStateError"
  | .success r (.value (some v)) => s!"r{r}={v}" | .success r (.value none) => s!"r{r}=-"
  | .success r _ => s!"r{r}=ok" | .error r e => s!"r{r}~{errName e}"
  | .complete t => s!"T{t}:complete" | .aborted t e => s!"T{t}:abort:{(e.map errName).getD "null"}"

def ending (w : World) : String :=
  let stuck := w.txs.filter (·.st ≠ .finished) |>.map fun x => s!"T{x.id}:NEVER"
  let stores := w.stores.map fun (n, s) => s!"S{n}\{{",".intercalate (s.map fun (k, v) => s!"{k}:{v}")}}"
  " ".intercalate (w.log.reverse.map show' ++ stuck ++ stores)

partial def explore (p : Prog) (o : Opts) (limit : Nat) (init : World) : Std.HashSet String × Nat × Bool :=
  go [init] (Std.HashSet.emptyWithCapacity.insert init) {}
where go (todo : List World) (seen : Std.HashSet World) (out : Std.HashSet String) :=
  match todo with
  | [] => (out, seen.size, true)
  | w :: todo =>
    if seen.size > limit then (out, seen.size, false) else
    let ws := next p o w
    if ws.isEmpty then go todo seen (out.insert (ending w)) else
    let (todo, seen) := ws.foldl (init := (todo, seen)) fun (todo, seen) w' =>
      if seen.contains w' then (todo, seen) else (w' :: todo, seen.insert w')
    go todo seen out

def answer (line : String) : Except String Json := do
  let j ← Json.parse line
  let p ← prog j
  let stores := [(0, [(0, 100)]), (1, [])]
  let run (o : Opts) : Json :=
    let (out, n, finished) := explore p o 60000 (init p stores)
    Json.mkObj [("outcomes", toJson (out.toArray.qsort (· < ·))), ("states", n), ("finished", finished)]
  return Json.mkObj [("literal", run literal), ("amended", run amended),
    ("only489", run { cleanupOnlyActive := true }), ("onlyThrow", run { throwTerminates := true }),
    ("onlyCommit", run { failureDooms := true })]

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let lines := input.splitOn "\n" |>.filter (· ≠ "")
  -- One task per program; Lean's thread pool spreads them over the cores.
  let tasks := lines.map fun l => Task.spawn fun _ => answer l
  for t in tasks do
    match t.get with
    | .ok j => IO.println j.compress
    | .error e => IO.println (Json.mkObj [("error", e)]).compress
