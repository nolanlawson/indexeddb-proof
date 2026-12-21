import Idb.Data
import Lean.Data.Json
/-! Reads one data program per line as JSON, and writes the model's result for each operation. -/
open Idb.Data Lean

partial def key (j : Json) : Except String Key := do
  let v ← j.getArrVal? 1
  let int : Except String Int := do match (← v.getStr?).toInt? with | some n => pure n | none => throw "integer"
  let nats : Except String (List Nat) := do (← v.getArr?).toList.mapM (·.getNat?)
  match ← (← j.getArrVal? 0).getStr? with
  | "n" => return .num (← int) | "d" => return .date (← int)
  | "s" => return .str (← nats) | "b" => return .bin (← nats)
  | "a" => return .arr (← (← v.getArr?).toList.mapM key)
  | t => throw s!"key {t}"

def opt (f : Json → Except String α) (j : Json) : Except String (Option α) :=
  if j.isNull then pure none else some <$> f j

def range (j : Json) : Except String Range := do
  if j.isNull then return {}
  return { lower := ← opt key (← j.getArrVal? 0), upper := ← opt key (← j.getArrVal? 1),
           lowerOpen := ← (← j.getArrVal? 2).getBool?, upperOpen := ← (← j.getArrVal? 3).getBool? }

def direction (j : Json) : Except String Direction := do
  match ← j.getStr? with
  | "next" => return .next | "nextunique" => return .nextunique | "prev" => return .prev
  | "prevunique" => return .prevunique | d => throw s!"direction {d}"

def indexKey (j : Json) : Except String IndexKey := do
  match ← (← j.getArrVal? 0).getStr? with
  | "invalid" => return .invalid | "one" => return .one (← key (← j.getArrVal? 1))
  | _ => return .many (← (← (← j.getArrVal? 1).getArr?).toList.mapM key)

def op (j : Json) : Except String Op := do
  let a (i : Nat) : Except String Json := j.getArrVal? i
  let n (i : Nat) : Except String Nat := do (← a i).getNat?
  let ix : Except String (Option Nat) := do opt (·.getNat?) (← a 2)
  let iks (i : Nat) : Except String (List IndexKey) := do (← (← a i).getArr?).toList.mapM indexKey
  match ← (← a 0).getStr? with
  | "put" => return .put (← n 1) (← opt key (← a 2)) (← n 3) (← iks 4) false
  | "add" => return .put (← n 1) (← opt key (← a 2)) (← n 3) (← iks 4) true
  | "delete" => return .delete (← n 1) (← range (← a 2))
  | "clear" => return .clear (← n 1)
  | "get" => return .get (← n 1) (← ix) (← range (← a 3))
  | "getKey" => return .getKey (← n 1) (← ix) (← range (← a 3))
  | "count" => return .count (← n 1) (← ix) (← range (← a 3))
  | "getAll" => return .getAll (← n 1) (← ix) (← range (← a 3)) (← n 4) (← direction (← a 5))
  | "openCursor" => return .openCursor (← n 1) (← ix) (← range (← a 3)) (← direction (← a 4)) (← (← a 5).getBool?)
  | "continue" => return .continue (← opt key (← a 1))
  | "continuePrimaryKey" => return .continuePrimaryKey (← key (← a 1)) (← key (← a 2))
  | "advance" => return .advance (← n 1)
  | "update" => return .update (← n 1) (← iks 2)
  | "deleteAtCursor" => return .deleteAtCursor
  | s => throw s!"operation {s}"

partial def showKey : Key → String
  | .num n => s!"n{n}" | .date n => s!"d{n}"
  | .str u => s!"s{".".intercalate (u.map toString)}" | .bin b => s!"b{".".intercalate (b.map toString)}"
  | .arr ks => s!"[{",".intercalate (ks.map showKey)}]"

def showRec (r : Rec) : String := s!"{showKey r.key}/{showKey r.primary}/{r.value}"

def showOut : Out → String
  | .done => "done" | .none => "-" | .skipped => "skipped" | .key k => showKey k | .value v => s!"v{v}"
  | .count n => s!"#{n}" | .recs rs => " ".intercalate (rs.map showRec) | .cursor r => showRec r
  | .error e => s!"~{e}" | .throws e => s!"!{e}"

/-- The same two stores for every program; see `differential/data.mjs`. -/
def initial : State := { stores := [
  { indexes := [⟨⟨false, false⟩, []⟩, ⟨⟨true, false⟩, []⟩, ⟨⟨false, true⟩, []⟩, ⟨⟨true, true⟩, []⟩] },
  { generator := some 1, indexes := [⟨⟨true, false⟩, []⟩] }] }

def answer (line : String) : Except String Json := do
  let ops ← (← (← Json.parse line).getArr?).toList.mapM op
  return toJson ((runAll initial ops).map showOut)

def main : IO Unit := do
  let lines := (← (← IO.getStdin).readToEnd).splitOn "\n" |>.filter (· ≠ "")
  let tasks := lines.map fun l => Task.spawn fun _ => answer l
  for t in tasks do
    match t.get with
    | .ok j => IO.println j.compress
    | .error e => IO.println (Json.mkObj [("error", e)]).compress
