import Idb.Statements
/-! # Running the model along a given path

For counterexamples: a path picks one of the worlds of `next` at each step, by its position. -/
namespace Idb.Tx
variable [Backend]

def run (p : Prog) (o : Opts) (w : World) : List Nat → Option World
  | [] => some w
  | i :: is => match (next p o w)[i]? with
    | some w' => run p o w' is
    | none => none

theorem Later.trans {p o w w' w''} (h : Later p o w w') (h' : Later p o w' w'') : Later p o w w'' := by
  induction h' with
  | refl => exact h
  | step _ hw ih => exact ih.step hw

theorem run_later {p o w w' is} (h : run p o w is = some w') : Later p o w w' := by
  induction is generalizing w with
  | nil => cases h; exact .refl _
  | cons i is ih =>
    simp only [run] at h
    split at h
    · rename_i w1 h1; exact (Later.step (.refl _) (List.mem_of_getElem? h1)).trans (ih h)
    · simp at h

theorem Reachable.later {p o stores w w'} (h : Reachable p o stores w) (hl : Later p o w w') : Reachable p o stores w' := by
  induction hl with
  | refl => exact h
  | step _ hw ih => exact ih.step hw

theorem run_reachable {p o stores w is} (h : run p o (init p stores) is = some w) : Reachable p o stores w :=
  .later .init (run_later h)

omit [Backend] in
theorem any_some {α} {x : Option α} {f : α → Bool} (h : x.any f = true) : ∃ a, x = some a ∧ f a = true := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

theorem run_any {p o w is} {f : World → Bool} (h : (run p o w is).any f = true) : ∃ w', Later p o w w' ∧ f w' = true := by
  obtain ⟨w', h1, h2⟩ := any_some h
  exact ⟨w', run_later h1, h2⟩

#print axioms run_reachable
#print axioms run_any
end Idb.Tx
