import Idb.Proofs.Invariant
/-! # A request that fails too late for its handler aborts the transaction

Needs only `failureDooms`. Remarkably it holds without the other two, although then a transaction can come back from
`committing` or get two endings: a doomed transaction still never completes. -/
namespace Idb.Tx
variable [Backend]

/-- Doomed, and no complete event queued or logged. Nothing leaves this state. -/
def Condemned (x : Tx) (T : List Task) (L : List Ev) : Prop :=
  x.doomed.isSome ∧ Task.complete x.id ∉ T ∧ Ev.complete x.id ∉ L

theorem Act.condemned {p o C E S S' x T L x' T' L'} (a : Act p o C E S S' x T L x' T' L')
    (h : Condemned x T L) : Condemned x' T' L' := by
  obtain ⟨h1, h2, h3⟩ := h
  cases a <;>
    simp_all [Condemned, Tx.committed, Tx.aborted, Tx.cleaned, Tx.delivered, Tx.executed, complete_abortTasks] <;> grind

theorem failureAborts {o : Opts} (ho : o.failureDooms = true) : FailureAborts o := by
  intro p stores w w' t x q e hr hx hs hq he hl
  have hi := hr.inv
  have hk := hi.tx t x hx
  suffices ∃ x', w'.tx t = some x' ∧ Condemned x' (w'.tasksOf t) (w'.endingsOf t) by
    obtain ⟨x', hx', -, -, h⟩ := this
    simpa [World.endingsOf, isEnding, tx_id hx'] using h
  induction hl with
  | refl =>
    have hd := hk.dooms ho hs q hq e he
    have := hk.completed
    exact ⟨x, hx, hd, by grind, by grind⟩
  | step hl hn ih =>
    obtain ⟨x1, h1, h2⟩ := ih
    obtain ⟨x2, h3⟩ := step_tx (hl.inv hi) hn h1
    exact ⟨x2, h3, (step_act (hl.inv hi) hn h1 h3).condemned h2⟩

theorem amended_failureAborts : FailureAborts amended := failureAborts rfl

#print axioms amended_failureAborts
end Idb.Tx
