import Idb.Proofs.Invariant
/-! # After `commit()` there is no way back

Needs only `cleanupOnlyActive`. -/
namespace Idb.Tx
variable [Backend]

def Tx.over (x : Tx) : Prop := x.st = .committing ∨ x.st = .finished

/-- With the first amendment, no step leaves the last two states. -/
theorem Act.over {p o C E S S' x T L x' T' L'} (a : Act p o C E S S' x T L x' T' L') (ho : o.cleanupOnlyActive = true)
    (h : x.over) : x'.over := by
  unfold Tx.over at *
  cases a <;> grind [Tx.committed, Tx.aborted, Tx.cleaned, Tx.delivered, Tx.executed]

/-- A finished transaction stays finished. -/
theorem Act.finished {p o C E S S' x T L x' T' L'} (a : Act p o C E S S' x T L x' T' L') (ho : o.cleanupOnlyActive = true)
    (h : x.st = .finished) : x'.st = .finished := by
  cases a <;> grind [Tx.committed, Tx.aborted, Tx.cleaned, Tx.delivered, Tx.executed]

theorem commitIsFinal {o : Opts} (ho : o.cleanupOnlyActive = true) : CommitIsFinal o := by
  intro p stores w w' t x x' hr hx hs hl hx'
  show x'.over
  have hi := hr.inv
  induction hl generalizing x' with
  | refl => cases hx.symm.trans hx'; exact .inl hs
  | step hl hn ih =>
    have hi' := hl.inv hi
    rename_i w1 w2
    cases h1 : w1.tx t with
    | some x1 => exact (step_act hi' hn h1 hx').over ho (ih x1 h1)
    | none =>
      -- impossible: transactions are never forgotten
      exfalso
      suffices ∀ {w1}, Later p o w w1 → ∃ x1, w1.tx t = some x1 by obtain ⟨_, h⟩ := this hl; simp_all
      intro w1 hl
      induction hl with
      | refl => exact ⟨x, hx⟩
      | step hl hn ih => obtain ⟨_, h⟩ := ih; exact step_tx (hl.inv hi) hn h

theorem amended_commitIsFinal : CommitIsFinal amended := commitIsFinal rfl

#print axioms amended_commitIsFinal
end Idb.Tx
