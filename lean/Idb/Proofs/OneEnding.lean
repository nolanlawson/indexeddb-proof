import Idb.Proofs.Invariant
/-! # A transaction ends at most once

Needs `cleanupOnlyActive` and `throwTerminates`. `prose` and `failureDooms` do not matter. -/
namespace Idb.Tx
variable [Backend]

theorem oneEnding {o : Opts} (h1 : o.cleanupOnlyActive = true) (h2 : o.throwTerminates = true) : OneEnding o := by
  intro p stores w t hr
  show (w.endingsOf t).length ≤ 1
  have hi := hr.inv
  cases hx : w.tx t with
  | none => simp [(hi.absent t hx).2]
  | some x =>
    have hk := hi.tx t x hx
    have a := hk.open_ h1 h2
    have b := hk.ending h1 h2
    have c := hk.ended h1 h2
    cases hs : x.st <;> simp only [hs, true_or, or_true, true_implies] at a b c <;> omega

theorem amended_oneEnding : OneEnding amended := oneEnding rfl rfl

#print axioms amended_oneEnding
end Idb.Tx
