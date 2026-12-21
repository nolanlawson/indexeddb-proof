import Idb.JoinedProofs.Unhandled
/-! # The per-transaction invariants hold in every reachable world -/
namespace Idb.Tx
variable [Backend]

structure JInv (p : Prog) (o : Opts) (w : World) : Prop where
  inv : Inv p o w
  placed : ∀ t x, w.tx t = some x → x.placed.Nodup ∧ ∀ r ∈ x.placed, r ∈ w.placed
  books : ∀ t x, w.tx t = some x → Books p o x (w.tasksOf t) (w.endingsOf t)
  ord : ∀ t x, w.tx t = some x → Ord x (w.tasksOf t) (w.endingsOf t)

theorem executed_tx {w : World} {x q d t'} (hx : w.tx x.id = some x) :
    (executedWorld w x q d).tx t' = if t' = x.id then some (x.executed q (Backend.perform d.store d.op (getStore w.stores d.store)).2
      (if Backend.isRead d.op then [] else [(d.store, Backend.diff (getStore w.stores d.store) (Backend.perform d.store d.op (getStore w.stores d.store)).1)]))
      else w.tx t' :=
  tx_setTx_some (w := { w with stores := _ }) hx (by intro _; rfl)

theorem step_placed {p o w w'} (hi : Inv p o w) (hw : w' ∈ next p o w)
    (h : ∀ t x, w.tx t = some x → x.placed.Nodup ∧ ∀ r ∈ x.placed, r ∈ w.placed) :
    ∀ t x, w'.tx t = some x → x.placed.Nodup ∧ ∀ r ∈ x.placed, r ∈ w'.placed := by
  intro t x' hx'
  cases step_kind hi hw with
  | calm hs hp hold hnew =>
    rw [hp]
    cases hx : w.tx t with
    | some x =>
      obtain ⟨y, hy, hc⟩ := hold t x hx
      cases hy.symm.trans hx'; rw [hc.2.2.1]; exact h t x hx
    | none =>
      rcases hnew t hx with h' | h' <;> rw [h'] at hx'
      · cases hx'
      · cases hx'; simp
  | place r d x hr hd hx hs hS hp hv =>
    rw [hp]; rw [hv] at hx'
    split at hx'
    · cases hx'
      obtain ⟨h1, h2⟩ := h _ _ hx
      refine ⟨List.nodup_append.2 ⟨h1, by simp, ?_⟩, ?_⟩
      · intro a ha b hb; simp at hb; subst hb; rintro rfl; exact hr (h2 _ ha)
      · intro r' hr'; simp at hr'; rcases hr' with hr' | rfl
        · exact .tail _ (h2 _ hr')
        · exact .head _
    · obtain ⟨h1, h2⟩ := h _ _ hx'
      exact ⟨h1, fun r' hr' => .tail _ (h2 _ hr')⟩
  | execute x q d hx _ _ _ _ _ _ he =>
    subst he
    rw [executed_tx hx] at hx'
    split at hx'
    · cases hx'; exact h _ x hx
    · exact h _ _ hx'
  | abort x x' hx _ hx1 _ _ _ hpl _ _ hp hother =>
    rw [hp]
    by_cases e : t = x.id
    · subst e; cases hx1.symm.trans hx'; rw [hpl]; exact h _ _ hx
    · rw [hother t e] at hx'; exact h _ _ hx'

theorem JInv.step {p o w w'} (h : JInv p o w) (hw : w' ∈ next p o w) : JInv p o w' := by
  have g := good_next h.inv hw
  have hp := step_placed h.inv hw h.placed
  have view : ∀ t x', w'.tx t = some x' →
      (∃ x, w.tx t = some x ∧ Act p o (canStart p w x = true) (dispatching w' x.id) w.stores w'.stores x (w.tasksOf t)
        (w.endingsOf t) x' (w'.tasksOf t) (w'.endingsOf t)) ∨
      (x' = { id := t } ∧ w'.tasksOf t = [] ∧ w'.endingsOf t = []) := by
    intro t x' hx'
    cases hx : w.tx t with
    | some x =>
      obtain ⟨y, hy, -, a⟩ := g.act t x hx
      cases hy.symm.trans hx'
      exact .inl ⟨x, rfl, a⟩
    | none =>
      obtain ⟨h1, h2, h3⟩ := g.absent t hx
      obtain ⟨h4, h5⟩ := h.inv.absent t hx
      rcases h3 with h3 | ⟨h3, -⟩ <;> rw [h3] at hx'
      · cases hx'
      · cases hx'; exact .inr ⟨rfl, h1.trans h4, h2.trans h5⟩
  refine ⟨g.inv h.inv, hp, fun t x' hx' => ?_, fun t x' hx' => ?_⟩
  · rcases view t x' hx' with ⟨x, hx, a⟩ | ⟨rfl, h1, h2⟩
    · exact (h.books t x hx).act (h.inv.tx t x hx) (hp t _ hx').1 a
    · rw [h1, h2]; exact Books.new' p o t
  · rcases view t x' hx' with ⟨x, hx, a⟩ | ⟨rfl, h1, h2⟩
    · exact (h.ord t x hx).act (h.inv.tx t x hx) a
    · rw [h1, h2]; exact ⟨.nil, by simp⟩

theorem Reachable.jinv {p o stores w} (h : Reachable p o stores w) : JInv p o w := by
  induction h with
  | init =>
    refine ⟨inv_init p o stores, ?_, ?_, ?_⟩ <;> intro t x hx <;> simp [Tx.init, World.tx] at hx
  | step _ hw ih => exact ih.step hw

#print axioms Reachable.jinv
end Idb.Tx
