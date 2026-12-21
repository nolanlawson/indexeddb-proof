import Idb.Proofs.CommitIsFinal
/-! # Transactions that could disturb each other take turns

Needs only `cleanupOnlyActive`: without it an aborted transaction can come back to life after others were allowed to
start. -/
namespace Idb.Tx
variable [Backend]

def compatible (p : Prog) (s t : Nat) : Bool :=
  match p.txs[s]?, p.txs[t]? with
  | some a, some b => (!a.rw && !b.rw) || !(a.scope.any (b.scope.contains ·))
  | _, _ => true

/-- Every earlier transaction in `w` has finished, or does not matter to `t`. -/
def Clear (p : Prog) (w : World) (t : Nat) : Prop :=
  ∀ s ∈ w.ids.takeWhile (· ≠ t), ∀ y, w.tx s = some y → y.st = .finished ∨ compatible p t s = true

theorem clear_of_canStart {p w x} (hn : w.ids.Nodup) (h : canStart p w x = true) : Clear p w x.id := by
  intro s hs y hy
  simp only [canStart, List.all_eq_true] at h
  simp only [World.ids, List.takeWhile_map, List.mem_map] at hs
  obtain ⟨z, hz, rfl⟩ := hs
  have := mem_tx hn (List.takeWhile_subset _ hz)
  cases this.symm.trans hy
  have h := h y hz
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

omit [Backend] in
theorem not_mem_takeWhile {l : List Nat} {t} : t ∉ l.takeWhile (· ≠ t) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.takeWhile_cons]; grind

/-- What was clear stays clear: finished transactions stay finished, and new ones go to the end. -/
theorem Clear.step {p o w w' t} (ho : o.cleanupOnlyActive = true) (hi : Inv p o w) (hw : w' ∈ next p o w)
    (ht : t ∈ w.ids) (h : Clear p w t) : Clear p w' t := by
  intro s hs y' hy'
  obtain ⟨l, hl⟩ := (good_next hi hw).ids
  have hs : s ∈ w.ids.takeWhile (· ≠ t) := by
    rw [hl, List.takeWhile_append] at hs
    split at hs
    · rename_i hc
      have hall : w.ids.takeWhile (· ≠ t) = w.ids := (List.takeWhile_sublist _).eq_of_length hc
      rw [← hall] at ht
      exact absurd ht not_mem_takeWhile
    · exact hs
  cases hy : w.tx s with
  | none => exact absurd (List.takeWhile_subset _ hs) (tx_none.1 hy)
  | some y =>
    rcases h s hs y hy with h | h
    · exact .inl ((step_act hi hw hy hy').finished ho h)
    · exact .inr h

theorem Act.queued {p o C E S S' x T L x' T' L'} (a : Act p o C E S S' x T L x' T' L')
    (h : x'.startQueued = true) : x.startQueued = true ∨ C := by
  cases a <;> simp_all [Tx.committed, Tx.aborted, Tx.cleaned, Tx.delivered, Tx.executed] <;> grind

theorem queued_clear {p o stores w} (ho : o.cleanupOnlyActive = true) (hr : Reachable p o stores w) :
    ∀ t x, w.tx t = some x → x.startQueued = true → Clear p w t := by
  induction hr with
  | init => intro t x hx; simp [init, World.tx] at hx
  | step hr hw ih =>
    intro t x' hx' hq
    have hi := hr.inv
    rename_i w w'
    cases hx : w.tx t with
    | none =>
      rcases ((good_next hi hw).absent t hx).2.2 with h | ⟨h, -⟩ <;> cases h.symm.trans hx'
      simp at hq
    | some x =>
      have ht : t ∈ w.ids := by simpa [tx_none] using (show w.tx t ≠ none by simp [hx])
      refine Clear.step ho hi hw ht ?_
      rcases (step_act hi hw hx hx').queued hq with h | h
      · exact ih t x hx h
      · exact tx_id hx ▸ clear_of_canStart hi.nodup h

omit [Backend] in
/-- Of two transactions, one was created first. -/
theorem order_total {l : List Nat} {s t : Nat} (hs : s ∈ l) (ht : t ∈ l) (h : s ≠ t) :
    s ∈ l.takeWhile (· ≠ t) ∨ t ∈ l.takeWhile (· ≠ s) := by
  induction l with
  | nil => simp at hs
  | cons a l ih => simp only [List.takeWhile_cons]; grind

theorem exclusive {o : Opts} (ho : o.cleanupOnlyActive = true) : Exclusive o := by
  intro p stores w x y a b hr hx hy hne ha hb hov hrw hsx hsy
  have hi := hr.inv
  have hx' := mem_tx hi.nodup hx
  have hy' := mem_tx hi.nodup hy
  have started : ∀ x, w.tx x.id = some x → x.started = true → Clear p w x.id := fun x hx hs =>
    queued_clear ho hr _ x hx (by have := (hi.tx _ _ hx).starts; cases hq : x.startQueued <;> simp_all)
  have mem : ∀ x, w.tx x.id = some x → x.id ∈ w.ids := fun x hx => List.mem_map_of_mem (tx_mem hx)
  obtain ⟨n, h1, h2⟩ := hov
  rcases order_total (mem x hx') (mem y hy') hne with h | h
  · rcases started y hy' hsy _ h x hx' with h | h
    · exact .inl h
    · simp only [compatible, ha, hb] at h; grind
  · rcases started x hx' hsx _ h y hy' with h | h
    · exact .inr h
    · simp only [compatible, ha, hb] at h; grind

theorem amended_exclusive : Exclusive amended := exclusive rfl

#print axioms amended_exclusive
end Idb.Tx
