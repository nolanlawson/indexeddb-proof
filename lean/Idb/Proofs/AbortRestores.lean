import Idb.Proofs.Exclusive
/-! # Aborting undoes the transaction's changes

`AbortRestores` turns out to need no amendment at all, nor its hypotheses `Scoped` and `Nodup`: `abortTx` writes back
the whole snapshot, whatever happened in between. So it cannot tell whether anything ELSE is lost by that. This is why
there are two more theorems here:
* `AbortRestoresFromStart` starts from the step that starts the transaction, instead of assuming a good snapshot;
* `OnlyOwnWrites` says that nobody else changes the stores of a running read/write transaction, so writing back the
  snapshot undoes only the transaction's own changes, which is what the spec asks for. That one needs
  `cleanupOnlyActive`.

All of this is about putting back a copy, so `undoLog` is off. `Idb/JoinedProofs/` is about undoing recorded changes. -/
namespace Idb.Tx
variable [Backend]

/-! ## Stores -/

def hasStore (S : Stores) (n : Nat) : Prop := ∃ s ∈ S, s.1 = n

theorem getStore_absent {S : Stores} {n} (h : ¬ hasStore S n) : getStore S n = default := by
  have : S.find? (·.1 = n) = none := by
    rw [List.find?_eq_none]; intro s hs; simpa using fun e => h ⟨s, hs, e⟩
  simp [getStore, this]

theorem getStore_setStore {S : Stores} {m n s} :
    getStore (setStore S m s) n = if m = n then (if (S.find? (·.1 = n)).isSome then s else default) else getStore S n := by
  unfold getStore setStore
  induction S with
  | nil => simp
  | cons a S ih => simp only [List.map_cons, List.find?_cons]; grind

theorem hasStore_setStore {S : Stores} {m n s} : hasStore (setStore S m s) n ↔ hasStore S n := by
  simp only [hasStore, setStore, List.mem_map]; grind

theorem hasStore_iff {S : Stores} {n} : hasStore S n ↔ (S.find? (·.1 = n)).isSome := by
  simp [hasStore, List.find?_isSome]

theorem hasStore_restore {b S n} : hasStore (restore b S) n ↔ hasStore S n := by
  unfold restore
  induction b generalizing S with
  | nil => rfl
  | cons a b ih => exact (ih (S := setStore S a.1 a.2)).trans hasStore_setStore

/-- Restoring leaves other stores alone. -/
theorem getStore_restore_other {b S n} (h : n ∉ b.map (·.1)) : getStore (restore b S) n = getStore S n := by
  unfold restore
  induction b generalizing S with
  | nil => rfl
  | cons a b ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    exact (ih (S := setStore S a.1 a.2) h.2).trans (by rw [getStore_setStore, ite_eq_right (Ne.symm h.1)])

/-- Restoring a store that is in the snapshot gives the snapshot. -/
theorem getStore_restore {b : List (Nat × Store)} {S n v} (hv : ∀ s ∈ b, s.1 = n → s.2 = v) (hn : n ∈ b.map (·.1))
    (hS : hasStore S n) : getStore (restore b S) n = v := by
  unfold restore
  induction b generalizing S with
  | nil => simp at hn
  | cons a b ih =>
    by_cases h : n ∈ b.map (·.1)
    · exact ih (S := setStore S a.1 a.2) (fun s hs => hv s (by simp [hs])) h (hasStore_setStore.2 hS)
    · have ha : a.1 = n := by simp only [List.map_cons, List.mem_cons] at hn; grind
      refine (getStore_restore_other (S := setStore S a.1 a.2) h).trans ?_
      rw [getStore_setStore, ite_eq_left ha, ite_eq_left (hasStore_iff.1 hS)]
      exact hv a (by simp) ha

/-- How a step can change the stores: a transaction aborts, or performs a request. Either changes the transaction. -/
def StoreChange (p : Prog) (w w' : World) (x : Tx) : Prop :=
  x.st ≠ .finished ∧ w'.tx x.id ≠ some x ∧ (w'.stores = restore x.before w.stores ∨
    (x.started = true ∧ ∃ q ∈ x.reqs, ∃ d s, p.reqs[q.id]? = some d ∧ w'.stores = setStore w.stores d.store s))

theorem aborted_ne {x y : Tx} (h : x.st ≠ .finished) : y.aborted ≠ x := fun e => h (congrArg Tx.st e).symm

theorem executed_ne {x : Tx} {q res j} (hq : q ∈ x.reqs) (hr : q.result = none) : x.executed q.id res j ≠ x := by
  intro e
  have e : x.reqs.map _ = x.reqs := congrArg Tx.reqs e
  have := List.map_inj_left.1 (e.trans (List.map_id _).symm) q hq
  simp only [ite_true, id] at this
  rw [← this] at hr; simp at hr

theorem step_stores {p o w w'} (hu : o.undoLog = false) (hi : Inv p o w) (hw : w' ∈ next p o w) :
    w'.stores = w.stores ∨ ∃ s y, w.tx s = some y ∧ StoreChange p w w' y := by
  have hund : ∀ x S, undone o x S = restore x.before S := by simp [undone, hu]
  have abort : ∀ (w1 : World) t e, w1.stores = w.stores → w1.tx t = w.tx t →
      (abortTx o w1 t e).stores = w.stores ∨ ∃ s y, w.tx s = some y ∧ StoreChange p w (abortTx o w1 t e) y := by
    intro w1 t e h1 h2
    cases hx : w1.tx t with
    | none => left; simp [abortTx, hx, h1]
    | some x =>
      by_cases hs : x.st = .finished
      · left; simp [abortTx, hx, hs, h1]
      · obtain ⟨_, _, h3, h4, _⟩ := abortTx_view o e hx hs
        rw [hund] at h3
        exact .inr ⟨t, x, h2 ▸ hx, hs, by rw [h4, tx_id hx]; simpa using aborted_ne hs, .inl (h1 ▸ h3)⟩
  have commit : ∀ {w1 : World} {t}, (commitTx o w1 t).stores = w1.stores := by
    intro w1 t; simp only [commitTx]; split <;> rfl
  rcases next_cases.1 hw with ⟨s, main, hm, rfl⟩ | ⟨hm, a, tasks, ht, rfl⟩ | ⟨x, hx, hb⟩
  · cases s with
    | cleanup => exact .inl rfl
    | run i =>
      cases i with
      | abort t =>
        simp only [runStep, runInstr]
        split
        · exact .inl rfl
        · split
          · exact .inl rfl
          · exact abort _ _ _ rfl rfl
      | commit t => simp only [runStep, runInstr]; split <;> try split
                    all_goals first | exact .inl rfl | exact .inl commit
      | openTx t => simp only [runStep, runInstr]; split <;> exact .inl rfl
      | place r => simp only [runStep, runInstr]; left; repeat' split
                   all_goals rfl
      | prevent => exact .inl rfl
      | throw => exact .inl rfl
    | after t e =>
      simp only [runStep, afterEvent]
      split
      · exact .inl rfl
      rename_i x hx
      have hx : w.tx t = some x := hx
      split
      · left; split <;> rfl
      rename_i hs
      -- aborting after the transaction was made inactive restores the same snapshot
      let w1 := ({ w with main := main } : World).setTx t fun x => { x with st := .inactive }
      have hx1 : w1.tx t = some { x with st := .inactive } :=
        (tx_setTx_some (w := { w with main }) hx (by intro _; rfl)).trans (ite_eq_left rfl)
      have hs : x.st = .active := by simpa using hs
      have hv := fun e => abortTx_view o e hx1 (by simp)
      simp only [hund] at hv
      have ab : ∀ e, ∃ s y, w.tx s = some y ∧ StoreChange p w (abortTx o w1 t e) y := fun e =>
        ⟨t, x, hx, by simp [hs], by rw [(hv e).2.2.2.1, tx_id hx]; simpa using aborted_ne (by simp [hs]), .inl (hv e).2.2.1⟩
      have both : ∀ e, ∃ s y, w.tx s = some y ∧ StoreChange p w (commitTx o (abortTx o w1 t e) t) y := fun e => by
        have hx2 := ((hv e).2.2.2.1 t).trans (ite_eq_left rfl)
        refine ⟨t, x, hx, by simp [hs], ?_, .inl (commit.trans (hv e).2.2.1)⟩
        rw [(commitTx_view o hx2).2.2.2.1, tx_id hx, ite_eq_left rfl]
        intro h; have := congrArg Tx.st (Option.some.inj h); simp [Tx.committed, hs] at this
      cases e <;> simp only <;> repeat' split
      all_goals first
        | exact .inl rfl
        | exact .inl commit
        | exact .inr (ab _)
        | exact .inr (both _)
  · left; cases a with
    | deliver t r res => cases res <;> rfl
    | _ => rfl
  · have ht := mem_tx hi.nodup hx
    cases hb with
    | queueStart => exact .inl rfl
    | prose => exact .inl commit
    | execute he =>
      obtain ⟨h1, h2, q, hq1, hq2, -, d, hd, ⟨hs, e, rfl⟩ | rfl⟩ := execute_cases he
      · exact abort _ _ _ rfl rfl
      · refine .inr ⟨x.id, x, ht, h2, ?_, .inr ⟨h1, q, hq1, d, _, hd, rfl⟩⟩
        have : (executedWorld w x q.id d).tx x.id = some (x.executed q.id _ _) :=
          (tx_setTx_some (w := { w with stores := _ }) ht (by intro _; rfl)).trans (ite_eq_left rfl)
        rw [this]; simpa using executed_ne hq1 hq2
    | land hl =>
      obtain ⟨h1, -, h2, ⟨hd, hr, hm, rfl⟩ | ⟨hd, hs, rfl⟩ | ⟨hd, hs, rfl⟩⟩ := land_cases hl
      · have hx1 := (tx_setTx_some (f := fun x => { x with commits := x.commits - 1 }) ht (by intro _; rfl)).trans (ite_eq_left (rfl : x.id = x.id))
        by_cases hf : x.st = .finished
        · left; simp only [abortTx, hx1, hf, ite_true]; rfl
        · obtain ⟨_, _, h3, h4, _⟩ := abortTx_view o x.doomed hx1 hf
          rw [hund] at h3
          exact .inr ⟨x.id, x, ht, hf, by rw [h4]; simpa using aborted_ne hf, .inl h3⟩
      · exact .inl rfl
      · exact .inl rfl

/-- The set of stores is fixed. -/
theorem later_hasStore {p o w w' n} (hu : o.undoLog = false) (hi : Inv p o w) (hl : Later p o w w') : hasStore w'.stores n ↔ hasStore w.stores n := by
  induction hl with
  | refl => rfl
  | step hl hw ih =>
    refine Iff.trans ?_ ih
    rcases step_stores hu (hl.inv hi) hw with h | ⟨_, _, _, _, _, h | ⟨_, _, _, _, _, _, h⟩⟩ <;> rw [h]
    · exact hasStore_restore
    · exact hasStore_setStore

/-! ## The snapshot survives until the transaction ends -/

/-- A running transaction still has its snapshot, or it can only complete. -/
def Undoable (b : List (Nat × Store)) (x : Tx) : Prop :=
  x.started = true ∧ (x.before = b ∨ x.st = .finished ∨
    (x.st = .committing ∧ x.pending = none ∧ x.doomed = none ∧ ∀ q ∈ x.reqs, q.result.isSome))

theorem Act.undoable {p o C E S S' x T L x' T' L' b} (a : Act p o C E S S' x T L x' T' L') (hk : TxOk p o x T L)
    (h : Undoable b x) : Undoable b x' := by
  obtain ⟨h1, h2⟩ := h
  have hc : x.cleanup = false := by have := hk.newNotStarted; cases h : x.cleanup <;> simp_all
  have hs := hk.starts
  have hd := hk.doomedSt
  have := x.startQueued.toNat_le
  cases a <;>
    simp_all [Undoable, Tx.committed, Tx.aborted, Tx.cleaned, Tx.delivered, Tx.executed] <;> grind [firstError]

/-- A transaction that finishes with its abort event queued has restored its snapshot at that step. -/
theorem Act.finish {p o C E S S' x T L x' T' L' b e} (hu : o.undoLog = false) (a : Act p o C E S S' x T L x' T' L') (hk : TxOk p o x T L)
    (h : Undoable b x) (h1 : x.st ≠ .finished) (h2 : x'.st = .finished) (h3 : Task.abortEvent x.id e ∈ T') :
    S' = restore b S := by
  obtain ⟨h4, h5⟩ := h
  have ho := hk.order
  cases a <;>
    simp_all [Tx.committed, Tx.aborted, Tx.cleaned, Tx.delivered, Tx.executed, undone] <;> grind

/-- `AbortRestores` without the hypotheses it does not need, for every choice of amendments. -/
theorem abort_restores {p o w w₁ w₂ t x x₁ x₂ n e} (hu : o.undoLog = false) (hi : Inv p o w)
    (hx : w.tx t = some x) (hs : x.started = true) (hb : ∀ s ∈ x.before, getStore w.stores s.1 = s.2)
    (hn : n ∈ x.before.map (·.1)) (hl : Later p o w w₁) (hx₁ : w₁.tx t = some x₁) (hf₁ : x₁.st ≠ .finished)
    (hw : w₂ ∈ next p o w₁) (hx₂ : w₂.tx t = some x₂) (hf₂ : x₂.st = .finished) (he : Task.abortEvent t e ∈ w₂.tasks) :
    getStore w₂.stores n = getStore w.stores n := by
  have hU : ∃ x₁, w₁.tx t = some x₁ ∧ Undoable x.before x₁ := by
    clear hx₁ hf₁ hw
    induction hl with
    | refl => exact ⟨x, hx, hs, .inl rfl⟩
    | step hl hw ih =>
      obtain ⟨x1, h1, h2⟩ := ih
      obtain ⟨x2, h3⟩ := step_tx (hl.inv hi) hw h1
      exact ⟨x2, h3, (step_act (hl.inv hi) hw h1 h3).undoable ((hl.inv hi).tx _ _ h1) h2⟩
  obtain ⟨_, h1, hU⟩ := hU
  cases h1.symm.trans hx₁
  have hi₁ := hl.inv hi
  have he : Task.abortEvent x₁.id e ∈ w₂.tasksOf t := by
    simp [World.tasksOf, he, Task.about, tx_id hx₁]
  have hr := (step_act hi₁ hw hx₁ hx₂).finish hu (hi₁.tx _ _ hx₁) hU hf₁ hf₂ he
  by_cases h : hasStore w.stores n
  · rw [hr]
    exact getStore_restore (fun s hs hsn => by rw [← hb s hs, hsn]) hn ((later_hasStore hu hi hl).2 h)
  · rw [getStore_absent h, getStore_absent]
    rw [hr, hasStore_restore, later_hasStore hu hi hl]; exact h

theorem abortRestores {o : Opts} (hu : o.undoLog = false) : AbortRestores o := by
  intro p stores w w₁ w₂ t x x₁ x₂ d n e _ _ hr hx hs _ _ _ hne hb hd _ hn hl hx₁ hf₁ hw hx₂ hf₂ he
  refine abort_restores hu hr.inv hx hs hb ?_ hl hx₁ hf₁ hw hx₂ hf₂ he
  rcases (hr.inv.tx t x hx).before with h | ⟨d', h1, h2⟩
  · simp [h] at hne
  · rw [tx_id hx, hd] at h1; cases h1; exact h2 ▸ hn

theorem amended_abortRestores : AbortRestores amended := abortRestores rfl

/-! ## From the start -/

/-- If a read/write transaction starts at `w`, and later a step finishes it by aborting, then after that step the stores
in its scope are as they were at `w`. Unlike `AbortRestores`, this assumes nothing about the snapshot. -/
def AbortRestoresFromStart (o : Opts) : Prop :=
  ∀ p stores w w' w₁ w₂ t x x' x₁ x₂ d n e, Reachable p o stores w →
    w.tx t = some x → x.started = false → w' ∈ next p o w → w'.tx t = some x' → x'.started = true →
    p.txs[t]? = some d → d.rw = true → n ∈ d.scope →
    Later p o w' w₁ → w₁.tx t = some x₁ → x₁.st ≠ .finished →
    w₂ ∈ next p o w₁ → w₂.tx t = some x₂ → x₂.st = .finished → Task.abortEvent t e ∈ w₂.tasks →
    getStore w₂.stores n = getStore w.stores n

theorem Act.starting {p o C E S S' x T L x' T' L'} (a : Act p o C E S S' x T L x' T' L') (h : x.started = false)
    (h' : x'.started = true) {d} (hd : p.txs[x.id]? = some d) (hw : d.rw = true) :
    x'.before = (d.scope.map fun n => (n, getStore S n)) ∧ S' = S := by
  cases a <;> simp_all [Tx.committed, Tx.aborted, Tx.cleaned, Tx.delivered] <;> grind

theorem abortRestoresFromStart {o : Opts} (hu : o.undoLog = false) : AbortRestoresFromStart o := by
  intro p stores w w' w₁ w₂ t x x' x₁ x₂ d n e hr hx hs hw hx' hs' hd hrw hn hl hx₁ hf₁ hw₂ hx₂ hf₂ he
  have hi := hr.inv
  have ⟨hb, hS⟩ := (step_act hi hw hx hx').starting hs hs' (tx_id hx ▸ hd) hrw
  rw [← hS]
  refine abort_restores hu (hr.step hw).inv hx' hs' ?_ ?_ hl hx₁ hf₁ hw₂ hx₂ hf₂ he
  · simp [hb, hS]
  · simpa [hb] using hn

/-! ## Nobody else writes -/

/-- While a read/write transaction runs, a step that changes a store in its scope is a step of that transaction. -/
def OnlyOwnWrites (o : Opts) : Prop :=
  ∀ p stores w w' t x d n, p.Scoped → Reachable p o stores w → w.tx t = some x → x.started = true → x.st ≠ .finished →
    p.txs[t]? = some d → d.rw = true → n ∈ d.scope → w' ∈ next p o w →
    getStore w'.stores n ≠ getStore w.stores n → w'.tx t ≠ some x

theorem onlyOwnWrites {o : Opts} (hu : o.undoLog = false) (ho : o.cleanupOnlyActive = true) : OnlyOwnWrites o := by
  intro p stores w w' t x d n hsc hr hx hs hf hd hrw hn hw hne
  have hi := hr.inv
  rcases step_stores hu hi hw with h | ⟨s, y, hy, hfy, hch, h⟩
  · exact absurd (by rw [h]) hne
  cases tx_id hy
  by_cases hst : y.id = t
  · subst hst; cases hy.symm.trans hx; exact hch
  -- another transaction `y` changed the stores; it is running too, so it shares no store with `x`
  exfalso
  have disjoint : y.started = true → ∀ a, p.txs[y.id]? = some a → n ∉ a.scope := fun hsy a ha hna => by
    rcases exclusive ho p stores w x y d a hr (tx_mem hx) (tx_mem hy) (by rw [tx_id hx]; exact Ne.symm hst)
      (tx_id hx ▸ hd) ha ⟨n, hn, hna⟩ (.inl hrw) hs hsy with h | h
    · exact hf h
    · exact hfy h
  have hk := hi.tx _ _ hy
  rcases h with h | ⟨hsy, q, hq, d', s, hd', h⟩
  · refine hne (h ▸ getStore_restore_other fun hnb => ?_)
    rcases hk.before with hb | ⟨a, ha, hb⟩
    · simp [hb] at hnb
    · refine disjoint ?_ a ha (hb ▸ hnb)
      cases hsy : y.started with
      | true => rfl
      | false => simp [(hk.notStarted hsy).1] at hnb
  · obtain ⟨d'', a, h1, h2, h3⟩ := hk.known q hq
    cases h1.symm.trans hd'
    have := disjoint hsy a h3
    have hin : d'.store ∈ a.scope := hsc d' (List.mem_of_getElem? hd') a (h2 ▸ h3)
    refine hne ?_
    rw [h, getStore_setStore, ite_eq_right (fun e : d'.store = n => this (e ▸ hin))]

theorem amended_onlyOwnWrites : OnlyOwnWrites amended := onlyOwnWrites rfl rfl

#print axioms amended_abortRestores
#print axioms abortRestoresFromStart
#print axioms amended_onlyOwnWrites
end Idb.Tx
