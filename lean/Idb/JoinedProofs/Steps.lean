import Idb.JoinedProofs.Books
import Idb.JoinedProofs.Replay
/-! # What a step does to the data

Every step places a request, performs one, aborts one transaction, or leaves the stores, the requests and what is needed
for undoing as they were (`step_kind`). -/
namespace Idb.Tx
variable [Backend]

/-- Nothing that matters for the data changes, except that a transaction starts or lands. -/
def Calm (p : Prog) (w : World) (x x' : Tx) : Prop :=
  x'.ran = x.ran ∧ x'.dead = x.dead ∧ x'.placed = x.placed ∧
  ((x'.journal = x.journal ∧ x'.before = x.before ∧ x'.started = x.started) ∨
   (x.started = false ∧ x'.started = true ∧ x'.journal = x.journal ∧ x'.before = snapshot p w x.id) ∨
   (x'.journal = [] ∧ x'.before = [] ∧ x'.started = x.started))

theorem commitTx_placed {o w t} : (commitTx o w t).placed = w.placed := by simp only [commitTx]; split <;> rfl
theorem abortTx_placed {o w t e} : (abortTx o w t e).placed = w.placed := by
  simp only [abortTx]; split
  · rfl
  · split <;> rfl

theorem Calm.refl {p w x} : Calm p w x x := ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩

inductive Kind (p : Prog) (o : Opts) (w w' : World) : Prop
  | calm : w'.stores = w.stores → w'.placed = w.placed →
      (∀ t x, w.tx t = some x → ∃ x', w'.tx t = some x' ∧ Calm p w x x') →
      (∀ t, w.tx t = none → w'.tx t = none ∨ w'.tx t = some { id := t }) → Kind p o w w'
  | place (r d x) : r ∉ w.placed → p.reqs[r]? = some d → w.tx d.tx = some x → x.st = .active →
      w'.stores = w.stores → w'.placed = r :: w.placed →
      (∀ t, w'.tx t = if t = d.tx then some { x with reqs := x.reqs ++ [{ id := r }], placed := x.placed ++ [r] } else w.tx t) →
      Kind p o w w'
  | execute (x q d) : w.tx x.id = some x → x.started = true → x.st ≠ .finished → q ∈ x.reqs → q.result = none →
      x.reqs.find? (·.result.isNone) = some q → p.reqs[q.id]? = some d → w' = executedWorld w x q.id d → Kind p o w w'
  | abort (x x') : w.tx x.id = some x → x.st ≠ .finished → w'.tx x.id = some x' → x'.ran = [] → x'.dead = true →
      x'.journal = [] → x'.placed = x.placed → w'.stores = undone o x w.stores → w'.placed = w.placed →
      (∀ t, t ≠ x.id → w'.tx t = w.tx t) → Kind p o w w'

/-- A step that changes one transaction and nothing that matters for the data. -/
theorem Kind.one {p o w w'} {t x x'} (hx : w.tx t = some x) (hs : w'.stores = w.stores) (hp : w'.placed = w.placed)
    (h : ∀ t', w'.tx t' = if t' = t then some x' else w.tx t') (hc : Calm p w x x') : Kind p o w w' := by
  refine .calm hs hp (fun t' y hy => ?_) (fun t' ht => .inl ?_)
  · by_cases e : t' = t
    · subst e; cases hx.symm.trans hy; exact ⟨x', by simp [h], hc⟩
    · exact ⟨y, by simp [h, e, hy], .refl⟩
  · rw [h]; split
    · rename_i e; subst e; simp_all
    · exact ht

theorem Kind.none {p o w w'} (hs : w'.stores = w.stores) (hp : w'.placed = w.placed) (h : ∀ t, w'.tx t = w.tx t) :
    Kind p o w w' := .calm hs hp (fun t x hx => ⟨x, by rw [h, hx], .refl⟩) (fun t ht => .inl (by rw [h, ht]))

theorem Kind.abort' {p o w w' x} (hx : w.tx x.id = some x) (hs : x.st ≠ .finished) {x'} (h : ∀ t, w'.tx t = if t = x.id then some x' else w.tx t)
    (h1 : x'.ran = []) (h2 : x'.dead = true) (h3 : x'.journal = []) (h4 : x'.placed = x.placed)
    (hS : w'.stores = undone o x w.stores) (hp : w'.placed = w.placed) : Kind p o w w' :=
  .abort x x' hx hs (by simp [h]) h1 h2 h3 h4 hS hp (fun t e => by simp [h, e])

theorem step_kind {p o w w'} (hi : Inv p o w) (hw : w' ∈ next p o w) : Kind p o w w' := by
  rcases next_cases.1 hw with ⟨s, main, hm, rfl⟩ | ⟨hm, a, tasks, ht, rfl⟩ | ⟨x, hx, hb⟩
  · cases s with
    | run i =>
      cases i with
      | openTx t =>
        simp only [runStep, runInstr]; split
        · exact .none rfl rfl fun _ => rfl
        · rename_i ht
          refine .calm rfl rfl (fun t' x hx => ⟨x, ?_, .refl⟩) (fun t' ht' => ?_)
          · simp only [World.tx] at hx ⊢; simp [hx]
          · by_cases e : t' = t
            · subst e; right; simp only [World.tx] at ht' ⊢; simp [ht']
            · left; simp only [World.tx] at ht' ⊢; simp [ht', Ne.symm e]
      | place r =>
        simp only [runStep, runInstr]
        split
        · exact .none rfl rfl fun _ => rfl
        rename_i hr
        split
        · exact .none rfl rfl fun _ => rfl
        rename_i d hd
        split
        · rename_i x td hx htd
          split
          · exact .none rfl rfl fun _ => rfl
          split
          · exact .none rfl rfl fun _ => rfl
          rename_i hst _
          exact .place r d x hr hd hx (by simpa using hst) rfl rfl (fun _ => tx_setTx_some (w := { w with main }) hx (by intro _; rfl))
        · exact .none rfl rfl fun _ => rfl
      | commit t =>
        simp only [runStep, runInstr]
        split
        · exact .none rfl rfl fun _ => rfl
        rename_i x hx
        split
        · exact .none rfl rfl fun _ => rfl
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := commitTx_view o (w := { w with main }) hx
        exact .one hx c3 commitTx_placed c4 (by simp [Calm, Tx.committed])
      | abort t =>
        simp only [runStep, runInstr]
        split
        · exact .none rfl rfl fun _ => rfl
        rename_i x hx
        split
        · exact .none rfl rfl fun _ => rfl
        rename_i hst
        cases tx_id hx
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abortTx_view o none (w := { w with main }) hx (by simp_all)
        exact .abort' hx (by simp_all) c4 rfl rfl rfl rfl c3 abortTx_placed
      | prevent => exact .none rfl rfl fun _ => rfl
      | throw => exact .none rfl rfl fun _ => rfl
    | cleanup =>
      refine .calm rfl rfl (fun t x hx => ⟨x.cleaned o, ?_, ?_⟩) (fun t ht => .inl ?_)
      · suffices ∀ l : List Tx, (l.map (Tx.cleaned o)).find? (·.id = t) = (l.find? (·.id = t)).map (Tx.cleaned o) by
          show (w.txs.map _).find? _ = _; have := this w.txs; simp only [World.tx] at hx; rw [hx] at this; exact this
        intro l
        have : ∀ x : Tx, (x.cleaned o).id = x.id := by intro x; simp only [Tx.cleaned]; split <;> rfl
        induction l with
        | nil => rfl
        | cons y l ih => simp only [List.map_cons, List.find?_cons, ih, this]; grind
      · unfold Tx.cleaned; split <;> exact ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
      · show (w.txs.map _).find? _ = none
        rw [List.find?_eq_none]; intro y hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        have := List.find?_eq_none.1 ht z hz
        split <;> exact this
    | after t e =>
      simp only [runStep, afterEvent]
      split
      · exact .none rfl rfl fun _ => rfl
      rename_i x hx
      have hx : w.tx t = some x := hx
      split
      · split
        · exact .none rfl rfl fun _ => rfl
        · exact .one hx rfl rfl (fun _ => tx_setTx_some (w := { w with main }) hx (by intro _; rfl)) ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
      rename_i hs
      cases tx_id hx
      let w1 := ({ w with main := main } : World).setTx x.id fun x => { x with st := .inactive }
      let x1 : Tx := { x with st := .inactive }
      have v1 : ∀ t', w1.tx t' = if t' = x.id then some x1 else w.tx t' := fun _ =>
        tx_setTx_some (w := { w with main }) hx (by intro _; rfl)
      have hx1 : w1.tx x.id = some x1 := by simp [v1]
      have hs : x.st = .active := by simpa using hs
      have deact : Kind p o w w1 := .one hx rfl rfl (x' := x1) v1 ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
      have commit : Kind p o w (commitTx o w1 x.id) := by
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := commitTx_view o hx1
        exact .one hx c3 commitTx_placed (x' := x1.committed o (lateError o w1 x1)) (fun t' => (c4 t').trans (by rw [v1]; split <;> rfl))
          ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
      have abort : ∀ e, Kind p o w (abortTx o w1 x.id e) := fun e => by
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abortTx_view o e hx1 (by simp [x1])
        exact .abort' hx (by simp [hs]) (x' := x1.aborted) (fun t' => (c4 t').trans (by rw [v1]; split <;> rfl)) rfl rfl rfl rfl c3
          abortTx_placed
      have both : ∀ e, Kind p o w (commitTx o (abortTx o w1 x.id e) x.id) := fun e => by
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abortTx_view o e hx1 (by simp [x1])
        have hx2 : (abortTx o w1 x.id e).tx x.id = some x1.aborted := by simp [c4]
        obtain ⟨d1, d2, d3, d4, d5, d6⟩ := commitTx_view o hx2
        exact .abort' hx (by simp [hs]) (x' := x1.aborted.committed o (lateError o (abortTx o w1 x.id e) x1.aborted))
          (fun t' => (d4 t').trans (by rw [c4, v1]; split <;> rfl)) rfl rfl rfl rfl (d3.trans c3) (commitTx_placed.trans abortTx_placed)
      cases e <;> simp only
      · split
        · split
          · exact abort _
          · split
            · exact both _
            · exact abort _
        · split
          · exact commit
          · exact deact
      · split
        · exact abort _
        split
        · exact abort _
        split
        · exact commit
        · exact deact
  · cases a with
    | start t =>
      cases hx : w.tx t with
      | none =>
        refine .none rfl rfl fun t' => ?_
        show (World.setTx { w with tasks } t _).tx t' = _
        rw [tx_setTx (by intro _; rfl)]; split
        · rename_i e; subst e; show Option.map _ (w.tx _) = _; rw [hx]; rfl
        · rfl
      | some x =>
        cases tx_id hx
        refine .one hx rfl rfl (fun _ => tx_setTx_some (w := { w with tasks }) hx (by intro _; rfl)) ⟨rfl, rfl, rfl, ?_⟩
        cases hs : x.started
        · exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
        · exfalso
          have h1 := (hi.tx _ _ hx).starts
          have h2 : Task.start x.id ∈ w.tasksOf x.id := by simp [World.tasksOf, ht, Task.about]
          have h3 := List.count_pos_iff.2 h2
          have := x.startQueued.toNat_le
          simp [hs] at h1; omega
    | deliver t r res =>
      cases hx : w.tx t with
      | none =>
        refine .none (by cases res <;> rfl) (by cases res <;> rfl) fun t' => ?_
        have : (runTask p { w with tasks } (.deliver t r res)).tx t' = (World.setTx { w with tasks } t
            fun x => { x with reqs := x.reqs.filter (·.id ≠ r), st := if x.st = .inactive then .active else x.st }).tx t' := by
          cases res <;> rfl
        rw [this, tx_setTx (by intro _; rfl)]; split
        · rename_i e; subst e; show Option.map _ (w.tx _) = _; rw [hx]; rfl
        · rfl
      | some x =>
        refine .one hx (by cases res <;> rfl) (by cases res <;> rfl) (x' := x.delivered r) (fun t' => ?_) ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
        have : (runTask p { w with tasks } (.deliver t r res)).tx t' = (World.setTx { w with tasks } t
            fun x => { x with reqs := x.reqs.filter (·.id ≠ r), st := if x.st = .inactive then .active else x.st }).tx t' := by
          cases res <;> rfl
        rw [this]; exact tx_setTx_some (w := { w with tasks }) hx (by intro _; rfl)
    | aborted r => exact .none rfl rfl fun _ => rfl
    | complete t =>
      cases hx : w.tx t with
      | none =>
        refine .none rfl rfl fun t' => ?_
        show (World.setTx { w with tasks } t _).tx t' = _
        rw [tx_setTx (by intro _; rfl)]; split
        · rename_i e; subst e; show Option.map _ (w.tx _) = _; rw [hx]; rfl
        · rfl
      | some x =>
        exact .one hx rfl rfl (fun _ => tx_setTx_some (w := { w with tasks }) hx (by intro _; rfl)) ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    | abortEvent t e => exact .none rfl rfl fun _ => rfl
  · have ht := mem_tx hi.nodup hx
    cases hb with
    | queueStart => exact .one ht rfl rfl (fun _ => tx_setTx_some ht (by intro _; rfl)) ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    | prose =>
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := commitTx_view o ht
      exact .one ht c3 commitTx_placed c4 ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    | execute he =>
      obtain ⟨h1, h2, q, hq1, hq2, hq3, d, hd, ⟨hs, e, rfl⟩ | rfl⟩ := execute_cases he
      · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abortTx_view o (some e) ht h2
        exact .abort' ht h2 c4 rfl rfl rfl rfl c3 abortTx_placed
      · exact .execute x q d ht h1 h2 hq1 hq2 hq3 hd rfl
    | land hl =>
      obtain ⟨h1, h1', h2, ⟨hd, hr, hm, rfl⟩ | ⟨hd, hs, rfl⟩ | ⟨hd, hs, rfl⟩⟩ := land_cases hl
      all_goals
        have v1 := fun t' => tx_setTx_some (t' := t') (f := fun x => { x with commits := x.commits - 1 }) ht (by intro _; rfl)
        have hx1 := (v1 x.id).trans (ite_eq_left rfl)
      · by_cases hf : x.st = .finished
        · have : abortTx o (w.setTx x.id fun x => { x with commits := x.commits - 1 }) x.id x.doomed =
            (w.setTx x.id fun x => { x with commits := x.commits - 1 }) := by simp only [abortTx, hx1, hf, ite_true]
          rw [this]
          exact .one ht rfl rfl v1 ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
        · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abortTx_view o x.doomed hx1 hf
          exact .abort' ht hf (x' := { x with commits := x.commits - 1 }.aborted) (fun t' => (c4 t').trans (by rw [v1]; split <;> rfl))
            rfl rfl rfl rfl c3 abortTx_placed
      · exact .one ht rfl rfl (x' := { x with commits := x.commits - 1, before := [], journal := [] })
          (fun t' => (tx_setTx_some hx1 (by intro _; rfl)).trans (by rw [v1]; split <;> rfl))
          ⟨rfl, rfl, rfl, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
      · exact .one ht rfl rfl v1 ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩

#print axioms step_kind

end Idb.Tx
