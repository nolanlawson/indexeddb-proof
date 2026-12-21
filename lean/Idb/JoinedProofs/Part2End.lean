import Idb.JoinedProofs.Part2
/-! # Part 2, at the end: the completed transactions, one after another

Two more invariants: a transaction's requests are those placed against it, in order (`PlacedOk`), and an event reports
a result the transaction still has, unless it was aborted (`EvOk`). -/
namespace Idb.Tx
variable [Backend]

theorem Act.dead_mono {p o C E S S' x T L x' T' L'} (a : Act p o C E S S' x T L x' T' L') (h : x.dead = true) :
    x'.dead = true := by
  cases a <;> first | exact h | simp [Tx.aborted, Tx.committed, Tx.executed, Tx.delivered, h] | (simp only [Tx.cleaned]; split <;> exact h)

theorem Act.ran_mono {p o C E S S' x T L x' T' L'} (a : Act p o C E S S' x T L x' T' L') (h : x'.dead = false) {e}
    (he : e ∈ x.ran) : e ∈ x'.ran := by
  cases a with
  | abort | landAbort | abortCommit => simp [Tx.aborted, Tx.committed] at h
  | execute => simp [Tx.executed, he]
  | cleanup => simp only [Tx.cleaned]; split <;> exact he
  | _ => first | exact he | simp [Tx.committed, Tx.delivered, he]

def PlacedOk (p : Prog) (w : World) : Prop :=
  (∀ r ∈ w.placed, ∃ d, p.reqs[r]? = some d ∧ ∃ x, w.tx d.tx = some x) ∧
  ∀ t x, w.tx t = some x → x.placed = w.requestsOf p t

theorem placedOk_step {p o w w'} (hi : Inv p o w) (hw : w' ∈ next p o w) (h : PlacedOk p w) : PlacedOk p w' := by
  obtain ⟨h1, h2⟩ := h
  have keep : ∀ r ∈ w.placed, ∃ d, p.reqs[r]? = some d ∧ ∃ x, w'.tx d.tx = some x := fun r hr => by
    obtain ⟨d, hd, x, hx⟩ := h1 r hr
    exact ⟨d, hd, step_tx hi hw hx⟩
  have absent : ∀ t, w.tx t = none → w.requestsOf p t = [] := fun t ht => by
    simp only [World.requestsOf, List.filter_eq_nil_iff, List.mem_reverse]
    intro r hr
    obtain ⟨d, hd, x, hx⟩ := h1 r hr
    simp only [hd, Option.any_some, decide_eq_true_eq]
    intro e; rw [e] at hx; simp [ht] at hx
  cases step_kind hi hw with
  | calm hs hp hold hnew =>
    refine ⟨fun r hr => keep r (hp ▸ hr), fun t x' hx' => ?_⟩
    unfold World.requestsOf; rw [hp]
    cases hx : w.tx t with
    | some x =>
      obtain ⟨y, hy, c⟩ := hold t x hx
      cases hy.symm.trans hx'
      rw [c.2.2.1]; exact h2 t x hx
    | none =>
      rcases hnew t hx with e | e <;> rw [e] at hx' <;> cases hx'
      exact (absent t hx).symm
  | place r d x hr hd hx hst hs hp hv =>
    refine ⟨fun r' hr' => ?_, fun t x' hx' => ?_⟩
    · rw [hp] at hr'
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact ⟨d, hd, by rw [hv, if_pos rfl]; exact ⟨_, rfl⟩⟩
      · obtain ⟨d', hd', y, hy⟩ := h1 r' hr'
        refine ⟨d', hd', ?_⟩
        rw [hv]; split
        · simp
        · exact ⟨y, hy⟩
    · unfold World.requestsOf; rw [hp, hv] at *
      simp only [List.reverse_cons, List.filter_append, List.filter_cons, List.filter_nil, hd, Option.any_some,
        decide_eq_true_eq]
      split at hx'
      · rename_i e; subst e; cases hx'
        rw [h2 _ x hx]; simp [World.requestsOf]
      · rename_i e
        rw [h2 t x' hx']; simp [World.requestsOf, Ne.symm e]
  | execute x q d hx _ _ _ _ _ _ he =>
    subst he
    refine ⟨fun r hr => keep r hr, fun t x' hx' => ?_⟩
    rw [executed_tx hx] at hx'
    show _ = w.requestsOf p t
    split at hx'
    · rename_i e; subst e; cases hx'; exact h2 _ x hx
    · exact h2 t x' hx'
  | abort x x' hx _ hx1 _ _ _ hpl _ _ hp hother =>
    refine ⟨fun r hr => keep r (hp ▸ hr), fun t y hy => ?_⟩
    unfold World.requestsOf; rw [hp]
    by_cases e : t = x.id
    · subst e; cases hx1.symm.trans hy; rw [hpl]; exact h2 _ x hx
    · rw [hother t e] at hy; exact h2 t y hy

/-- What a request's event reported is still among its transaction's results, unless that was aborted. -/
def EvOk (p : Prog) (w : World) : Prop :=
  (∀ r res, Ev.success r res ∈ w.log → ∀ d, p.reqs[r]? = some d → ∃ x, w.tx d.tx = some x ∧ (x.dead = false → (r, res) ∈ x.ran)) ∧
  (∀ r e, Ev.error r e ∈ w.log → ∀ d, p.reqs[r]? = some d → ∃ x, w.tx d.tx = some x ∧ (x.dead = false → (r, .err e) ∈ x.ran)) ∧
  (∀ r, Task.aborted r ∈ w.tasks → ∀ d, p.reqs[r]? = some d → ∃ x, w.tx d.tx = some x ∧ x.dead = true)

theorem evOk_step {p o w w'} (hj : JInv p o w) (hw : w' ∈ next p o w) (h : EvOk p w) : EvOk p w' := by
  have g := good_next hj.inv hw
  obtain ⟨hlog, htasks⟩ := step_events hj.inv hw
  -- results kept
  have keep : ∀ {e} t x, w.tx t = some x → (x.dead = false → e ∈ x.ran) → ∃ x', w'.tx t = some x' ∧ (x'.dead = false → e ∈ x'.ran) :=
    fun t x hx he => by
      obtain ⟨x', hx', -, a⟩ := g.act t x hx
      refine ⟨x', hx', fun hd => a.ran_mono hd (he ?_)⟩
      cases e : x.dead
      · rfl
      · simp [a.dead_mono e] at hd
  have keepDead : ∀ t x, w.tx t = some x → x.dead = true → ∃ x', w'.tx t = some x' ∧ x'.dead = true := fun t x hx hd => by
    obtain ⟨x', hx', -, a⟩ := g.act t x hx
    exact ⟨x', hx', a.dead_mono hd⟩
  -- a delivery at the head of the queue
  have deliv : ∀ t r res tasks, w.tasks = .deliver t r res :: tasks → ∀ d, p.reqs[r]? = some d →
      ∃ x, w.tx d.tx = some x ∧ (x.dead = false → (r, res) ∈ x.ran) := by
    intro t r res tasks ht d hd
    have hT : Task.deliver t r res ∈ w.tasksOf t := by simp [World.tasksOf, ht, Task.about]
    cases hx : w.tx t with
    | none => simp [(hj.inv.absent t hx).1] at hT
    | some x =>
      cases tx_id hx
      obtain ⟨h1, -, q, hq, hqr, -⟩ := (hj.books _ x hx).deliver r res hT
      obtain ⟨d0, -, e1, e2, -⟩ := (hj.inv.tx _ x hx).known q hq
      rw [hqr, hd] at e1; cases e1
      exact ⟨x, by rw [e2]; exact hx, fun _ => h1⟩
  refine ⟨fun r res hr d hd => ?_, fun r e hr d hd => ?_, fun r hr d hd => ?_⟩
  · rcases hlog _ hr with hr | hr | ⟨t, r', res', tasks, -, ht, he⟩ | ⟨r', tasks, -, -, he⟩
    · obtain ⟨x, hx, h'⟩ := h.1 r res hr d hd; exact keep _ x hx h'
    · simp [Ev.isResult] at hr
    · cases res' <;> simp at he <;> obtain ⟨rfl, rfl⟩ := he <;>
        obtain ⟨x, hx, h'⟩ := deliv t r _ tasks ht d hd <;> exact keep _ x hx h'
    · cases he
  · rcases hlog _ hr with hr | hr | ⟨t, r', res', tasks, -, ht, he⟩ | ⟨r', tasks, -, ht, he⟩
    · obtain ⟨x, hx, h'⟩ := h.2.1 r e hr d hd; exact keep _ x hx h'
    · simp [Ev.isResult] at hr
    · cases res' <;> simp at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨x, hx, h'⟩ := deliv t r _ tasks ht d hd; exact keep _ x hx h'
    · simp at he; obtain ⟨rfl, rfl⟩ := he
      obtain ⟨x, hx, hd'⟩ := h.2.2 r (by rw [ht]; exact .head _) d hd
      obtain ⟨x', hx', hd''⟩ := keepDead _ x hx hd'
      exact ⟨x', hx', fun c => by simp [hd''] at c⟩
  · rcases htasks r hr with hr | ⟨x, hx, -, ⟨q, hq, hqr⟩, -, x', hx', hd'⟩
    · obtain ⟨y, hy, hd'⟩ := h.2.2 r hr d hd; exact keepDead _ y hy hd'
    · obtain ⟨d0, -, e1, e2, -⟩ := (hj.inv.tx _ x hx).known q hq
      rw [hqr, hd] at e1; cases e1
      exact ⟨x', by rw [e2]; exact hx', hd'⟩

theorem Reachable.placedOk {p o S0 w} (h : Reachable p o S0 w) : PlacedOk p w := by
  induction h with
  | init => exact ⟨by simp [Tx.init], fun t x hx => by simp [Tx.init, World.tx] at hx⟩
  | step hr hw ih => exact placedOk_step hr.jinv.inv hw ih

theorem Reachable.evOk {p o S0 w} (h : Reachable p o S0 w) : EvOk p w := by
  induction h with
  | init => exact ⟨by simp [Tx.init], by simp [Tx.init], by simp [Tx.init]⟩
  | step hr hw ih => exact evOk_step hr.jinv hw ih

/-! ## The end -/

omit [Backend] in
theorem flatMap_filter {α β} (l : List α) (c : α → Bool) (f : α → List β) :
    (l.filter c).flatMap f = l.flatMap fun a => if c a then f a else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : c a <;> simp [List.filter_cons, h, ih]

theorem complete_any {w : World} {t} :
    (w.log.any fun | .complete t' => t' = t | _ => false) = true ↔ Ev.complete t ∈ w.log := by
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨e, he, h⟩
    cases e <;> simp at h
    subst h; exact he
  · intro h; exact ⟨_, h, by simp⟩

theorem complete_endings {w : World} {t} : Ev.complete t ∈ w.endingsOf t ↔ Ev.complete t ∈ w.log := by
  simp [World.endingsOf, isEnding]

/-- When every transaction has finished, what ran is the completed transactions' requests, one transaction after another. -/
theorem ran_serial {p o S0 w} (ht : o.throwTerminates = true) (h : Reachable p o S0 w) (hf : ∀ x ∈ w.txs, x.st = .finished) :
    w.ran.map (·.1) = w.serial p := by
  have j := h.jinv
  have pl := h.placedOk
  unfold World.ran World.serial World.completed
  rw [List.map_flatMap, flatMap_filter]
  refine flatMap_congr' fun t hti => ?_
  obtain ⟨x, hx⟩ := tx_of_ids j.inv.nodup hti
  have b := j.books t x hx
  have k := j.inv.tx t x hx
  simp only [seg, hx, ← pl.2 t x hx]
  have e := tx_id hx
  subst e
  split
  · rename_i hc0
    have hc : Ev.complete x.id ∈ w.log := complete_any.1 hc0
    have hc' : Task.complete x.id ∈ w.tasksOf x.id ∨ Ev.complete x.id ∈ w.endingsOf x.id := .inr (complete_endings.2 hc)
    cases hd : x.dead
    · rw [b.live hd]
      have : x.waiting = [] := by
        unfold Tx.waiting
        rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro q hq; have := (k.completed hc').2.1 q hq; cases e : q.result <;> simp_all
      simp [this]
    · rw [(b.dead hd).1, b.deadCompleted ht hc' hd]; rfl
  · rename_i hc0
    have hc : Ev.complete x.id ∉ w.log := fun c => hc0 (complete_any.2 c)
    rcases b.finished (hf x (tx_mem hx)) with hd | ⟨hc', -⟩
    · rw [(b.dead hd).1]; rfl
    · exact absurd (complete_endings.1 hc') hc

/-- Part 2, for any stores that obey `Laws Ok`. Undoing a recorded change gives the old store back only for a well-formed
store (`Laws.undo`), so when aborts undo the log, the initial stores must be well formed. -/
theorem addsUp_of {Ok} (L : Laws Ok) {o : Opts} (ht : o.throwTerminates = true)
    (hmode : o.undoLog = true ∨ o.cleanupOnlyActive = true) :
    ∀ p stores w, p.Scoped → (o.undoLog = true → ∀ n, Ok n (getStore stores n)) → Reachable p o stores w →
      (∀ x ∈ w.txs, x.st = .finished) →
    (∀ n, getStore w.stores n = getStore (replay p stores (w.serial p)).1 n) ∧
    ∀ r ∈ w.serial p,
      (∀ res, Ev.success r res ∈ w.log → (r, res) ∈ (replay p stores (w.serial p)).2) ∧
      (∀ e, Ev.error r e ∈ w.log → (r, .err e) ∈ (replay p stores (w.serial p)).2) := by
  intro p stores w hS h0 h hf
  have d := h.dinv L hS h0 hmode
  have hs := ran_serial ht h hf
  have ev := h.evOk
  have pl := h.placedOk
  rw [← hs, d.res]
  refine ⟨fun n => (d.same n).1, fun r hr => ?_⟩
  -- the request's transaction completed, so it was not aborted
  obtain ⟨⟨r', res0⟩, hr', rfl⟩ := List.mem_map.1 hr
  unfold World.ran at hr'
  obtain ⟨t, -, hrt⟩ := List.mem_flatMap.1 hr'
  obtain ⟨x, hx, hrx⟩ := seg_tx (List.mem_map_of_mem (f := (·.1)) hrt)
  have b := d.j.books t x hx
  obtain ⟨d0, -, e1, e2, -⟩ := ran_kinds hS b hrx
  rw [tx_id hx] at e2
  have hd : x.dead = false := by
    cases e : x.dead
    · rfl
    · simp [(b.dead e).1] at hrx
  have inRan : ∀ v, (r', v) ∈ x.ran → (r', v) ∈ w.ran := fun v hv =>
    List.mem_flatMap.2 ⟨t, tx_ids hx, by simp only [seg, hx]; exact hv⟩
  have hx' : w.tx d0.tx = some x := by rw [e2]; exact hx
  refine ⟨fun res he => ?_, fun e he => ?_⟩
  · obtain ⟨x2, hx2, h2⟩ := ev.1 r' res he d0 e1
    cases hx'.symm.trans hx2
    exact inRan _ (h2 hd)
  · obtain ⟨x2, hx2, h2⟩ := ev.2.1 r' e he d0 e1
    cases hx'.symm.trans hx2
    exact inRan _ (h2 hd)

#print axioms addsUp_of

end Idb.Tx
