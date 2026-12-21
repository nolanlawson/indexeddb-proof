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

end Idb.Tx
