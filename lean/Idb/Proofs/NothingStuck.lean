import Idb.Proofs.CommitIsFinal
/-! # When nothing more can happen, every transaction has finished

Needs `prose` and `cleanupOnlyActive`. This does not say that a program ever gets that far. -/
namespace Idb.Tx
variable [Backend]

/-- A started, unfinished transaction always has something to do or to wait for. -/
theorem started_progress {p o w x} (h1 : o.cleanupOnlyActive = true) (h2 : o.prose = true) (hi : Inv p o w)
    (hx : x ∈ w.txs) (hs : x.started = true) (hf : x.st ≠ .finished) : next p o w ≠ [] := by
  intro hn
  have no : ∀ w', w' ∉ next p o w := by simp [hn]
  have ht := mem_tx hi.nodup hx
  have hk := hi.tx _ x ht
  have hmain : w.main = [] := by
    cases hm : w.main with
    | nil => rfl
    | cons s main => exact absurd (next_cases.2 (.inl ⟨s, main, hm, rfl⟩)) (no _)
  have htasks : w.tasksOf x.id = [] := by
    cases hm : w.tasks with
    | nil => simp [World.tasksOf, hm]
    | cons a tasks => exact absurd (next_cases.2 (.inr (.inl ⟨hmain, a, tasks, hm, rfl⟩))) (no _)
  -- every request was processed and had its event
  have hreqs : x.reqs = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro q hq
    cases hr : q.result with
    | some r => obtain ⟨_, h⟩ := hk.delivered h1 hf q hq (by simp [hr]); simp [htasks] at h
    | none =>
      have := execute_enabled (p := p) (o := o) (w := w) hs hf hq hr (fun q hq => let ⟨d, _, h, _⟩ := hk.known q hq; ⟨d, h⟩)
      obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 this
      exact no _ (next_cases.2 (.inr (.inr ⟨x, hx, .execute hw'⟩)))
  cases hst : x.st with
  | finished => exact hf hst
  | active =>
    have := (hi.main _ x ht).active hst
    have := (hi.main _ x ht).new
    simp_all
  | inactive => exact no _ (next_cases.2 (.inr (.inr ⟨x, hx, .prose h2 hs hst hreqs hmain⟩)))
  | committing =>
    have hpend : x.pending = none := by
      have := (hi.main _ x ht).pending; cases h : x.pending <;> simp_all
    have hc : 0 < x.commits := by simpa [htasks] using hk.committing hst
    have : (land o w x).isSome := by
      have hg : (guard (x.commits > 0 && x.pending.isNone && x.reqs.all (·.result.isSome) &&
          (x.doomed.isNone || (x.reqs.isEmpty && w.main.isEmpty))) : Option Unit) = some () :=
        guard_some.2 (by simp [hc, hreqs, hmain, hpend])
      simp only [land, hg, bind, Option.bind]
      split <;> rfl
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 this
    exact no _ (next_cases.2 (.inr (.inr ⟨x, hx, .land hw'⟩)))

theorem nothingStuck {o : Opts} (h1 : o.cleanupOnlyActive = true) (h2 : o.prose = true) : NothingStuck o := by
  intro p stores w x hr hn hx
  have hi := hr.inv
  -- It is enough to look at the first unfinished transaction: nothing can hold it back.
  suffices ∀ x ∈ w.txs, x.st = .finished from this x hx
  apply Classical.byContradiction; intro hne
  obtain ⟨y, before, after, hl, hy, hb⟩ : ∃ y before after, w.txs = before ++ y :: after ∧ y.st ≠ .finished ∧
      ∀ z ∈ before, z.st = .finished := by
    have : ∃ y, w.txs.find? (·.st ≠ .finished) = some y := by
      cases h : w.txs.find? (·.st ≠ .finished) with
      | some y => exact ⟨y, rfl⟩
      | none => exact absurd (fun x hx => by simpa using List.find?_eq_none.1 h x hx) hne
    obtain ⟨y, h⟩ := this
    obtain ⟨h1, as, bs, h2, h3⟩ := List.find?_eq_some_iff_append.1 h
    exact ⟨y, as, bs, h2, by simpa using h1, by simpa using h3⟩
  have hy' : y ∈ w.txs := by simp [hl]
  have hk := hi.tx _ y (mem_tx hi.nodup hy')
  by_cases hs : y.started = true
  · exact started_progress h1 h2 hi hy' hs hy hn
  have no : ∀ w', w' ∉ next p o w := by simp [hn]
  cases hq : y.startQueued with
  | false =>
    refine no _ (next_cases.2 (.inr (.inr ⟨y, hy', .queueStart hq hy ?_⟩)))
    simp only [canStart, List.all_eq_true]
    intro z hz
    have : z ∈ before := by
      rw [hl, List.takeWhile_append] at hz
      split at hz
      · simpa using hz
      · exact List.takeWhile_subset _ hz
    simp [hb z this]
  | true =>
    -- its start task is queued, so there is a task to run
    have h := hk.starts
    have hmem : Task.start y.id ∈ w.tasksOf y.id := List.count_pos_iff.1 (by simp_all)
    have hmem := (List.mem_filter.1 hmem).1
    cases hm : w.main with
    | cons s main => exact no _ (next_cases.2 (.inl ⟨s, main, hm, rfl⟩))
    | nil =>
      cases ht : w.tasks with
      | nil => simp [ht] at hmem
      | cons a tasks => exact no _ (next_cases.2 (.inr (.inl ⟨hm, a, tasks, ht, rfl⟩)))

theorem amended_nothingStuck : NothingStuck amended := nothingStuck rfl rfl

#print axioms amended_nothingStuck
end Idb.Tx
