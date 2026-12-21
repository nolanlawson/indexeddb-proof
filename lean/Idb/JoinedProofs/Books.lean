import Idb.Proofs.Invariant
/-! # The books of one transaction

Which of its requests were performed, what an abort does to that, and which events and tasks belong to it. Like `TxOk`,
this is an invariant for one transaction, proved from `Act`. -/
namespace Idb.Tx
variable [Backend]

/-- The requests still to be performed. -/
def Tx.waiting (x : Tx) : List Nat := (x.reqs.filter (·.result.isNone)).map (·.id)

/-- The transaction can't touch the stores any more: it has finished for good, or it was aborted. (Read literally, an
aborted transaction may still come back to life; but without anything to do.) -/
def Over (x : Tx) : Prop := (x.st = .finished ∧ x.cleanup = false) ∨ x.dead = true

structure Books (p : Prog) (o : Opts) (x : Tx) (T : List Task) (L : List Ev) : Prop where
  /-- the requests waiting for their event -/
  deliver : ∀ r res, Task.deliver x.id r res ∈ T → (r, res) ∈ x.ran ∧ x.dead = false ∧ ∃ q ∈ x.reqs, q.id = r ∧ q.result = some res
  once : T.Pairwise (fun a b => ∀ r res res', a = .deliver x.id r res → b ≠ .deliver x.id r res')
  reqs : (x.reqs.map (·.id)).Sublist x.placed
  live : x.dead = false → x.placed = x.ran.map (·.1) ++ x.waiting
  dead : x.dead = true → x.ran = [] ∧ x.journal = [] ∧ x.waiting = [] ∧ x.st ≠ .active ∧ (x.st = .finished ∨ x.cleanup = false) ∧
    (o.throwTerminates = true → ((x.st = .finished ∧ x.cleanup = false) ∨ x.placed = x.reqs.map (·.id)) ∧ (x.st = .committing → x.reqs = []))
  finished : x.st = .finished → x.dead = true ∨ (Ev.complete x.id ∈ L ∧ x.cleanup = false)
  completed : Task.complete x.id ∈ T ∨ Ev.complete x.id ∈ L →
    (x.cleanup = false ∧ (x.st = .committing ∨ x.st = .finished)) ∨ (x.placed = [] ∧ x.ran = [] ∧ x.journal = [] ∧ x.reqs = [])
  deadCompleted : o.throwTerminates = true → Task.complete x.id ∈ T ∨ Ev.complete x.id ∈ L → x.dead = true → x.placed = []
  new : x.started = false → x.ran = [] ∧ x.journal = []
  kinds : ∀ r ∈ x.placed, ∃ d td, p.reqs[r]? = some d ∧ d.tx = x.id ∧ p.txs[x.id]? = some td ∧ (td.rw = true ∨ Backend.isRead d.op = true)
  journal : ∀ c ∈ x.journal, ∃ r ∈ x.placed, ∃ d td, p.reqs[r]? = some d ∧ p.txs[x.id]? = some td ∧ td.rw = true ∧ c.1 = d.store

theorem Books.new' (p o t) : Books p o { id := t } [] [] := by constructor <;> simp [Tx.waiting]

omit [Backend] in
theorem waiting_nil {α} {l : List α} {f : α → Bool} (h : l.filter f = []) : ∀ a ∈ l, f a = false := by
  simpa [List.filter_eq_nil_iff] using h

/-- Performing the first waiting request. -/
theorem waiting_step {rs : List Req} {q res} (hn : (rs.map (·.id)).Nodup) (h : rs.find? (·.result.isNone) = some q) :
    (rs.filter (·.result.isNone)).map (·.id) = q.id ::
      ((rs.map fun a => if a.id = q.id then { a with result := some res } else a).filter (·.result.isNone)).map (·.id) := by
  induction rs with
  | nil => simp at h
  | cons a rs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    cases ha : a.result with
    | none =>
      simp only [List.find?_cons, ha, Option.isNone_none] at h
      cases h
      have : (rs.map fun b => if b.id = q.id then { b with result := some res } else b) = rs := by
        refine (List.map_congr_left fun b hb => ?_).trans (List.map_id _)
        have : b.id ≠ q.id := fun e => hn.1 (e ▸ List.mem_map_of_mem hb)
        simp [this]
      simp only [List.filter_cons, ha, Option.isNone_none, if_true, List.map_cons, ite_true, Option.isNone_some]
      rw [this]; simp
    | some v =>
      simp only [List.find?_cons, ha, Option.isNone_some] at h
      have hq : q ∈ rs := List.mem_of_find?_eq_some h
      have : a.id ≠ q.id := fun e => hn.1 (e ▸ List.mem_map_of_mem hq)
      simp [ha, this, ih hn.2 h]

theorem waiting_aborted {rs : List Req} : (rs.map fun r => { r with result := some (r.result.getD (.err .abort)) }).filter
    (·.result.isNone) = [] := by
  simp [List.filter_eq_nil_iff]

omit [Backend] in
theorem nodup_unique {α} {f : α → Nat} {l : List α} (h : (l.map f).Nodup) {a b} (ha : a ∈ l) (hb : b ∈ l) (e : f a = f b) : a = b :=
  by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · rfl
      · exact absurd (e ▸ List.mem_map_of_mem (f := f) hb) h.1
    · rcases hb with rfl | hb
      · exact absurd (e.symm ▸ List.mem_map_of_mem (f := f) ha) h.1
      · exact ih h.2 ha hb

theorem pairwise_no_deliver {t : Nat} {l : List Task} (h : ∀ a ∈ l, a.notDeliver = true) :
    l.Pairwise (fun a b => ∀ r res res', a = .deliver t r res → b ≠ .deliver t r res') := by
  refine List.Pairwise.imp_of_mem (R := fun _ _ => True) (fun {a b} ha _ _ r res res' e => ?_) (List.pairwise_of_forall fun _ _ => trivial)
  have := h a ha; subst e; simp [Task.notDeliver] at this

theorem abortTasks_notDeliver {T t e} : ∀ a ∈ abortTasks T t e, a.notDeliver = true := by
  intro a ha; simp only [abortTasks, List.mem_append, List.mem_filter, List.mem_singleton] at ha
  rcases ha with ⟨_, h⟩ | rfl
  · exact h
  · rfl

theorem waiting_eq {rs : List Req} : (rs.filter (·.result.isNone)).map (·.id) = (rs.filter (·.result.isNone)).map (·.id) := rfl

/-- Removing a request that was performed leaves the waiting ones. -/
theorem waiting_filter {rs : List Req} {r q} (hn : (rs.map (·.id)).Nodup) (hq : q ∈ rs) (hr : q.id = r) (hs : q.result.isSome) :
    ((rs.filter (·.id ≠ r)).filter (·.result.isNone)).map (·.id) = (rs.filter (·.result.isNone)).map (·.id) := by
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a ha
  by_cases e : a.id = r
  · have := nodup_unique hn ha hq (e.trans hr.symm); subst this; simp_all
  · simp [e]

theorem aborted_ids {rs : List Req} : (rs.map fun r => { r with result := some (r.result.getD (.err .abort)) }).map (·.id) = rs.map (·.id) := by
  simp [Function.comp_def]

set_option maxHeartbeats 1000000 in
theorem Books.act {p o C E S S' x T L x' T' L'} (h : Books p o x T L) (k : TxOk p o x T L) (hn : x'.placed.Nodup)
    (a : Act p o C E S S' x T L x' T' L') : Books p o x' T' L' := by
  have hn0 : x.placed.Nodup := by
    cases a <;> first | exact hn | exact (List.nodup_append.1 hn).1 | (simp only [Tx.cleaned] at hn; split at hn <;> exact hn)
  have hids : (x.reqs.map (·.id)).Nodup := h.reqs.nodup hn0
  have k7 := k.completed
  have k5 := k.notStarted
  have k1 := k.newNotStarted
  have k3 := k.newReqs
  have k8 := k.doomedSt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  cases a with
  | same => exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  | place r d td a1 a2 a3 a4 a5 =>
    constructor
    · intro r' res' hd; obtain ⟨u, v, q, hq, c, e⟩ := h1 r' res' hd; exact ⟨u, v, q, List.mem_append_left _ hq, c, e⟩
    · simp only [Tx.waiting] at *; first | exact h2 | grind
    · simp only [Tx.waiting] at *; first | exact h3 | grind
    · simp only [Tx.waiting] at *; first | exact h4 | grind
    · simp only [Tx.waiting] at *; first | exact h5 | grind
    · simp only [Tx.waiting] at *; first | exact h6 | grind
    · simp only [Tx.waiting] at *; first | exact h7 | grind
    · simp only [Tx.waiting] at *; first | exact h8 | grind
    · simp only [Tx.waiting] at *; first | exact h9 | grind
    · intro r' hr'; rcases List.mem_append.1 hr' with h | h
      · exact h10 r' h
      · simp only [List.mem_singleton] at h; subst h; exact ⟨d, td, a2, a3, a4, a5⟩
    · intro c hc; obtain ⟨r', hr, rest⟩ := h11 c hc; exact ⟨r', List.mem_append_left _ hr, rest⟩
  | commit e he _ hs =>
    constructor
    · simp only [Tx.committed, Tx.waiting] at *; first | exact h1 | grind
    · simp only [Tx.committed, Tx.waiting] at *; first | exact h2 | grind
    · simp only [Tx.committed, Tx.waiting] at *; first | exact h3 | grind
    · simp only [Tx.committed, Tx.waiting] at *; first | exact h4 | grind
    · simp only [Tx.committed, Tx.waiting] at *; first | exact h5 | grind
    · simp only [Tx.committed, Tx.waiting] at *; first | exact h6 | grind
    · simp only [Tx.committed, Tx.waiting] at *; first | exact h7 | grind
    · simp only [Tx.committed, Tx.waiting] at *; first | exact h8 | grind
    · simp only [Tx.committed, Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.committed, Tx.waiting] at *; first | exact h10 | grind
    · simp only [Tx.committed, Tx.waiting] at *; first | exact h11 | grind
  | deactivate a1 a2 _ =>
    constructor
    · simp only [Tx.waiting] at *; first | exact h1 | grind
    · simp only [Tx.waiting] at *; first | exact h2 | grind
    · simp only [Tx.waiting] at *; first | exact h3 | grind
    · simp only [Tx.waiting] at *; first | exact h4 | grind
    · simp only [Tx.waiting] at *; first | exact h5 | grind
    · simp only [Tx.waiting] at *; first | exact h6 | grind
    · simp only [Tx.waiting] at *; first | exact h7 | grind
    · simp only [Tx.waiting] at *; first | exact h8 | grind
    · simp only [Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.waiting] at *; first | exact h10 | grind
    · simp only [Tx.waiting] at *; first | exact h11 | grind
  | settle d hp hd _ =>
    constructor
    · simp only [Tx.waiting] at *; first | exact h1 | grind
    · simp only [Tx.waiting] at *; first | exact h2 | grind
    · simp only [Tx.waiting] at *; first | exact h3 | grind
    · simp only [Tx.waiting] at *; first | exact h4 | grind
    · simp only [Tx.waiting] at *; first | exact h5 | grind
    · simp only [Tx.waiting] at *; first | exact h6 | grind
    · simp only [Tx.waiting] at *; first | exact h7 | grind
    · simp only [Tx.waiting] at *; first | exact h8 | grind
    · simp only [Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.waiting] at *; first | exact h10 | grind
    · simp only [Tx.waiting] at *; first | exact h11 | grind
  | cleanup =>
    unfold Tx.cleaned
    split
    · rename_i hc
      refine ⟨h1, h2, h3, h4, fun hd => ?_, fun hf => ?_, fun hc' => ?_, h8, h9, h10, h11⟩
      · obtain ⟨a1, a2, a3, a4, -, a6⟩ := h5 hd
        refine ⟨a1, a2, a3, by split <;> simp_all, .inr rfl, fun ht => ?_⟩
        have := a6 ht
        refine ⟨.inr (by simp_all), fun hcm => ?_⟩
        split at hcm <;> simp_all
      · split at hf
        · rcases h6 (by simp_all) with h | h
          · exact .inl h
          · simp_all
        · simp at hf
      · rcases h7 hc' with h | h
        · simp_all
        · exact .inr h
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  | abort e hs hS =>
    have nf : x.st ≠ .finished := by rcases hs with h | h | h <;> simp [h]
    constructor
    · intro r' res' hd; exact absurd hd deliver_abortTasks
    · exact pairwise_no_deliver abortTasks_notDeliver
    · simpa [Tx.aborted, List.map_map, Function.comp_def] using h3
    · simp only [Tx.aborted, Tx.waiting] at *; first | exact h4 | grind
    · intro _
      refine ⟨rfl, rfl, by simp [Tx.aborted, Tx.waiting, waiting_aborted], by simp [Tx.aborted], by simp [Tx.aborted], fun ht => ?_⟩
      refine ⟨?_, by simp [Tx.aborted]⟩
      simp only [Tx.aborted]
      by_cases hc : x.cleanup = false
      · simp [hc]
      · simp only [Bool.not_eq_false] at hc
        refine .inr ?_
        simp only [List.map_map, Function.comp_def]
        cases hd : x.dead
        · have := h4 hd; rw [this, (h9 (k1 hc)).1, List.map_nil, List.nil_append]
          simp only [Tx.waiting]; congr 1; exact List.filter_eq_self.2 fun q hq => by simp [k3 hc nf q hq]
        · rcases (h5 hd).2.2.2.2.2 ht |>.1 with h | h
          · simp_all
          · exact h
    · simp only [Tx.aborted, Tx.waiting] at *; first | exact h6 | grind
    · intro hc
      have hc' : Task.complete x.id ∈ T ∨ Ev.complete x.id ∈ L := by simpa [Tx.aborted, complete_abortTasks] using hc
      rcases h7 hc' with h | h
      · exact .inl ⟨by simp [Tx.aborted, h.1], by simp [Tx.aborted]⟩
      · exact .inr ⟨by simp [Tx.aborted, h.1], by simp [Tx.aborted], by simp [Tx.aborted], by simp [Tx.aborted, h.2.2.2]⟩
    · intro ht hc _
      have hc' : Task.complete x.id ∈ T ∨ Ev.complete x.id ∈ L := by simpa [Tx.aborted, complete_abortTasks] using hc
      simp only [Tx.aborted]
      rcases h7 hc' with h | h
      · obtain ⟨-, hp, -⟩ := k7 hc'
        rcases hs with h' | h' | ⟨h', -, q, hq, hr⟩
        · simp_all
        · simp_all
        · have := hp q hq; simp_all
      · exact h.1
    · simp only [Tx.aborted, Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.aborted, Tx.waiting] at *; first | exact h10 | grind
    · simp only [Tx.aborted, Tx.waiting] at *; first | exact h11 | grind
  | landAbort e hc hd hs hS =>
    have nf : x.st ≠ .finished := hs
    constructor
    · intro r' res' hd; exact absurd hd deliver_abortTasks
    · exact pairwise_no_deliver abortTasks_notDeliver
    · simpa [Tx.aborted, List.map_map, Function.comp_def] using h3
    · simp only [Tx.aborted, Tx.waiting] at *; first | exact h4 | grind
    · intro _
      refine ⟨rfl, rfl, by simp [Tx.aborted, Tx.waiting, waiting_aborted], by simp [Tx.aborted], by simp [Tx.aborted], fun ht => ?_⟩
      refine ⟨?_, by simp [Tx.aborted]⟩
      simp only [Tx.aborted]
      by_cases hc : x.cleanup = false
      · simp [hc]
      · exact absurd (k8 hd).1 hc
    · simp only [Tx.aborted, Tx.waiting] at *; first | exact h6 | grind
    · intro hc
      have hc' : Task.complete x.id ∈ T ∨ Ev.complete x.id ∈ L := by simpa [Tx.aborted, complete_abortTasks] using hc
      rcases h7 hc' with h | h
      · exact .inl ⟨by simp [Tx.aborted, h.1], by simp [Tx.aborted]⟩
      · exact .inr ⟨by simp [Tx.aborted, h.1], by simp [Tx.aborted], by simp [Tx.aborted], by simp [Tx.aborted, h.2.2.2]⟩
    · intro ht hc _
      have hc' : Task.complete x.id ∈ T ∨ Ev.complete x.id ∈ L := by simpa [Tx.aborted, complete_abortTasks] using hc
      simp only [Tx.aborted]
      rcases h7 hc' with h | h
      · obtain ⟨-, hp, -⟩ := k7 hc'
        have := (k7 hc').1; simp_all
      · exact h.1
    · simp only [Tx.aborted, Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.aborted, Tx.waiting] at *; first | exact h10 | grind
    · simp only [Tx.aborted, Tx.waiting] at *; first | exact h11 | grind
  | abortCommit e a1 a2 a3 a4 _ a5 =>
    constructor
    · intro r' res' hd; exact absurd hd deliver_abortTasks
    · exact pairwise_no_deliver abortTasks_notDeliver
    · simpa [Tx.aborted, Tx.committed, List.map_map, Function.comp_def] using h3
    · simp only [Tx.aborted, Tx.committed, Tx.waiting] at *; first | exact h4 | grind
    · intro _
      refine ⟨rfl, rfl, by simp [Tx.aborted, Tx.committed, Tx.waiting, waiting_aborted], by simp [Tx.aborted, Tx.committed],
        by simp [Tx.aborted, Tx.committed, a2], by simp [a4]⟩
    · simp only [Tx.aborted, Tx.committed, Tx.waiting] at *; first | exact h6 | grind
    · simp only [Tx.aborted, Tx.committed, Tx.waiting] at *; first | exact h7 | grind
    · simp only [Tx.aborted, Tx.committed, Tx.waiting] at *; first | exact h8 | grind
    · simp only [Tx.aborted, Tx.committed, Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.aborted, Tx.committed, Tx.waiting] at *; first | exact h10 | grind
    · simp only [Tx.aborted, Tx.committed, Tx.waiting] at *; first | exact h11 | grind
  | queueStart a1 a2 a3 =>
    constructor
    · simp only [Tx.waiting] at *; first | exact h1 | grind
    · simp only [Tx.waiting] at *; first | exact h2 | grind
    · simp only [Tx.waiting] at *; first | exact h3 | grind
    · simp only [Tx.waiting] at *; first | exact h4 | grind
    · simp only [Tx.waiting] at *; first | exact h5 | grind
    · simp only [Tx.waiting] at *; first | exact h6 | grind
    · simp only [Tx.waiting] at *; first | exact h7 | grind
    · simp only [Tx.waiting] at *; first | exact h8 | grind
    · simp only [Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.waiting] at *; first | exact h10 | grind
    · simp only [Tx.waiting] at *; first | exact h11 | grind
  | start b a1 a2 a3 a4 =>
    constructor
    · simp only [Tx.waiting] at *; first | exact h1 | grind
    · simp only [Tx.waiting] at *; first | exact h2 | grind
    · simp only [Tx.waiting] at *; first | exact h3 | grind
    · simp only [Tx.waiting] at *; first | exact h4 | grind
    · simp only [Tx.waiting] at *; first | exact h5 | grind
    · simp only [Tx.waiting] at *; first | exact h6 | grind
    · simp only [Tx.waiting] at *; first | exact h7 | grind
    · simp only [Tx.waiting] at *; first | exact h8 | grind
    · simp only [Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.waiting] at *; first | exact h10 | grind
    · simp only [Tx.waiting] at *; first | exact h11 | grind
  | deliver r res a1 =>
    have hd := h1 r res (.head _)
    obtain ⟨q, hq, hqr, hqs⟩ := hd.2.2
    have hw := waiting_filter hids hq hqr (by simp [hqs])
    constructor
    · intro r' res' hd'
      obtain ⟨u, v, q', hq', c, e⟩ := h1 r' res' (.tail _ hd')
      refine ⟨u, v, q', List.mem_filter.2 ⟨hq', ?_⟩, c, e⟩
      have := List.pairwise_cons.1 h2 |>.1 _ hd' r res res' rfl
      simp only [decide_eq_true_eq]; rintro rfl; rw [c] at this; exact this rfl
    · exact (List.pairwise_cons.1 h2).2
    · exact (List.filter_sublist.map _).trans h3
    · intro hd'; simp only [Tx.delivered, Tx.waiting] at hd' ⊢; rw [hw]; exact h4 hd'
    · simp only [Tx.delivered, Tx.waiting] at *; first | exact h5 | grind
    · simp only [Tx.delivered, Tx.waiting] at *; first | exact h6 | grind
    · simp only [Tx.delivered, Tx.waiting] at *; first | exact h7 | grind
    · simp only [Tx.delivered, Tx.waiting] at *; first | exact h8 | grind
    · simp only [Tx.delivered, Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.delivered, Tx.waiting] at *; first | exact h10 | grind
    · simp only [Tx.delivered, Tx.waiting] at *; first | exact h11 | grind
  | complete a1 =>
    constructor
    · simp only [Tx.waiting] at *; first | exact h1 | grind
    · simp only [Tx.waiting] at *; first | exact h2 | grind
    · simp only [Tx.waiting] at *; first | exact h3 | grind
    · simp only [Tx.waiting] at *; first | exact h4 | grind
    · simp only [Tx.waiting] at *; first | exact h5 | grind
    · simp only [Tx.waiting] at *; first | exact h6 | grind
    · simp only [Tx.waiting] at *; first | exact h7 | grind
    · simp only [Tx.waiting] at *; first | exact h8 | grind
    · simp only [Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.waiting] at *; first | exact h10 | grind
    · simp only [Tx.waiting] at *; first | exact h11 | grind
  | abortEvent e a1 =>
    constructor
    · simp only [Tx.waiting] at *; first | exact h1 | grind
    · simp only [Tx.waiting] at *; first | exact h2 | grind
    · simp only [Tx.waiting] at *; first | exact h3 | grind
    · simp only [Tx.waiting] at *; first | exact h4 | grind
    · simp only [Tx.waiting] at *; first | exact h5 | grind
    · simp only [Tx.waiting] at *; first | exact h6 | grind
    · simp only [Tx.waiting] at *; first | exact h7 | grind
    · simp only [Tx.waiting] at *; first | exact h8 | grind
    · simp only [Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.waiting] at *; first | exact h10 | grind
    · simp only [Tx.waiting] at *; first | exact h11 | grind
  | execute r res j a1 a2 a3 a4 =>
    obtain ⟨q, hq, hqr, hqn, hf⟩ := a3
    subst hqr
    have notDead : x.dead = false := by
      cases hd : x.dead
      · rfl
      · have := (h5 hd).2.2.1
        have : q.id ∈ x.waiting := by simp only [Tx.waiting, List.mem_map, List.mem_filter]; exact ⟨q, ⟨hq, by simp [hqn]⟩, rfl⟩
        simp_all
    have noDeliver : ∀ res', Task.deliver x.id q.id res' ∉ T := fun res' hd => by
      obtain ⟨-, -, q', hq', c, e⟩ := h1 _ res' hd
      have := nodup_unique hids hq' hq c; subst this; simp_all
    have hw := waiting_step (res := res) hids hf
    constructor
    · intro r' res' hd'
      simp only [List.mem_append, List.mem_singleton] at hd'
      rcases hd' with hd' | hd'
      · obtain ⟨u, v, q', hq', c, e⟩ := h1 r' res' hd'
        have ne : q'.id ≠ q.id := fun e' => by rw [e'] at c; subst c; exact noDeliver _ hd'
        refine ⟨List.mem_append_left _ u, v, q', List.mem_map.2 ⟨q', hq', by simp [ne]⟩, c, e⟩
      · cases hd'
        exact ⟨by simp [Tx.executed], notDead, { q with result := some res }, List.mem_map.2 ⟨q, hq, by simp⟩, rfl, rfl⟩
    · rw [List.pairwise_append]
      refine ⟨h2, by simp, ?_⟩
      intro a ha b hb r' res₁ res₂ e e'
      simp only [List.mem_singleton] at hb; subst hb e
      cases e'; exact noDeliver _ ha
    · simpa [Tx.executed, Function.comp_def, apply_ite (f := Req.id)] using h3
    · intro _
      simp only [Tx.executed]
      rw [h4 notDead]; simp only [Tx.waiting] at hw ⊢; rw [hw]; simp
    · intro hd; simp [Tx.executed, notDead] at hd
    · simp only [Tx.executed, Tx.waiting] at *; first | exact h6 | grind
    · intro hc
      have := (k7 (by simpa [Tx.executed] using hc)).2.1 q hq; simp_all
    · simp only [Tx.executed, Tx.waiting] at *; first | exact h8 | grind
    · simp only [Tx.executed, Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.executed, Tx.waiting] at *; first | exact h10 | grind
    · intro c hc
      simp only [Tx.executed, List.mem_append] at hc
      rcases hc with hc | hc
      · obtain ⟨d, hd, hr, hj⟩ := a4
        have hp : q.id ∈ x.placed := h3.subset (List.mem_map_of_mem hq)
        obtain ⟨d', td, hd', -, htd, hk⟩ := h10 _ hp
        cases hd.symm.trans hd'
        refine ⟨q.id, hp, d, td, hd, htd, ?_, hj c hc⟩
        rcases hk with hk | hk
        · exact hk
        · simp [hr hk] at hc
      · exact h11 c hc
  | landComplete a1 a2 a3 a4 a5 =>
    constructor
    · simp only [Tx.waiting] at *; first | exact h1 | grind
    · simp only [Tx.waiting] at *; first | exact h2 | grind
    · simp only [Tx.waiting] at *; first | exact h3 | grind
    · simp only [Tx.waiting] at *; first | exact h4 | grind
    · simp only [Tx.waiting] at *; first | exact h5 | grind
    · simp only [Tx.waiting] at *; first | exact h6 | grind
    · intro hc
      by_cases hcl : x.cleanup = false
      · exact .inl ⟨hcl, .inl a3⟩
      · simp only [Bool.not_eq_false] at hcl
        have hs := k1 hcl
        have nr : x.reqs = [] := List.eq_nil_iff_forall_not_mem.2 fun q hq => by
          have := k3 hcl (by simp [a3]) q hq; have := a5 q hq; simp_all
        have nd : x.dead = false := by
          cases hd : x.dead
          · rfl
          · have := (h5 hd).2.2.2.2.1; simp_all
        refine .inr ⟨?_, (h9 hs).1, rfl, nr⟩
        rw [h4 nd, (h9 hs).1]; simp [Tx.waiting, nr]
    · simp only [Tx.waiting] at *; first | exact h8 | grind
    · simp only [Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.waiting] at *; first | exact h10 | grind
    · simp only [Tx.waiting] at *; first | exact h11 | grind
  | landNothing a1 a2 =>
    constructor
    · simp only [Tx.waiting] at *; first | exact h1 | grind
    · simp only [Tx.waiting] at *; first | exact h2 | grind
    · simp only [Tx.waiting] at *; first | exact h3 | grind
    · simp only [Tx.waiting] at *; first | exact h4 | grind
    · simp only [Tx.waiting] at *; first | exact h5 | grind
    · simp only [Tx.waiting] at *; first | exact h6 | grind
    · simp only [Tx.waiting] at *; first | exact h7 | grind
    · simp only [Tx.waiting] at *; first | exact h8 | grind
    · simp only [Tx.waiting] at *; first | exact h9 | grind
    · simp only [Tx.waiting] at *; first | exact h10 | grind
    · simp only [Tx.waiting] at *; first | exact h11 | grind

end Idb.Tx
