import Idb.JoinedProofs.Steps
/-! # Part 3: an error that nobody handled aborts the transaction

From the moment an error event is dispatched to a transaction until the end of the dispatch (`Disp`), the transaction
is active, or it has no way to complete any more (`Gone`), or it called `commit()` during the dispatch, which is
remembered in `pending`. At the end of the dispatch, if nobody called `preventDefault()`, it is `Gone`, and it stays so. -/
namespace Idb.Tx
variable [Backend]

/-- Its delivery tasks are queued before its complete task, and all of them have run once that has. -/
def Ord (x : Tx) (T : List Task) (L : List Ev) : Prop :=
  T.Pairwise (fun a b => a = .complete x.id → ∀ r res, b ≠ .deliver x.id r res) ∧
  (Ev.complete x.id ∈ L → ∀ r res, Task.deliver x.id r res ∉ T)

/-- It will never complete. -/
def Gone (x : Tx) (T : List Task) (L : List Ev) : Prop :=
  x.cleanup = false ∧ Task.complete x.id ∉ T ∧ Ev.complete x.id ∉ L ∧
  (x.st = .finished ∨ (x.st = .committing ∧ x.doomed.isSome))

/-- During the dispatch of an error event. -/
def Disp (x : Tx) (T : List Task) (L : List Ev) : Prop :=
  x.cleanup = false ∧ x.started = true ∧ Task.complete x.id ∉ T ∧ Ev.complete x.id ∉ L ∧
  (x.st = .active ∨ x.st = .finished ∨ (x.st = .committing ∧ (x.doomed.isSome ∨ x.pending.isSome)))

omit [Backend] in
theorem pairwise_append_one {α} {R : α → α → Prop} {l : List α} {a : α} (h : l.Pairwise R) (h' : ∀ b ∈ l, R b a) :
    (l ++ [a]).Pairwise R := List.pairwise_append.2 ⟨h, by simp, fun b hb c hc => by simp at hc; subst hc; exact h' b hb⟩

theorem Act.id_eq {p o C E S S' x T L x' T' L'} (a : Act p o C E S S' x T L x' T' L') : x'.id = x.id := by
  cases a <;> first | rfl | (simp only [Tx.cleaned]; split <;> rfl)

theorem Ord.act {p o C E S S' x T L x' T' L'} (h : Ord x T L) (k : TxOk p o x T L) (a : Act p o C E S S' x T L x' T' L') :
    Ord x' T' L' := by
  unfold Ord; rw [a.id_eq]
  obtain ⟨h1, h2⟩ := h
  cases a with
  | same => exact ⟨h1, h2⟩
  | abort e _ _ | landAbort e _ _ _ _ | abortCommit e _ _ _ _ _ _ =>
    refine ⟨?_, fun _ r res => deliver_abortTasks⟩
    simp only [abortTasks]
    refine pairwise_append_one (h1.filter _) fun b hb => ?_
    intro _ r res; simp
  | queueStart _ _ _ => exact ⟨pairwise_append_one h1 (by simp), fun hc r res hd => h2 hc r res (by simpa using hd)⟩
  | start => exact ⟨(List.pairwise_cons.1 h1).2, fun hc r res hd => h2 hc r res (.tail _ hd)⟩
  | deliver => exact ⟨(List.pairwise_cons.1 h1).2, fun hc r res hd => h2 hc r res (.tail _ hd)⟩
  | abortEvent => exact ⟨(List.pairwise_cons.1 h1).2, fun hc r res hd => h2 (by simpa using hc) r res (.tail _ hd)⟩
  | complete =>
    refine ⟨(List.pairwise_cons.1 h1).2, fun hc r res hd => ?_⟩
    simp only [List.mem_cons] at hc
    rcases hc with hc | hc
    · exact (List.pairwise_cons.1 h1).1 _ hd rfl r res rfl
    · exact h2 hc r res (.tail _ hd)
  | execute r res j _ hs hq =>
    obtain ⟨q, hq, -, hn, -⟩ := hq
    have hc : ¬ (Task.complete x.id ∈ T ∨ Ev.complete x.id ∈ L) := fun hc => by
      have := (k.completed hc).2.1 q hq; simp_all
    refine ⟨pairwise_append_one h1 fun b hb hb' => ?_, fun hc' => ?_⟩
    · subst hb'; exact absurd (.inl hb) hc
    · exact absurd (.inr hc') hc
  | landComplete =>
    exact ⟨pairwise_append_one h1 (fun b _ _ r res e => by cases e), fun hc r res hd => h2 hc r res (by simpa using hd)⟩
  | _ => exact ⟨h1, h2⟩

theorem Gone.act {p o C E S S' x T L x' T' L'} (h : Gone x T L) (a : Act p o C E S S' x T L x' T' L') : Gone x' T' L' := by
  unfold Gone; rw [a.id_eq]
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases a with
  | same => exact ⟨h1, h2, h3, h4⟩
  | abort | landAbort =>
    exact ⟨h1, by simpa [complete_abortTasks] using h2, h3, .inl rfl⟩
  | cleanup => simp only [Tx.cleaned, h1]; exact ⟨h1, h2, h3, h4⟩
  | queueStart => exact ⟨h1, by simpa using h2, h3, h4⟩
  | start | deliver | abortEvent =>
    refine ⟨h1, fun hc => h2 (.tail _ hc), ?_, ?_⟩
    all_goals first | (simp only [List.mem_cons, not_or] at h3 ⊢; simp [h3]) | (simp only [Tx.delivered]; grind) | exact h4 | exact h3
  | complete => exact absurd (.head _) h2
  | execute => exact ⟨h1, by simpa using h2, h3, by simp only [Tx.executed]; cases hd : x.doomed <;> simp_all⟩
  | settle d _ hd => exact ⟨h1, h2, h3, by grind⟩
  | landComplete => grind
  | landNothing => exact ⟨h1, h2, h3, h4⟩
  | place | commit | deactivate | abortCommit => grind

theorem Disp.act {p o C S S' x T L x' T' L' e} (ho : o.eventDooms = true) (h : Disp x T L) (a : Act p o C (some e) S S' x T L x' T' L') :
    Disp x' T' L' ∨ Gone x' T' L' := by
  unfold Disp Gone; rw [a.id_eq]
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases a with
  | same => exact .inl ⟨h1, h2, h3, h4, h5⟩
  | abort | landAbort =>
    exact .inr ⟨h1, by simpa [complete_abortTasks] using h3, h4, .inl rfl⟩
  | cleanup => simp only [Tx.cleaned, h1]; exact .inl ⟨h1, h2, h3, h4, h5⟩
  | queueStart => exact .inl ⟨h1, h2, by simpa using h3, h4, h5⟩
  | start | deliver | abortEvent =>
    left
    refine ⟨h1, ?_, fun hc => h3 (.tail _ hc), ?_, ?_⟩
    all_goals first | rfl | exact h2 | (simp only [List.mem_cons, not_or] at h4 ⊢; simp [h4]) | exact h4 | exact h5 | (simp only [Tx.delivered]; grind)
  | complete => exact absurd (.head _) h3
  | execute =>
    refine .inl ⟨h1, h2, by simpa using h3, h4, ?_⟩
    simp only [Tx.executed]; cases hd : x.doomed <;> simp only [hd] at h5 <;> grind
  | place => exact .inl ⟨h1, h2, h3, h4, .inl ‹_›⟩
  | commit e' _ he hs =>
    exact .inl ⟨h1, h2, h3, h4, .inr (.inr ⟨rfl, .inr (by simp [Tx.committed, he, ho, h2])⟩)⟩
  | landComplete => grind
  | landNothing => exact .inl ⟨h1, h2, h3, h4, h5⟩
  | settle | deactivate | abortCommit => simp_all

end Idb.Tx
