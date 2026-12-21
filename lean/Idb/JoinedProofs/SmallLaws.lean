import Idb.JoinedProofs.Part2End
import Idb.JoinedProofs.Counterexamples
/-! # The small stores obey the laws, for stores sorted by key; so part 2 holds for them

`Laws.undo` (undoing a recorded change gives the old store back) holds only for stores without repeated keys, kept in
order: `revert` re-inserts in order, so an unsorted store comes back sorted, which is a different list. -/
namespace Idb.Tx.Small

def Sorted (s : Store) : Prop := s.Pairwise fun a b => a.1 < b.1

theorem lookup_none {j : Nat} : ∀ {s : Store}, (∀ p ∈ s, p.1 ≠ j) → Store.lookup j s = none
  | [], _ => rfl
  | (k, v) :: s, h => by
    have : j ≠ k := fun e => h (k, v) (.head _) e.symm
    simp only [Store.lookup, this, ite_false]
    exact lookup_none fun p hp => h p (.tail _ hp)

theorem lookup_insert {j k v : Nat} : ∀ {s : Store},
    Store.lookup j (Store.insert k v s) = if j = k then some v else Store.lookup j s
  | [] => by simp [Store.insert, Store.lookup]
  | (k', v') :: s => by
    simp only [Store.insert]
    split
    · simp only [Store.lookup]
    · split
      · rename_i e; subst e
        simp only [Store.lookup]
        by_cases h : j = k <;> simp [h]
      · simp only [Store.lookup]
        rw [lookup_insert]
        by_cases h : j = k
        · subst h; simp [*]
        · simp [h]

theorem lookup_erase {j k : Nat} : ∀ {s : Store}, Store.lookup j (Store.erase k s) = if j = k then none else Store.lookup j s
  | [] => by simp [Store.erase, Store.lookup]
  | (k', v') :: s => by
    have ih := @lookup_erase j k s
    simp only [Store.erase] at ih ⊢
    rw [List.filter_cons]
    by_cases e : k' = k
    · subst e
      simp only [ne_eq, not_true, decide_false, Bool.false_eq_true, ite_false, ih, Store.lookup]
      by_cases h : j = k' <;> simp [h]
    · simp only [ne_eq, e, not_false_eq_true, decide_true, ite_true, Store.lookup, ih]
      by_cases h : j = k <;> by_cases h' : j = k' <;> simp_all

theorem mem_insert {k v : Nat} : ∀ {s : Store} {p}, p ∈ Store.insert k v s → p.1 = k ∨ p ∈ s
  | [], p, h => by simp [Store.insert] at h; simp [h]
  | (k', v') :: s, p, h => by
    simp only [Store.insert] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · exact .inr h
    · split at h
      · rcases List.mem_cons.1 h with rfl | h
        · simp
        · exact .inr (.tail _ h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (.head _)
        · rcases mem_insert h with h | h
          · exact .inl h
          · exact .inr (.tail _ h)

theorem insert_sorted {k v : Nat} : ∀ {s : Store}, Sorted s → Sorted (Store.insert k v s)
  | [], _ => by simp [Store.insert, Sorted]
  | (k', v') :: s, h => by
    unfold Sorted at h ⊢
    rw [List.pairwise_cons] at h
    simp only [Store.insert]
    split
    · rename_i hl
      refine List.Pairwise.cons (fun p hp => ?_) (List.Pairwise.cons h.1 h.2)
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hl
      · exact Nat.lt_trans hl (h.1 p hp)
    · split
      · rename_i e; subst e
        exact List.Pairwise.cons h.1 h.2
      · rename_i hl e
        refine List.Pairwise.cons (fun p hp => ?_) (insert_sorted h.2)
        rcases mem_insert hp with hp | hp
        · rw [hp]; omega
        · exact h.1 p hp

theorem erase_sorted {k : Nat} {s : Store} (h : Sorted s) : Sorted (Store.erase k s) :=
  List.Pairwise.sublist List.filter_sublist h

theorem ext : ∀ {s t : Store}, Sorted s → Sorted t → (∀ j, Store.lookup j s = Store.lookup j t) → s = t
  | [], [], _, _, _ => rfl
  | [], (c, d) :: t, _, _, h => by have := h c; simp [Store.lookup] at this
  | (a, b) :: s, [], _, _, h => by have := h a; simp [Store.lookup] at this
  | (a, b) :: s, (c, d) :: t, hs, ht, h => by
    unfold Sorted at hs ht
    rw [List.pairwise_cons] at hs ht
    have tailS : ∀ {j}, j ≤ a → ∀ p ∈ s, p.1 ≠ j := fun hj p hp e => by have := hs.1 p hp; omega
    have tailT : ∀ {j}, j ≤ c → ∀ p ∈ t, p.1 ≠ j := fun hj p hp e => by have := ht.1 p hp; omega
    have hac : a = c := by
      rcases Nat.lt_trichotomy a c with l | e | l
      · have := h a
        simp only [Store.lookup, ite_true, Nat.ne_of_lt l, ite_false] at this
        rw [lookup_none (tailT (Nat.le_of_lt l))] at this; cases this
      · exact e
      · have := h c
        simp only [Store.lookup, ite_true, Nat.ne_of_lt l, ite_false] at this
        rw [lookup_none (tailS (Nat.le_of_lt l))] at this; cases this
    subst hac
    have hbd : b = d := by have := h a; simpa [Store.lookup] using this
    subst hbd
    congr 1
    refine ext hs.2 ht.2 fun j => ?_
    by_cases e : j = a
    · subst e; rw [lookup_none (tailS (Nat.le_refl _)), lookup_none (tailT (Nat.le_refl _))]
    · have := h j; simpa [Store.lookup, e] using this

theorem revert_lookup {old : Store} : ∀ (c : List (Nat × Option Nat)) (s : Store),
    (∀ q ∈ c, q.2 = Store.lookup q.1 old) → (∀ j, (∀ q ∈ c, q.1 ≠ j) → Store.lookup j s = Store.lookup j old) →
    ∀ j, Store.lookup j (revert c s) = Store.lookup j old
  | [], s, _, h2, j => h2 j (by simp)
  | (k, v) :: c, s, h1, h2, j => by
    simp only [revert, List.foldl_cons]
    refine revert_lookup c _ (fun q hq => h1 q (.tail _ hq)) (fun j' hj' => ?_) j
    have hv : v = Store.lookup k old := h1 (k, v) (.head _)
    cases v with
    | some v =>
      simp only; rw [lookup_insert]; split
      · rename_i e; subst e; exact hv
      · rename_i e; exact h2 j' fun q hq => by
          rcases List.mem_cons.1 hq with rfl | hq
          · exact Ne.symm e
          · exact hj' q hq
    | none =>
      simp only; rw [lookup_erase]; split
      · rename_i e; subst e; exact hv
      · rename_i e; exact h2 j' fun q hq => by
          rcases List.mem_cons.1 hq with rfl | hq
          · exact Ne.symm e
          · exact hj' q hq

theorem revert_sorted : ∀ (c : List (Nat × Option Nat)) {s : Store}, Sorted s → Sorted (revert c s)
  | [], _, h => h
  | (k, v) :: c, s, h => by
    simp only [revert, List.foldl_cons]
    refine revert_sorted c ?_
    cases v with
    | some v => exact insert_sorted h
    | none => exact erase_sorted h

theorem mem_keys_lookup {j : Nat} : ∀ {s : Store}, Store.lookup j s ≠ none → j ∈ s.map (·.1)
  | [], h => by simp [Store.lookup] at h
  | (k, v) :: s, h => by
    simp only [Store.lookup] at h
    split at h
    · rename_i e; subst e; simp
    · exact List.mem_cons_of_mem _ (mem_keys_lookup h)

/-- Undoing the difference between two sorted stores gives the first back. -/
theorem revert_diff {s s' : Store} (h : Sorted s) (h' : Sorted s') : revert (diff s s') s' = s := by
  refine ext (revert_sorted _ h') h (revert_lookup _ _ ?_ ?_)
  · intro q hq
    simp only [diff, List.mem_filterMap] at hq
    obtain ⟨k, -, hk⟩ := hq
    split at hk
    · cases hk
    · cases hk; rfl
  · intro j hj
    by_cases e : Store.lookup j s = Store.lookup j s'
    · exact e.symm
    · exfalso
      have hm : j ∈ ((s ++ s').map (·.1)).eraseDups := by
        rw [List.mem_eraseDups, List.map_append, List.mem_append]
        cases a : Store.lookup j s
        · cases b : Store.lookup j s'
          · rw [a, b] at e; exact absurd rfl e
          · exact .inr (mem_keys_lookup (by simp [b]))
        · exact .inl (mem_keys_lookup (by simp [a]))
      exact hj (j, Store.lookup j s) (by
        simp only [diff, List.mem_filterMap]
        exact ⟨j, hm, by simp [e]⟩) rfl

theorem laws : @Laws small fun _ s => Sorted s where
  empty _ := List.Pairwise.nil
  perform := by
    intro n s op h
    cases op with
    | put k v => exact insert_sorted h
    | add k v => show Sorted (Small.perform _ s).1; simp only [Small.perform]; split; exact h; exact insert_sorted h
    | get k => exact h
    | delete k => exact erase_sorted h
  read := by
    intro n s op h
    cases op <;> first | rfl | cases h
  undo := by
    intro n s op h
    exact revert_diff h (show Sorted (Small.perform op s).1 by
      cases op with
      | put k v => exact insert_sorted h
      | add k v => simp only [Small.perform]; split; exact h; exact insert_sorted h
      | get k => exact h
      | delete k => exact erase_sorted h)

end Idb.Tx.Small

namespace Idb.Tx
open Small

/-- **Part 2**, for the small stores, with aborts that put back a copy (the corrected options do this). -/
theorem addsUp_snapshot {o : Opts} (ht : o.throwTerminates = true) (hc : o.cleanupOnlyActive = true)
    (hu : o.undoLog = false) : @AddsUp small o := by
  intro p stores w hS h hf
  exact @addsUp_of small _ laws o ht (.inr hc) p stores w hS (fun e => by simp [hu] at e) h hf

theorem corrected_addsUp : @AddsUp small corrected := addsUp_snapshot rfl rfl rfl

/-- **Part 2**, for the small stores, with aborts that undo their own changes, as the spec says; then `#489`
(`cleanupOnlyActive`) is not needed, but the initial stores must be sorted (see `not_addsUp_unsorted`). -/
theorem addsUp_undo {o : Opts} (ht : o.throwTerminates = true) (hu : o.undoLog = true) :
    ∀ p stores w, p.Scoped → (∀ n, Sorted (getStore stores n)) → Reachable p o stores w →
      (∀ x ∈ w.txs, x.st = .finished) →
    (∀ n, getStore w.stores n = getStore (replay p stores (w.serial p)).1 n) ∧
    ∀ r ∈ w.serial p,
      (∀ res, Ev.success r res ∈ w.log → (r, res) ∈ (replay p stores (w.serial p)).2) ∧
      (∀ e, Ev.error r e ∈ w.log → (r, .err e) ∈ (replay p stores (w.serial p)).2) :=
  fun p stores w hS h0 h hf => @addsUp_of small _ laws o ht (.inl hu) p stores w hS (fun _ => h0) h hf

namespace Counterexamples

def unsortedStore : Stores := [(0, ([(2, 0), (1, 0)] : Small.Store))]

/-- With aborts that undo their changes, an unsorted initial store does not come back: `failingInHandler` aborts, and
undoing its `put(1, 1)` leaves the store sorted, so different from the one it started with. A limit of the model's
small stores, not of the spec: they are meant to be sorted. -/
theorem not_addsUp_unsorted {o : Opts} (hu : o.undoLog = true) (he : o.eventDooms = true) (hf : o.failureDooms = true) :
    ¬ ∀ w, Reachable failingInHandler o unsortedStore w → (∀ x ∈ w.txs, x.st = .finished) →
      ∀ n, getStore w.stores n = getStore (replay failingInHandler unsortedStore (w.serial failingInHandler)).1 n := by
  intro hn
  obtain ⟨a, b, c, d, e, f⟩ := o; cases hu; cases he; cases hf
  have h : (run failingInHandler { prose := a, cleanupOnlyActive := b, throwTerminates := c, failureDooms := true, eventDooms := true, undoLog := true }
      (init failingInHandler unsortedStore) (List.replicate 16 0)).any (fun w =>
      w.txs.all (·.st = .finished) && getStore w.stores 0 !=
        getStore (replay failingInHandler unsortedStore (w.serial failingInHandler)).1 0) = true := by
    cases a <;> cases b <;> cases c <;> decide
  obtain ⟨w, l, h⟩ := run_any h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  exact h.2 (hn w (.later .init l) h.1 0)

end Counterexamples

#print axioms corrected_addsUp
#print axioms addsUp_undo
#print axioms Counterexamples.not_addsUp_unsorted

end Idb.Tx
