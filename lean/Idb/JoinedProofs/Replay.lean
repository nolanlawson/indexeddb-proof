import Idb.JoinedStatements
import Idb.Proofs.AbortRestores
/-! # Replaying requests

What stores must obey for the proofs (`Laws`), and how a replay changes when a request is inserted into it. -/
namespace Idb.Tx

/-- `Ok n s`: `s` is a possible content of store number `n`. -/
structure Laws [Backend] (Ok : Nat → Store → Prop) : Prop where
  empty : ∀ n, Ok n default
  perform : ∀ {n s} (op : Op), Ok n s → Ok n (Backend.perform n op s).1
  read : ∀ {n s} {op : Op}, Backend.isRead op = true → (Backend.perform n op s).1 = s
  /-- Undoing a change just after it was made gives the old store. -/
  undo : ∀ {n s} (op : Op), Ok n s →
    let s' := (Backend.perform n op s).1
    Backend.revert (Backend.diff s s') s' = s

section
variable [Backend]

/-- The same contents, store by store. -/
def Same (S S' : Stores) : Prop := ∀ n, getStore S n = getStore S' n ∧ (hasStore S n ↔ hasStore S' n)

theorem Same.rfl {S : Stores} : Same S S := fun _ => ⟨Eq.refl _, Iff.rfl⟩
theorem Same.symm {S S' : Stores} (h : Same S S') : Same S' S := fun n => ⟨(h n).1.symm, (h n).2.symm⟩
theorem Same.trans {S S' S'' : Stores} (h : Same S S') (h' : Same S' S'') : Same S S'' :=
  fun n => ⟨(h n).1.trans (h' n).1, (h n).2.trans (h' n).2⟩

theorem set_same {S : Stores} {n s} (h : hasStore S n) : getStore (setStore S n s) n = s := by
  rw [getStore_setStore, ite_eq_left rfl, ite_eq_left (hasStore_iff.1 h)]

theorem set_absent {S : Stores} {n s} (h : ¬ hasStore S n) : getStore (setStore S n s) n = getStore S n := by
  rw [getStore_absent h, getStore_absent (fun c => h (hasStore_setStore.1 c))]

theorem set_other {S : Stores} {m n s} (h : m ≠ n) : getStore (setStore S m s) n = getStore S n := by
  rw [getStore_setStore, ite_eq_right h]

/-- After a change to one store: either the new contents, or nothing changed there. -/
theorem get_set {S : Stores} {m n s} : (m = n ∧ hasStore S n ∧ getStore (setStore S m s) n = s) ∨
    ((m ≠ n ∨ ¬ hasStore S n) ∧ getStore (setStore S m s) n = getStore S n) := by
  by_cases e : m = n
  · subst e
    by_cases h : hasStore S m
    · exact .inl ⟨rfl, h, set_same h⟩
    · exact .inr ⟨.inr h, set_absent h⟩
  · exact .inr ⟨.inl e, set_other e⟩

/-- What `setStore` gives for store `n` depends only on that store. -/
theorem set_congr {S S' : Stores} {m n s s'} (h : getStore S n = getStore S' n) (h' : hasStore S n ↔ hasStore S' n)
    (hs : m = n → s = s') : getStore (setStore S m s) n = getStore (setStore S' m s') n := by
  rcases get_set (S := S) (m := m) (n := n) (s := s) with ⟨e, a, b⟩ | ⟨a, b⟩ <;>
    rcases get_set (S := S') (m := m) (n := n) (s := s') with ⟨e', a', b'⟩ | ⟨a', b'⟩ <;> grind

theorem Same.set {S S' : Stores} (h : Same S S') (m s) : Same (setStore S m s) (setStore S' m s) := fun n => by
  exact ⟨set_congr (h n).1 (h n).2 fun _ => Eq.refl _, by rw [hasStore_setStore, hasStore_setStore]; exact (h n).2⟩

theorem same_set_self {S : Stores} {n} : Same (setStore S n (getStore S n)) S := fun m => by
  refine ⟨?_, hasStore_setStore⟩
  rcases get_set (S := S) (m := n) (n := m) (s := getStore S n) with ⟨e, -, h⟩ | ⟨-, h⟩
  · rw [h, e]
  · exact h

theorem same_set_swap {S : Stores} {m n s s'} (h : m ≠ n) :
    Same (setStore (setStore S m s) n s') (setStore (setStore S n s') m s) := fun k => by
  refine ⟨?_, by simp only [hasStore_setStore]⟩
  by_cases e : m = k
  · subst e
    rw [set_other (Ne.symm h)]; exact set_congr (set_other (Ne.symm h)).symm hasStore_setStore.symm fun _ => rfl
  · rw [set_other (m := m) e]; exact set_congr (set_other e) hasStore_setStore fun _ => rfl

/-! ## Replay -/

theorem replay_append {p : Prog} {S : Stores} {A B} : replay p S (A ++ B) =
    ((replay p (replay p S A).1 B).1, (replay p S A).2 ++ (replay p (replay p S A).1 B).2) := by
  induction A generalizing S with
  | nil => rfl
  | cons r A ih =>
    simp only [List.cons_append, replay]
    split
    · exact ih
    · simp only [ih, List.cons_append]

theorem Same.replay {p : Prog} {S S' : Stores} (h : Same S S') (rs) :
    Same (replay p S rs).1 (Tx.replay p S' rs).1 ∧ (Tx.replay p S rs).2 = (Tx.replay p S' rs).2 := by
  induction rs generalizing S S' with
  | nil => exact ⟨h, Eq.refl _⟩
  | cons r rs ih =>
    simp only [Tx.replay]
    split
    · exact ih h
    · rename_i d _
      rw [(h d.store).1]
      have := ih (h.set d.store (Backend.perform d.store d.op (getStore S' d.store)).1)
      exact ⟨this.1, by rw [this.2]⟩

theorem replay_hasStore {p : Prog} {S : Stores} {rs n} : hasStore (replay p S rs).1 n ↔ hasStore S n := by
  induction rs generalizing S with
  | nil => rfl
  | cons r rs ih => simp only [replay]; split; exact ih; exact ih.trans hasStore_setStore

/-- Requests that only read a store leave it alone. -/
theorem replay_reads {Ok} (L : Laws Ok) {p : Prog} {S : Stores} {rs n}
    (h : ∀ r ∈ rs, ∀ d, p.reqs[r]? = some d → d.store = n → Backend.isRead d.op = true) :
    getStore (replay p S rs).1 n = getStore S n := by
  induction rs generalizing S with
  | nil => rfl
  | cons r rs ih =>
    have ih := fun S => ih (S := S) fun r hr => h r (.tail _ hr)
    simp only [replay]
    split
    · exact ih S
    · rename_i d hd
      refine (ih _).trans ?_
      rcases get_set (S := S) (m := d.store) (n := n) (s := (Backend.perform d.store d.op (getStore S d.store)).1) with ⟨e, -, a⟩ | ⟨-, a⟩
      · rw [a, L.read (h r (.head _) d hd e), e]
      · exact a

/-- Changing a store that later requests do not use gives the same results, and the same other stores. -/
theorem replay_set {p : Prog} {S : Stores} {rs n s} (h : ∀ r ∈ rs, ∀ d, p.reqs[r]? = some d → d.store ≠ n) :
    Same (replay p (setStore S n s) rs).1 (setStore (replay p S rs).1 n s) ∧
    (replay p (setStore S n s) rs).2 = (replay p S rs).2 := by
  induction rs generalizing S with
  | nil => exact ⟨.rfl, rfl⟩
  | cons r rs ih =>
    have ih := fun S => ih (S := S) fun r hr => h r (.tail _ hr)
    simp only [replay]
    split
    · exact ih S
    · rename_i d hd
      have hn := h r (.head _) d hd
      have e : getStore (setStore S n s) d.store = getStore S d.store := set_other (Ne.symm hn)
      rw [e]
      have a := (same_set_swap (S := S) (s := s) (s' := (Backend.perform d.store d.op (getStore S d.store)).1) (Ne.symm hn)).replay (p := p) rs
      have b := ih (setStore S d.store (Backend.perform d.store d.op (getStore S d.store)).1)
      exact ⟨a.1.trans b.1, by rw [a.2, b.2]⟩

/-- Later requests do not notice request `r`, and it does not notice them: they do not use its store, or all of them
only read it. -/
def Apart (p : Prog) (d : ReqDef) (rs : List Nat) : Prop :=
  (∀ r ∈ rs, ∀ d', p.reqs[r]? = some d' → d'.store ≠ d.store) ∨
  (Backend.isRead d.op = true ∧ ∀ r ∈ rs, ∀ d', p.reqs[r]? = some d' → d'.store = d.store → Backend.isRead d'.op = true)

/-- **Inserting a request.** Performing `r` now, after `A` and `B`, is the same as if it had come before `B`. -/
theorem replay_insert {Ok} (L : Laws Ok) {p : Prog} {S : Stores} {A B r d} (hd : p.reqs[r]? = some d) (h : Apart p d B) :
    let now := replay p S (A ++ B)
    let s := Backend.perform d.store d.op (getStore now.1 d.store)
    Same (setStore now.1 d.store s.1) (replay p S (A ++ r :: B)).1 ∧
    (replay p S (A ++ r :: B)).2 = (replay p S A).2 ++ (r, s.2) :: (replay p (replay p S A).1 B).2 := by
  intro now s
  have unread : getStore now.1 d.store = getStore (replay p S A).1 d.store := by
    simp only [now, replay_append]
    refine replay_reads L fun r hr d' hd' e => ?_
    rcases h with h | h
    · exact absurd e (h r hr d' hd')
    · exact h.2 r hr d' hd' e
  simp only [replay_append, now, replay, hd, s] at unread ⊢
  rw [unread]
  rcases h with h | ⟨h, -⟩
  · obtain ⟨a, b⟩ := replay_set (p := p) (S := (replay p S A).1) (s := (Backend.perform d.store d.op (getStore (replay p S A).1 d.store)).1) h
    exact ⟨a.symm, by rw [b]⟩
  · rw [L.read h]
    have a := (same_set_self (S := (replay p S A).1) (n := d.store)).replay (p := p) B
    refine ⟨?_, by rw [a.2]⟩
    have b := same_set_self (S := (replay p (replay p S A).1 B).1) (n := d.store)
    rw [unread] at b; exact b.trans a.1.symm

theorem replay_ok {Ok} (L : Laws Ok) {p : Prog} {S : Stores} {rs} (h : ∀ n, Ok n (getStore S n)) (n) :
    Ok n (getStore (replay p S rs).1 n) := by
  induction rs generalizing S with
  | nil => exact h n
  | cons r rs ih =>
    simp only [replay]; split
    · exact ih h
    · refine ih fun m => ?_
      rename_i d _
      rcases get_set (S := S) (m := d.store) (n := m) (s := (Backend.perform d.store d.op (getStore S d.store)).1) with ⟨e, -, a⟩ | ⟨-, a⟩
      · rw [a, ← e]; exact L.perform _ (h _)
      · rw [a]; exact h m

/-! ## Undoing -/

theorem undo_hasStore {j S n} : hasStore (undo j S) n ↔ hasStore S n := by
  unfold undo
  induction j generalizing S with
  | nil => rfl
  | cons c j ih => exact (ih (S := setStore S _ _)).trans hasStore_setStore

theorem Same.undo {S S' : Stores} (h : Same S S') (j) : Same (undo j S) (Tx.undo j S') := by
  unfold Tx.undo
  induction j generalizing S S' with
  | nil => exact h
  | cons c j ih => simp only [List.foldl_cons]; rw [(h c.1).1]; exact ih (h.set _ _)

/-- Undoing leaves other stores alone. -/
theorem undo_other {j S n} (h : ∀ c ∈ j, c.1 ≠ n) : getStore (undo j S) n = getStore S n := by
  unfold undo
  induction j generalizing S with
  | nil => rfl
  | cons c j ih =>
    refine (ih (S := setStore S _ _) fun c hc => h c (.tail _ hc)).trans ?_
    exact set_other (h c (.head _))

/-- What undoing gives for a store only depends on that store. -/
theorem undo_congr {j S S' n} (h : getStore S n = getStore S' n) (h' : hasStore S n ↔ hasStore S' n) :
    getStore (undo j S) n = getStore (undo j S') n := by
  unfold undo
  induction j generalizing S S' with
  | nil => exact h
  | cons c j ih =>
    exact ih (set_congr h h' fun e => by rw [e, h]) (by rw [hasStore_setStore, hasStore_setStore]; exact h')

/-- Undoing a transaction whose last change was just made. -/
theorem undo_step {Ok} (L : Laws Ok) {S : Stores} {m} {op : Op} {j} (h : Ok m (getStore S m)) :
    let s' := (Backend.perform m op (getStore S m)).1
    Same (undo ((m, Backend.diff (getStore S m) s') :: j) (setStore S m s')) (undo j S) := by
  intro s'
  refine Same.undo (S := setStore (setStore S m s') m _) (fun n => ⟨?_, by simp only [hasStore_setStore]⟩) j
  by_cases e : m = n
  · subst e
    by_cases h' : hasStore S m
    · rw [set_same (hasStore_setStore.2 h'), set_same h']; exact L.undo op h
    · rw [set_absent (fun c => h' (hasStore_setStore.1 c)), set_absent h']
  · rw [set_other e, set_other e]

theorem restore_hasStore {b S n} : hasStore (restore b S) n ↔ hasStore S n := hasStore_restore

theorem restore_congr {b S S' n} (h : getStore S n = getStore S' n) (h' : hasStore S n ↔ hasStore S' n) :
    getStore (restore b S) n = getStore (restore b S') n := by
  unfold restore
  induction b generalizing S S' with
  | nil => exact h
  | cons c b ih =>
    exact ih (S := setStore S _ _) (S' := setStore S' _ _) (set_congr h h' fun _ => rfl)
      (by rw [hasStore_setStore, hasStore_setStore]; exact h')

/-! ## One store at a time -/

/-- What a replay gives for a store only depends on that store. -/
theorem replay_congr_at {p : Prog} {S S' : Stores} {n} (h : getStore S n = getStore S' n) (h' : hasStore S n ↔ hasStore S' n)
    (rs) : getStore (replay p S rs).1 n = getStore (replay p S' rs).1 n := by
  induction rs generalizing S S' with
  | nil => exact h
  | cons r rs ih =>
    simp only [replay]; split
    · exact ih h h'
    · rename_i d _
      exact ih (set_congr h h' fun e => by subst e; rw [h]) (by rw [hasStore_setStore, hasStore_setStore]; exact h')

/-- Leaving out requests that do not change store `n`. -/
theorem replay_remove_at {Ok} (L : Laws Ok) {p : Prog} {S : Stores} {A X B n}
    (h : ∀ r ∈ X, ∀ d, p.reqs[r]? = some d → d.store = n → Backend.isRead d.op = true) :
    getStore (replay p S (A ++ X ++ B)).1 n = getStore (replay p S (A ++ B)).1 n := by
  rw [replay_append, replay_append, replay_append]
  exact replay_congr_at (replay_reads L h) (replay_hasStore) B

/-- The results of requests only depend on the stores they use. -/
theorem replay_res_congr {p : Prog} {S S' : Stores} {rs}
    (h : ∀ r ∈ rs, ∀ d, p.reqs[r]? = some d → getStore S d.store = getStore S' d.store ∧ (hasStore S d.store ↔ hasStore S' d.store)) :
    (replay p S rs).2 = (replay p S' rs).2 := by
  induction rs generalizing S S' with
  | nil => rfl
  | cons r rs ih =>
    simp only [replay]; split
    · exact ih fun r' hr' => h r' (.tail _ hr')
    · rename_i d hd
      obtain ⟨h1, h2⟩ := h r (.head _) d hd
      rw [h1]
      rw [ih (S := setStore S d.store _) (S' := setStore S' d.store _) fun r' hr' d' hd' =>
        ⟨set_congr (h r' (.tail _ hr') d' hd').1 (h r' (.tail _ hr') d' hd').2 fun _ => rfl,
         by rw [hasStore_setStore, hasStore_setStore]; exact (h r' (.tail _ hr') d' hd').2⟩]

/-- Leaving out requests whose stores later requests only read, if at all. -/
theorem replay_remove_res {Ok} (L : Laws Ok) {p : Prog} {S : Stores} {A X B}
    (h : ∀ r ∈ B, ∀ d, p.reqs[r]? = some d → ∀ r' ∈ X, ∀ d', p.reqs[r']? = some d' → d'.store = d.store → Backend.isRead d'.op = true) :
    (replay p S (A ++ X ++ B)).2 = (replay p S A).2 ++ (replay p (replay p S A).1 X).2 ++ (replay p (replay p S A).1 B).2 := by
  rw [replay_append, replay_append]
  simp only
  rw [replay_res_congr (S := (replay p (replay p S A).1 X).1) (S' := (replay p S A).1)]
  exact fun r hr d hd => ⟨replay_reads L fun r' hr' d' hd' e => h r hr d hd r' hr' d' hd' e, replay_hasStore⟩

theorem restore_other {b : List (Nat × Store)} {S n} (h : ∀ c ∈ b, c.1 ≠ n) : getStore (restore b S) n = getStore S n := by
  unfold restore
  induction b generalizing S with
  | nil => rfl
  | cons c b ih => exact (ih (S := setStore S _ _) fun c hc => h c (.tail _ hc)).trans (set_other (h c (.head _)))

/-- Putting back a copy of a store does not depend on what is there now. -/
theorem restore_mem {b : List (Nat × Store)} {S S' n} (hn : n ∈ b.map (·.1)) (h' : hasStore S n ↔ hasStore S' n) :
    getStore (restore b S) n = getStore (restore b S') n := by
  unfold restore
  induction b generalizing S S' with
  | nil => cases hn
  | cons c b ih =>
    simp only [List.foldl_cons]
    by_cases hb : n ∈ b.map (·.1)
    · exact ih hb (by rw [hasStore_setStore, hasStore_setStore]; exact h')
    · have hc : c.1 = n := by simp [hb] at hn; exact hn.symm
      have e := fun T => restore_other (b := b) (S := T) (n := n) fun c hc' e => hb (e ▸ List.mem_map_of_mem hc')
      unfold restore at e
      rw [e, e]
      rw [← hc]
      by_cases hs : hasStore S c.1
      · rw [set_same hs, set_same (h'.1 (hc ▸ hs) |> fun x => hc ▸ x)]
      · have hs' : ¬ hasStore S' c.1 := fun x => hs (hc ▸ h'.2 (hc ▸ x))
        rw [set_absent hs, set_absent hs', getStore_absent hs, getStore_absent hs']

end
#print axioms replay_insert
#print axioms undo_step
end Idb.Tx
