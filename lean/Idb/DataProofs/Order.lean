import Idb.Data

/-! # "Compare two keys" is a total order

`cmp a b = .eq` is exactly equality, `cmp` of swapped arguments is the opposite answer, and "less than" is
transitive. Every key is covered: numbers, dates, strings, binary, and arrays nested to any depth.
No hypotheses. -/
namespace Idb.Data

theorem cmpInt_self (a : Int) : cmpInt a a = .eq := by simp [cmpInt]
theorem cmpInt_eq {a b : Int} (h : cmpInt a b = .eq) : a = b := by
  unfold cmpInt at h; split at h
  · contradiction
  · split at h
    · contradiction
    · omega
theorem cmpInt_lt {a b : Int} : cmpInt a b = .lt ↔ a < b := by
  unfold cmpInt; split
  · simp [*]
  · split <;> simp <;> omega
theorem cmpInt_swap (a b : Int) : cmpInt b a = (cmpInt a b).swap := by
  unfold cmpInt; split <;> split <;> first | rfl | omega

theorem cmpList_self : ∀ a, cmpList a a = .eq
  | [] => rfl
  | a :: as => by simp [cmpList, cmpList_self as]
theorem cmpList_eq : ∀ {a b}, cmpList a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [cmpList] at h
  | a :: as, b :: bs, h => by
    simp only [cmpList] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rw [cmpList_eq h, show a = b by omega]
theorem cmpList_swap : ∀ a b, cmpList b a = (cmpList a b).swap
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [cmpList]
    split <;> split <;> first | rfl | omega | skip
    rw [cmpList_swap as bs]
theorem cmpList_trans : ∀ {a b c}, cmpList a b = .lt → cmpList b c = .lt → cmpList a c = .lt
  | [], _, _ :: _, _, _ => by simp [cmpList]
  | [], [], [], h, _ | _ :: _, [], _, h, _ => by simp [cmpList] at h
  | _, _ :: _, [], _, h => by simp [cmpList] at h
  | a :: as, b :: bs, c :: cs, h, k => by
    simp only [cmpList] at *
    by_cases h1 : a < b <;> by_cases h2 : b < a <;> by_cases k1 : b < c <;> by_cases k2 : c < b <;>
      simp_all <;> try omega
    all_goals first
      | (have : a < c := by omega); simp [this]
      | (have e : a = c := by omega); subst e; simp; exact cmpList_trans h k

mutual
/-- Reflexive. -/
theorem cmp_self : ∀ a, cmp a a = .eq
  | .num a | .date a => by simp only [cmp, cmpInt_self]
  | .str a | .bin a => by simp only [cmp, cmpList_self]
  | .arr a => by simp only [cmp, cmpKeys_self a]
theorem cmpKeys_self : ∀ a, cmpKeys a a = .eq
  | [] => by simp only [cmpKeys]
  | a :: as => by simp only [cmpKeys, cmp_self a, cmpKeys_self as]
end

mutual
/-- Antisymmetric: keys that compare as equal are the same key. -/
theorem cmp_eq : ∀ {a b}, cmp a b = .eq → a = b
  | .num a, .num b, h | .date a, .date b, h => by simp only [cmp] at h; rw [cmpInt_eq h]
  | .str a, .str b, h | .bin a, .bin b, h => by simp only [cmp] at h; rw [cmpList_eq h]
  | .arr a, .arr b, h => by simp only [cmp] at h; rw [cmpKeys_eq h]
  | .num _, .date _, h | .num _, .str _, h | .num _, .bin _, h | .num _, .arr _, h
  | .date _, .num _, h | .date _, .str _, h | .date _, .bin _, h | .date _, .arr _, h
  | .str _, .num _, h | .str _, .date _, h | .str _, .bin _, h | .str _, .arr _, h
  | .bin _, .num _, h | .bin _, .date _, h | .bin _, .str _, h | .bin _, .arr _, h
  | .arr _, .num _, h | .arr _, .date _, h | .arr _, .str _, h | .arr _, .bin _, h => by
    simp [cmp, Key.rank] at h
theorem cmpKeys_eq : ∀ {a b}, cmpKeys a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [cmpKeys] at h
  | a :: as, b :: bs, h => by
    simp only [cmpKeys] at h
    split at h
    · next e => rw [cmp_eq e, cmpKeys_eq h]
    · next o _ => exact absurd h (by assumption)
end

mutual
/-- Swapping the arguments gives the opposite answer. -/
theorem cmp_swap : ∀ a b, cmp b a = (cmp a b).swap
  | .num a, .num b | .date a, .date b => by simp only [cmp]; exact cmpInt_swap a b
  | .str a, .str b | .bin a, .bin b => by simp only [cmp]; exact cmpList_swap a b
  | .arr a, .arr b => by simp only [cmp]; exact cmpKeys_swap a b
  | .num _, .date _ | .num _, .str _ | .num _, .bin _ | .num _, .arr _
  | .date _, .num _ | .date _, .str _ | .date _, .bin _ | .date _, .arr _
  | .str _, .num _ | .str _, .date _ | .str _, .bin _ | .str _, .arr _
  | .bin _, .num _ | .bin _, .date _ | .bin _, .str _ | .bin _, .arr _
  | .arr _, .num _ | .arr _, .date _ | .arr _, .str _ | .arr _, .bin _ => by simp [cmp, Key.rank]
theorem cmpKeys_swap : ∀ a b, cmpKeys b a = (cmpKeys a b).swap
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [cmpKeys]
  | a :: as, b :: bs => by
    simp only [cmpKeys]
    rw [cmp_swap a b, cmpKeys_swap as bs]
    cases cmp a b <;> rfl
end

theorem cmp_lt_rank {a b} (h : cmp a b = .lt) : a.rank ≤ b.rank := by
  cases a <;> cases b <;> simp_all [cmp, Key.rank]
theorem cmp_of_rank {a b : Key} (h : a.rank < b.rank) : cmp a b = .lt := by
  cases a <;> cases b <;> simp_all [cmp, Key.rank]

mutual
/-- Transitive. -/
theorem cmp_trans : ∀ {a b c}, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt
  | a, b, c, h, k => by
    have h' := cmp_lt_rank h; have k' := cmp_lt_rank k
    by_cases r : a.rank < c.rank
    · exact cmp_of_rank r
    · cases a <;> cases b <;> cases c <;> simp_all [Key.rank] <;> simp only [cmp] at h k ⊢
      · rw [cmpInt_lt] at *; omega
      · rw [cmpInt_lt] at *; omega
      · exact cmpList_trans h k
      · exact cmpList_trans h k
      · exact cmpKeys_trans h k
theorem cmpKeys_trans : ∀ {a b c}, cmpKeys a b = .lt → cmpKeys b c = .lt → cmpKeys a c = .lt
  | [], _, _ :: _, _, _ => by simp [cmpKeys]
  | [], [], [], h, _ | _ :: _, [], _, h, _ => by simp [cmpKeys] at h
  | _, _ :: _, [], _, h => by simp [cmpKeys] at h
  | a :: as, b :: bs, c :: cs, h, k => by
    simp only [cmpKeys] at *
    cases e : cmp a b <;> cases f : cmp b c <;> simp_all
    · simp [cmp_trans e f]
    · rw [← cmp_eq f, e]
    · rw [cmp_eq e, f]
    · rw [cmp_eq e, f]; exact cmpKeys_trans h k
end

theorem cmp_gt {a b} : cmp a b = .gt ↔ cmp b a = .lt := by
  rw [cmp_swap a b]; cases cmp a b <;> simp

/-! ## The same facts for the Boolean tests the model uses -/

@[simp] theorem eq_iff {a b : Key} : eq a b = true ↔ a = b := by
  simp only [eq, beq_iff_eq]; exact ⟨cmp_eq, fun h => h ▸ cmp_self a⟩
@[simp] theorem eq_false {a b : Key} : eq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, eq_iff]
theorem lt_iff {a b : Key} : lt a b = true ↔ cmp a b = .lt := by simp [lt]
@[simp] theorem lt_irrefl (a : Key) : lt a a = false := by simp [lt, cmp_self]
theorem lt_trans {a b c : Key} (h : lt a b) (k : lt b c) : lt a c :=
  lt_iff.2 (cmp_trans (lt_iff.1 h) (lt_iff.1 k))
theorem lt_asymm {a b : Key} (h : lt a b) : lt b a = false := by
  cases k : lt b a with
  | false => rfl
  | true => simpa using lt_trans h k
theorem lt_ne {a b : Key} (h : lt a b) : a ≠ b := by rintro rfl; simp at h
theorem lt_total (a b : Key) : lt a b ∨ a = b ∨ lt b a := by
  cases h : cmp a b with
  | lt => exact .inl (lt_iff.2 h)
  | eq => exact .inr (.inl (cmp_eq h))
  | gt => exact .inr (.inr (lt_iff.2 (cmp_gt.1 h)))
theorem not_lt {a b : Key} : lt a b = false ↔ a = b ∨ lt b a := by
  constructor
  · intro h; rcases lt_total a b with k | k | k
    · simp [k] at h
    · exact .inl k
    · exact .inr k
  · rintro (rfl | h)
    · simp
    · exact lt_asymm h

/-- All of it in one statement: `le` is a total order on `Key`, and `lt` is its strict part. -/
theorem key_total_order :
    (∀ a, le a a) ∧ (∀ a b, le a b → le b a → a = b) ∧ (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b ∨ le b a) ∧ (∀ a b, lt a b ↔ le a b ∧ a ≠ b) := by
  have le_iff : ∀ a b, le a b = true ↔ a = b ∨ lt a b := by
    intro a b; rw [le, Bool.not_eq_true', not_lt, @eq_comm _ b a]
  simp only [le_iff]
  refine ⟨fun a => .inl trivial, ?_, ?_, ?_, ?_⟩
  · rintro a b (h | h) (k | k)
    · exact h
    · exact h
    · exact k.symm
    · simp [lt_asymm h] at k
  · rintro a b c (rfl | h) (rfl | k)
    · exact .inl rfl
    · exact .inr k
    · exact .inr h
    · exact .inr (lt_trans h k)
  · intro a b; rcases lt_total a b with h | h | h
    · exact .inl (.inr h)
    · exact .inl (.inl h)
    · exact .inr (.inr h)
  · intro a b; constructor
    · intro h; exact ⟨.inr h, lt_ne h⟩
    · rintro ⟨h | h, n⟩
      · exact absurd h n
      · exact h

/-! ## Index entries: ordered by key, then by primary key -/

theorem entryLt_iff {a b : Entry} : entryLt a b = true ↔ lt a.1 b.1 ∨ (a.1 = b.1 ∧ lt a.2 b.2) := by
  simp [entryLt]
theorem entryLt_irrefl (a : Entry) : entryLt a a = false := by simp [entryLt]
theorem entryLt_trans {a b c : Entry} (h : entryLt a b) (k : entryLt b c) : entryLt a c := by
  rw [entryLt_iff] at *
  rcases h with h | ⟨h, h'⟩ <;> rcases k with k | ⟨k, k'⟩
  · exact .inl (lt_trans h k)
  · exact .inl (k ▸ h)
  · exact .inl (h ▸ k)
  · exact .inr ⟨h.trans k, lt_trans h' k'⟩
theorem entryLt_total (a b : Entry) : entryLt a b ∨ a = b ∨ entryLt b a := by
  simp only [entryLt_iff]
  rcases lt_total a.1 b.1 with h | h | h
  · exact .inl (.inl h)
  · rcases lt_total a.2 b.2 with k | k | k
    · exact .inl (.inr ⟨h, k⟩)
    · exact .inr (.inl (Prod.ext h k))
    · exact .inr (.inr (.inr ⟨h.symm, k⟩))
  · exact .inr (.inr (.inl h))

end Idb.Data
