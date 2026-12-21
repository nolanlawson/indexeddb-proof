/-! "Compare two keys". Numbers are integers here, not doubles; dates and binary keys are left out.
Strings are lists of code units. Order of types: array > string > number. -/
namespace Keys

inductive Key
  | num (n : Int)
  | str (s : List Nat)
  | arr (ks : List Key)

def cmpStr : List Nat → List Nat → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else cmpStr as bs

mutual
def cmp : Key → Key → Ordering
  | .num a, .num b => if a < b then .lt else if b < a then .gt else .eq
  | .num _, _ => .lt
  | .str _, .num _ => .gt
  | .str a, .str b => cmpStr a b
  | .str _, .arr _ => .lt
  | .arr a, .arr b => cmpArr a b
  | .arr _, _ => .gt
def cmpArr : List Key → List Key → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | a :: as, b :: bs => match cmp a b with
    | .eq => cmpArr as bs
    | o => o
end

theorem cmpStr_eq : ∀ {a b}, cmpStr a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [cmpStr] at h
  | a :: as, b :: bs, h => by
    simp only [cmpStr] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rw [cmpStr_eq h, show a = b by omega]

theorem cmpStr_trans : ∀ {a b c}, cmpStr a b = .lt → cmpStr b c = .lt → cmpStr a c = .lt
  | [], _, _ :: _, _, _ => by simp [cmpStr]
  | [], [], [], h, _ | _ :: _, [], _, h, _ => by simp [cmpStr] at h
  | _, _ :: _, [], _, h => by simp [cmpStr] at h
  | a :: as, b :: bs, c :: cs, h, k => by
    simp only [cmpStr] at *
    by_cases h1 : a < b <;> by_cases h2 : b < a <;> by_cases k1 : b < c <;> by_cases k2 : c < b <;>
      simp_all <;> try omega
    all_goals first
      | (have : a < c := by omega); simp [this]
      | (have e : a = c := by omega); subst e; simp; exact cmpStr_trans h k

mutual
theorem cmp_eq : ∀ {a b}, cmp a b = .eq → a = b
  | .num a, .num b, h => by
    simp only [cmp] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rw [show a = b by omega]
  | .str a, .str b, h => by simp only [cmp] at h; rw [cmpStr_eq h]
  | .arr a, .arr b, h => by simp only [cmp] at h; rw [cmpArr_eq h]
  | .num _, .str _, h | .num _, .arr _, h | .str _, .num _, h
  | .str _, .arr _, h | .arr _, .num _, h | .arr _, .str _, h => by simp [cmp] at h
theorem cmpArr_eq : ∀ {a b}, cmpArr a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [cmpArr] at h
  | a :: as, b :: bs, h => by
    simp only [cmpArr] at h
    split at h
    · next e => rw [cmp_eq e, cmpArr_eq h]
    · next o _ => exact absurd h (by assumption)
end

mutual
theorem cmp_trans : ∀ {a b c}, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt
  | .num a, .num b, .num c, h, k => by
    have lt : ∀ {x y : Int}, cmp (.num x) (.num y) = .lt → x < y := by
      intro x y h; simp only [cmp] at h; split at h
      · assumption
      · split at h <;> contradiction
    have : a < c := Int.lt_trans (lt h) (lt k)
    simp [cmp, this]
  | .str _, .str _, .str _, h, k => by simp only [cmp] at *; exact cmpStr_trans h k
  | .arr _, .arr _, .arr _, h, k => by simp only [cmp] at *; exact cmpArr_trans h k
  | .num _, _, .str _, _, _ | .num _, _, .arr _, _, _ | .str _, _, .arr _, _, _ => by simp [cmp]
  | .str _, .num _, _, h, _ | .arr _, .num _, _, h, _ | .arr _, .str _, _, h, _ => by simp [cmp] at h
  | _, .str _, .num _, _, k | _, .arr _, .num _, _, k | _, .arr _, .str _, _, k => by simp [cmp] at k
theorem cmpArr_trans : ∀ {a b c}, cmpArr a b = .lt → cmpArr b c = .lt → cmpArr a c = .lt
  | [], _, _ :: _, _, _ => by simp [cmpArr]
  | [], [], [], h, _ | _ :: _, [], _, h, _ => by simp [cmpArr] at h
  | _, _ :: _, [], _, h => by simp [cmpArr] at h
  | a :: as, b :: bs, c :: cs, h, k => by
    simp only [cmpArr] at *
    cases e : cmp a b <;> cases f : cmp b c <;> simp_all
    · simp [cmp_trans e f]
    · rw [← cmp_eq f, e]
    · rw [cmp_eq e, f]
    · rw [cmp_eq e, f]; exact cmpArr_trans h k
end

end Keys
#print axioms Keys.cmp_trans
