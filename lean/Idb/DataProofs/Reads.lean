import Idb.DataProofs.WellFormed

/-! # Reads agree with a simple specification

The list a read works on is `Store.source`; in a well-formed store it is strictly sorted by (key, primary key)
(`source_sorted`), and an index record carries the value now in the store (`source_value`). -/
namespace Idb.Data

/-- Order of records: by key, then by primary key. -/
def recLt (a b : Rec) : Bool := entryLt (a.key, a.primary) (b.key, b.primary)

theorem recLt_iff {a b : Rec} : recLt a b = true ↔ lt a.key b.key ∨ (a.key = b.key ∧ lt a.primary b.primary) :=
  entryLt_iff
theorem recLt_irrefl (a : Rec) : recLt a a = false := entryLt_irrefl _
theorem recLt_trans {a b c : Rec} (h : recLt a b) (k : recLt b c) : recLt a c := entryLt_trans h k
theorem recLt_asymm {a b : Rec} (h : recLt a b) : recLt b a = false := by
  cases k : recLt b a with
  | false => rfl
  | true => simpa [recLt_irrefl] using recLt_trans h k
theorem recLt_key {a b : Rec} (h : recLt a b) : lt b.key a.key = false := by
  rcases recLt_iff.1 h with h | ⟨h, -⟩
  · exact lt_asymm h
  · simp [h]

abbrev Sorted (rs : List Rec) : Prop := rs.Pairwise (recLt · ·)

theorem source_sorted {x} {s : Store} (w : s.WellFormed x) (i : Option Nat) : Sorted (s.source i) := by
  cases i with
  | none => exact List.pairwise_map.2 (w.sorted.imp fun h => recLt_iff.2 (.inl h))
  | some j =>
    simp only [Store.source]
    cases h : s.indexes[j]? with
    | none => simp
    | some i => simpa using List.pairwise_map.2 (w.indexes j i h).sorted

/-- Reading the store itself: its records, with the key as primary key. -/
theorem source_store {s : Store} {x : Rec} : x ∈ s.source none ↔ x.primary = x.key ∧ (x.key, x.value) ∈ s.records := by
  obtain ⟨k, p, v⟩ := x
  simp only [Store.source, List.mem_map, Prod.exists, Rec.mk.injEq]
  constructor
  · rintro ⟨a, b, h, rfl, rfl, rfl⟩; exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact ⟨_, _, h, rfl, rfl, rfl⟩

/-- Reading an index: exactly the extracted keys, each with a record that exists in the store, and its value. -/
theorem source_index {x} {s : Store} (w : s.WellFormed x) {j : Nat} {i : Index} (hi : s.indexes[j]? = some i) {y : Rec} :
    y ∈ s.source (some j) ↔ (y.primary, y.value) ∈ s.records ∧ y.key ∈ nthKeys (x y.primary) j := by
  obtain ⟨k, p, v⟩ := y
  have e := (w.indexes j i hi).exact k p
  simp only [Store.source, hi, Option.map_some, Option.getD_some, List.mem_map, Prod.exists, Rec.mk.injEq]
  constructor
  · rintro ⟨a, b, h, rfl, rfl, rfl⟩
    obtain ⟨⟨v, hv⟩, hk⟩ := e.1 h
    exact ⟨by rw [valueOf_eq w.sorted hv]; exact hv, hk⟩
  · rintro ⟨h, h'⟩
    exact ⟨_, _, e.2 ⟨⟨_, h⟩, h'⟩, rfl, rfl, valueOf_eq w.sorted h⟩

theorem store_wellFormed {x s} (w : State.WellFormed x s) (n : Nat) : (s.store n).WellFormed (x n) := by
  cases h : s.stores[n]? with
  | none => simp only [State.store, h]; exact empty_wellFormed rfl (by simp)
  | some st => rw [store_eq h]; exact w n st h

/-! ## `get`, `getKey`, `count` -/

/-- `x` is the lowest record in range: it is there, and any other comes later. -/
def IsLowest (rs : List Rec) (r : Range) (x : Rec) : Prop :=
  x ∈ rs ∧ r.has x.key ∧ ∀ y ∈ rs, r.has y.key → y = x ∨ recLt x y

/-- In a list sorted by a strict order, `find?` gives the least element that fits. -/
theorem find?_least {α} {R : α → α → Bool} {p : α → Bool} : ∀ {l : List α}, l.Pairwise (R · ·) → ∀ {x},
    l.find? p = some x → x ∈ l ∧ p x ∧ ∀ y ∈ l, p y → y = x ∨ R x y
  | [], _, x, h => by simp at h
  | a :: l, hl, x, h => by
    have ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    rw [List.find?_cons] at h; split at h
    · next hp =>
      cases h
      refine ⟨.head _, hp, fun y hy _ => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact .inl rfl
      · exact .inr (h1 y hy)
    · next hp =>
      have ⟨a1, a2, a3⟩ := find?_least h2 h
      refine ⟨.tail _ a1, a2, fun y hy py => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · simp [py] at hp
      · exact a3 y hy py

/-- `get` gives the value, and `getKey` the primary key, of the lowest record in range; nothing if there is none. -/
theorem get_lowest {x s} (w : State.WellFormed x s) (n i r) :
    (∃ y, IsLowest ((s.store n).source i) r y ∧
      run s (.get n i r) = (s, .value y.value) ∧ run s (.getKey n i r) = (s, .key y.primary)) ∨
    ((∀ y ∈ (s.store n).source i, r.has y.key = false) ∧
      run s (.get n i r) = (s, .none) ∧ run s (.getKey n i r) = (s, .none)) := by
  have hs := source_sorted (store_wellFormed w n) i
  simp only [run]
  cases h : ((s.store n).source i).find? (fun y => r.has y.key) with
  | some y => exact .inl ⟨y, find?_least hs h, rfl, rfl⟩
  | none => exact .inr ⟨by simpa using h, rfl, rfl⟩

/-- `count` is the length of what `getAll`/`getAllKeys` returns without a limit. This holds for `next` and `prev`;
with a unique direction `getAll` returns fewer. -/
theorem count_eq_getAll (s n i r) (d : Direction) (hd : d.unique = false) :
    ∃ rs, run s (.getAll n i r 0 d) = (s, .recs rs) ∧ run s (.count n i r) = (s, .count rs.length) := by
  refine ⟨_, rfl, ?_⟩
  cases d <;> simp [run, getAll, Direction.forward, Direction.unique] at *

/-! ## `getAll` -/

theorem firsts_spec : ∀ {l}, Sorted l → (firsts l).Pairwise (fun a b => lt a.key b.key) ∧
    ∀ x, x ∈ firsts l ↔ x ∈ l ∧ ∀ y ∈ l, y.key = x.key → y = x ∨ recLt x y := by
  intro l
  induction l using firsts.induct with
  | case1 => simp [firsts]
  | case2 r =>
    intro _; simp only [firsts, List.pairwise_singleton, true_and, List.mem_singleton]
    intro x; constructor
    · rintro rfl; exact ⟨rfl, fun y h _ => .inl h⟩
    · exact fun h => h.1
  | case3 r r' rs e ih =>
    intro hs
    have ⟨h1, h2⟩ := List.pairwise_cons.1 hs
    have ⟨h3, h4⟩ := List.pairwise_cons.1 h2
    have ⟨i1, i2⟩ := ih (List.pairwise_cons.2 ⟨fun y hy => h1 y (.tail _ hy), h4⟩)
    have e' := eq_iff.1 e
    have rr' := h1 r' (.head _)
    simp only [firsts, e, ite_true]
    refine ⟨i1, fun x => ?_⟩
    rw [i2]
    constructor
    · rintro ⟨hx, hm⟩
      refine ⟨by rcases List.mem_cons.1 hx with rfl | hx <;> simp [*], fun y hy hk => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hm _ (.head _) hk
      rcases List.mem_cons.1 hy with rfl | hy
      · rcases hm r (.head _) (e'.trans hk) with rfl | c
        · exact .inr rr'
        · exact .inr (recLt_trans c rr')
      · exact hm y (.tail _ hy) hk
    · rintro ⟨hx, hm⟩
      refine ⟨?_, fun y hy => hm y (by rcases List.mem_cons.1 hy with rfl | hy <;> simp [*])⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .head _
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases hm r (.head _) e' with rfl | c
        · exact .head _
        · simp [recLt_asymm rr'] at c
      · exact .tail _ hx
  | case4 r r' rs e ih =>
    intro hs
    have ⟨h1, h2⟩ := List.pairwise_cons.1 hs
    have ⟨h3, _⟩ := List.pairwise_cons.1 h2
    have ⟨i1, i2⟩ := ih h2
    have below : ∀ y ∈ r' :: rs, lt r.key y.key := by
      have c : lt r.key r'.key := by
        rcases recLt_iff.1 (h1 r' (.head _)) with c | c
        · exact c
        · exact absurd (eq_iff.2 c.1) e
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact c
      · rcases recLt_iff.1 (h3 y hy) with d | d
        · exact lt_trans c d
        · exact d.1 ▸ c
    simp only [firsts, e]
    refine ⟨List.pairwise_cons.2 ⟨fun y hy => below y ((i2 y).1 hy).1, i1⟩, fun x => ?_⟩
    simp only [Bool.false_eq_true, ite_false, List.mem_cons (b := r), i2]
    constructor
    · rintro (rfl | ⟨hx, hm⟩)
      · refine ⟨.inl rfl, ?_⟩
        rintro y (rfl | hy) hk
        · exact .inl rfl
        · exact absurd hk.symm (lt_ne (below y hy))
      · refine ⟨.inr hx, ?_⟩
        rintro y (rfl | hy) hk
        · exact absurd hk (lt_ne (below x hx))
        · exact hm y hy hk
    · rintro ⟨rfl | hx, hm⟩
      · exact .inl rfl
      · exact .inr ⟨hx, fun y hy => hm y (.inr hy)⟩

/-- `b` comes strictly after `a` for a reader or cursor with this direction. The unique directions must move in the
key itself. -/
def moves : Direction → Rec → Rec → Bool
  | .next, a, b => recLt a b
  | .nextunique, a, b => lt a.key b.key
  | .prev, a, b => recLt b a
  | .prevunique, a, b => lt b.key a.key

/-- Which records a direction shows: all in range, or for the unique directions, for every key the one with the lowest
primary key. (Also for `prevunique`: the spec wants "the first record" of the key there too.) -/
def Shown (rs : List Rec) (r : Range) (d : Direction) (x : Rec) : Prop :=
  x ∈ rs ∧ r.has x.key ∧ (d.unique → ∀ y ∈ rs, y.key = x.key → y = x ∨ recLt x y)

/-- `getAll` without a limit: strictly in the order of the direction (so nothing twice, and one record per key for
the unique directions), and exactly the records to be shown. -/
theorem getAll_spec {rs} (h : Sorted rs) (r : Range) (d : Direction) :
    (getAll rs r 0 d).Pairwise (moves d · ·) ∧ ∀ x, x ∈ getAll rs r 0 d ↔ Shown rs r d x := by
  have hf : Sorted (rs.filter fun x => r.has x.key) := h.filter _
  have ⟨f1, f2⟩ := firsts_spec hf
  have f3 : ∀ x, x ∈ firsts (rs.filter fun x => r.has x.key) ↔
      x ∈ rs ∧ r.has x.key ∧ ∀ y ∈ rs, y.key = x.key → y = x ∨ recLt x y := by
    intro x; rw [f2]; simp only [List.mem_filter]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, b, fun y hy e => c y ⟨hy, e ▸ b⟩ e⟩
    · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, fun y hy e => c y hy.1 e⟩
  cases d
  · exact ⟨by simpa [getAll, Direction.forward, Direction.unique, moves] using hf,
      by simp [getAll, Direction.forward, Direction.unique, Shown]⟩
  · exact ⟨by simpa [getAll, Direction.forward, Direction.unique, moves] using f1,
      by simp [getAll, Direction.forward, Direction.unique, Shown, f3]⟩
  · exact ⟨by simpa [getAll, Direction.forward, Direction.unique, moves, List.pairwise_reverse] using hf,
      by simp [getAll, Direction.forward, Direction.unique, Shown]⟩
  · exact ⟨by simpa [getAll, Direction.forward, Direction.unique, moves, List.pairwise_reverse] using f1,
      by simp [getAll, Direction.forward, Direction.unique, Shown, f3]⟩

/-- A limit only cuts the list off. -/
theorem getAll_limit (rs r d) {n : Nat} (h : n ≠ 0) : getAll rs r n d = (getAll rs r 0 d).take n := by
  simp [getAll, h]

/-- The unique directions leave no key out. -/
theorem getAll_unique_complete {rs} (h : Sorted rs) (r : Range) (d : Direction) {y} (hy : y ∈ rs) (hr : r.has y.key) :
    ∃ x ∈ getAll rs r 0 d, x.key = y.key := by
  cases hd : d.unique with
  | false => exact ⟨y, ((getAll_spec h r d).2 y).2 ⟨hy, hr, by simp [hd]⟩, rfl⟩
  | true =>
    cases hf : rs.find? (fun x => eq x.key y.key) with
    | none => exact absurd (List.find?_eq_none.1 hf y hy) (by simp)
    | some x =>
      have ⟨a, b, c⟩ := find?_least h hf
      have b := eq_iff.1 b
      exact ⟨x, ((getAll_spec h r d).2 x).2 ⟨a, b ▸ hr, fun _ z hz e => c z hz (by simp [e, b])⟩, b⟩

/-- `getAll` as an operation, in any reachable state. -/
theorem run_getAll {x s} (w : State.WellFormed x s) (n i r c d) :
    ∃ all, run s (.getAll n i r c d) = (s, .recs (if c = 0 then all else all.take c)) ∧
      all.Pairwise (moves d · ·) ∧ ∀ y, y ∈ all ↔ Shown ((s.store n).source i) r d y := by
  refine ⟨_, ?_, getAll_spec (source_sorted (store_wellFormed w n) i) r d⟩
  by_cases h : c = 0
  · simp [run, h]
  · simp [run, h, getAll_limit _ _ _ h]

end Idb.Data
