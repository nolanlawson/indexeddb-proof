import Idb.DataProofs.Cursors

/-! # Failed operations, key generators, and one place where the spec's own text falls short -/
namespace Idb.Data

/-- **A failed operation changes nothing**: stores, indexes, generators and the cursor are all as they were. "Failed"
is a request error (ConstraintError), an exception, or (`skipped`) a cursor call without a cursor. -/
theorem failed_changes_nothing {s op s' o} (h : run s op = (s', o))
    (f : (∃ e, o = .error e) ∨ (∃ e, o = .throws e) ∨ o = .skipped) : s' = s := by
  have sr : ∀ n x, storeResult s n x = (s', o) → s' = s := by
    intro n x h
    rcases x with _ | ⟨st, k⟩ <;> cases h
    · rfl
    · simp at f
  have mv : ∀ c k p n, s.move c k p n = (s', o) → s' = s := by
    intro c k p n h
    rw [move_eq] at h; cases h
    split at f <;> simp at f
  cases op with
  | put => exact sr _ _ h
  | openCursor => 
    rw [open_eq] at h; split at h <;> cases h <;> simp at f
  | delete | clear | get | getKey | count | getAll => cases h; first | rfl | simp at f
  | _ =>
    simp only [run] at h
    repeat' split at h
    all_goals first
      | (cases h; rfl)
      | exact mv _ _ _ _ h
      | exact sr _ _ h
      | (cases h; simp at f)

/-! ## Key generators -/

/-- Two facts about doubles that `generator_never_decreases` needs. `Float.floor` is opaque in Lean 4.37, so the second
can't be proved there, whatever one is prepared to do; the first could be, from the definition of `Float`. Both are
hypotheses of the theorem, not axioms.
* a double that is at least the double of `c` truncates to at least `c - 1` (not `c`: 2^53 + 1 is no double);
* after "minimum of value and 2^53" and "largest integer not greater than", the number is at most 2^53. -/
structure FloatFacts : Prop where
  trunc : ∀ (c : Nat) (x : Float), c ≤ maxGenerated + 1 → x ≥ Float.ofNat c → c ≤ x.toUInt64.toNat + 1
  floor : ∀ x : Float, (min x (Float.ofNat maxGenerated)).floor.toUInt64.toNat ≤ maxGenerated

theorem updateGenerator_bounds (F : FloatFacts) {c} (h : c ≤ maxGenerated + 1) (k : Key) :
    c ≤ updateGenerator c k ∧ updateGenerator c k ≤ maxGenerated + 1 := by
  cases k <;> simp only [updateGenerator] <;> try exact ⟨Nat.le_refl _, h⟩
  split
  · next g => exact ⟨F.trunc _ _ h g, Nat.succ_le_succ (F.floor _)⟩
  · exact ⟨Nat.le_refl _, h⟩

/-- A put moves the generator only by the spec's two rules. No fact about doubles is needed here. -/
theorem put_generator {s key v iks no s' k} (h : Store.put s key v iks no = some (s', k)) :
    s'.generator = match (generalizing := false) key, s.generator with
      | none, some n => some (n + 1)
      | some k', some n => some (updateGenerator n k')
      | _, none => none := by
  obtain ⟨g, is, rfl, -, m, -⟩ := put_some h
  cases key <;> cases e : s.generator <;> rw [e] at m
  · exact m.elim
  · exact m.2.2
  · exact m.2
  · obtain ⟨rfl, m⟩ := m; exact m

/-- Only a successful write can change a generator: deleting, clearing, reading, cursor steps and failed operations
never do. No fact about doubles is needed. -/
theorem generator_only_by_writes {s op} (h : ∀ k, (writes s op).isSome → (run s op).2 ≠ .key k) (n : Nat) :
    ((run s op).1.stores[n]?).map (·.generator) = (s.stores[n]?).map (·.generator) := by
  have set : ∀ m st, st.generator = (s.store m).generator →
      ((s.setStore m st).stores[n]?).map (·.generator) = (s.stores[n]?).map (·.generator) := by
    intro m st e
    rw [State.setStore, List.getElem?_set]
    split
    · next e' =>
      subst e'
      split
      · next l => simp [e, State.store, l]
      · next l => simp [Nat.not_lt.1 l]
    · rfl
  rcases run_cases s op with ⟨h', _⟩ | ⟨m, key, v, iks, no, st, k, hw, -, hr⟩ | ⟨m, r, hr⟩ | ⟨m, rfl⟩
  · rw [h']
  · exact absurd (by rw [hr]) (h k (by simp [hw]))
  · rw [hr]; exact set _ _ rfl
  · exact set m _ rfl

/-- Every generator is at most 2^53 + 1, "above the value 2^53" by as little as possible. -/
def State.GeneratorsBounded (s : State) : Prop :=
  ∀ (n : Nat) st g, s.stores[n]? = some st → st.generator = some g → g ≤ maxGenerated + 1

theorem run_generator (F : FloatFacts) {s op} (b : s.GeneratorsBounded) :
    (run s op).1.GeneratorsBounded ∧ ∀ (n : Nat) st g, s.stores[n]? = some st → st.generator = some g →
      ∃ st' g', (run s op).1.stores[n]? = some st' ∧ st'.generator = some g' ∧ g ≤ g' := by
  by_cases h : ∀ k, (writes s op).isSome → (run s op).2 ≠ .key k
  · have e := generator_only_by_writes h
    constructor
    · intro n st g h1 h2
      have := e n; rw [h1] at this
      obtain ⟨st0, h3, h4⟩ := Option.map_eq_some_iff.1 this.symm
      exact b n st0 g h3 (h4.trans h2)
    · intro n st g h1 h2
      have := e n; rw [h1] at this
      obtain ⟨st', h3, h4⟩ := Option.map_eq_some_iff.1 this
      exact ⟨st', g, h3, h4.trans h2, Nat.le_refl _⟩
  · rcases run_cases s op with ⟨h', hn⟩ | ⟨m, key, v, iks, no, st1, k, hw, hp, hr⟩ | ⟨m, r, hr⟩ | ⟨m, rfl⟩
    · rw [State.GeneratorsBounded, h']
      exact ⟨b, fun n st g h1 h2 => ⟨st, g, h1, h2, Nat.le_refl _⟩⟩
    · have pg := put_generator hp
      have step : ∀ g, s.stores[m]? = some (s.store m) → (s.store m).generator = some g →
          ∃ g', st1.generator = some g' ∧ g ≤ g' ∧ g' ≤ maxGenerated + 1 := by
        intro g h1 h2
        have hb := b m _ g h1 h2
        cases key with
        | some k' =>
          rw [h2] at pg
          exact ⟨_, pg, updateGenerator_bounds F hb k'⟩
        | none =>
          obtain ⟨_, _, _, _, m', _⟩ := put_some hp
          rw [h2] at pg m'
          exact ⟨_, pg, Nat.le_succ _, Nat.succ_le_succ m'.1⟩
      rw [hr]
      constructor
      · intro n st g h1 h2
        rcases setStore_get h1 with ⟨rfl, rfl, h3⟩ | ⟨_, h3⟩
        · cases e : (s.store n).generator with
          | none => rw [e] at pg; cases key <;> simp [pg] at h2
          | some g0 =>
            obtain ⟨g', a1, _, a3⟩ := step g0 h3 e
            rw [a1] at h2; cases h2; exact a3
        · exact b n st g h3 h2
      · intro n st g h1 h2
        by_cases e : n = m
        · subst e
          rw [← store_eq h1] at h2
          obtain ⟨g', a1, a2, _⟩ := step g (by rw [store_eq h1, h1]) h2
          have l := (List.getElem?_eq_some_iff.1 h1).1
          exact ⟨st1, g', by simp [State.setStore, l], a1, a2⟩
        · exact ⟨st, g, by simp [State.setStore, Ne.symm e, h1], h2, Nat.le_refl _⟩
    · exact absurd (fun k _ => by rw [hr]; nofun) h
    · exact absurd (fun k _ => nofun) h

/-- **The key generator never goes down**, whatever the program: "The current number for a key generator never
decreases, other than as a result of database operations being reverted". Not even on `clear()`. (Aborting a
transaction is outside this model.) Conditional on `FloatFacts`. -/
theorem generator_never_decreases (F : FloatFacts) (ops : List Op) {s} (b : s.GeneratorsBounded) {n : Nat} {st g}
    (h1 : s.stores[n]? = some st) (h2 : st.generator = some g) :
    ∃ st' g', (finish s ops).stores[n]? = some st' ∧ st'.generator = some g' ∧ g ≤ g' := by
  induction ops generalizing s st g with
  | nil => exact ⟨st, g, h1, h2, Nat.le_refl _⟩
  | cons op ops ih =>
    have ⟨b', r⟩ := run_generator F (op := op) b
    obtain ⟨st1, g1, a1, a2, a3⟩ := r n st g h1 h2
    obtain ⟨st2, g2, c1, c2, c3⟩ := ih b' a1 a2
    exact ⟨st2, g2, c1, c2, Nat.le_trans a3 c3⟩

/-! ## The spec's text when a cursor runs off the end

`advance_eq_continues` compares whole states, and there the model is not literal. "Iterate a cursor" writes the
position back only after its loop: on "If found record is not defined" it returns null first, and it undefines the
object store position only "if source is an index". So with a store as source, `position` keeps its value from before
the call. `primaryKey` returns "the cursor's current effective key", which for a store is that position. It can be read
through a reference to the cursor kept by the script. -/

/-- "Iterate a cursor" to the letter. -/
def Cursor.iterateText (c : Cursor) (rs : List Rec) (key primaryKey : Option Key) (n : Nat) : Cursor × Option Rec :=
  match c.iterate rs key primaryKey n with
  | (c', some r) => (c', some r)
  | (_, none) =>
    let opos := if c.index.isNone then c.objectStorePosition else none
    ({ c with gotValue := false, objectStorePosition := opos }, none)

/-- "Effective key", which `primaryKey` returns. -/
def Cursor.effectiveKey (c : Cursor) : Option Key := if c.index.isNone then c.position else c.objectStorePosition

/-- By the letter, on records 1, 2, 3 with the cursor at 1: after `advance(3)` the finished cursor's `primaryKey` is 1,
and after `continue()` three times it is 3. `advance(n)` is not quite `n` times `continue()`. -/
theorem text_advance_differs :
    let rs : List Rec := [1, 2, 3].map fun n => ⟨.num n, .num n, 0⟩
    let c : Cursor := { store := 0, index := none, range := {}, direction := .next, keyOnly := false,
                        position := some (.num 1), objectStorePosition := some (.num 1), gotValue := true }
    let step := fun c : Cursor => (c.iterateText rs none none 1).1
    (c.iterateText rs none none 3).2.isNone ∧ (c.iterateText rs none none 3).1.effectiveKey = some (.num 1) ∧
    ((step (step c)).iterateText rs none none 1).2.isNone ∧ (step (step (step c))).effectiveKey = some (.num 3) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Idb.Data
