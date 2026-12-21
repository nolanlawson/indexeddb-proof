import Idb.DataProofs.Order

/-! # Stores and indexes stay well formed

`Store.WellFormed x s`: here `x p` says what the store's indexes extracted from the value now stored at primary key
`p` (one `IndexKey` for each index). The model takes extraction as an input of `put`, so the invariant has to
remember it. `run_wellFormed` does that for arbitrary inputs; `wellFormed_of_extraction` then removes the memory for
programs whose inputs come from an extraction function, which is what a real browser does. -/
namespace Idb.Data

/-- `x p`: the keys this index should hold for primary key `p`. -/
structure Index.WellFormed (x : Key → List Key) (records : List (Key × Nat)) (i : Index) : Prop where
  /-- Strictly sorted by (key, primary key); strict, so no entry is there twice, multiEntry included. -/
  sorted : i.records.Pairwise (entryLt · ·)
  /-- Sound and complete: exactly the extracted keys of the records that exist. No entry dangles, none is missing. -/
  exact : ∀ k p, (k, p) ∈ i.records ↔ (∃ v, (p, v) ∈ records) ∧ k ∈ x p
  /-- A unique index has at most one entry for a key. -/
  unique : i.spec.unique → ∀ k p p', (k, p) ∈ i.records → (k, p') ∈ i.records → p = p'

/-- The keys that index number `j` should hold, given what all of a store's indexes extracted. -/
def nthKeys (iks : List IndexKey) (j : Nat) : List Key := (iks[j]?.getD .invalid).keys

structure Store.WellFormed (x : Key → List IndexKey) (s : Store) : Prop where
  sorted : s.records.Pairwise (fun a b => lt a.1 b.1)
  indexes : ∀ (j : Nat) (i : Index), s.indexes[j]? = some i → i.WellFormed (fun p => nthKeys (x p) j) s.records

/-! ## Sorted insertion -/

theorem mem_insertRecord {k v} : ∀ {l x}, x ∈ insertRecord k v l ↔ x = (k, v) ∨ x ∈ l
  | [], x => by simp [insertRecord]
  | (k', v') :: l, x => by
    simp only [insertRecord]; split
    · simp
    · simp only [List.mem_cons, mem_insertRecord (l := l)]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

theorem sorted_insertRecord {k v} : ∀ {l : List (Key × Nat)}, l.Pairwise (fun a b => lt a.1 b.1) →
    (∀ x ∈ l, x.1 ≠ k) → (insertRecord k v l).Pairwise (fun a b => lt a.1 b.1)
  | [], _, _ => by simp [insertRecord]
  | (k', v') :: l, h, n => by
    have ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp only [insertRecord]; split
    · next c =>
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, h⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact c
      · exact lt_trans c (h1 y hy)
    · next c =>
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, sorted_insertRecord h2 fun x hx => n x (.tail _ hx)⟩
      rcases mem_insertRecord.1 hy with rfl | hy
      · rcases not_lt.1 (Bool.eq_false_iff.2 c) with e | e
        · exact absurd e.symm (n _ (.head _))
        · exact e
      · exact h1 y hy

theorem mem_insertEntry {e} : ∀ {l x}, x ∈ insertEntry e l ↔ x = e ∨ x ∈ l
  | [], x => by simp [insertEntry]
  | e' :: l, x => by
    simp only [insertEntry]; split
    · simp
    · simp only [List.mem_cons, mem_insertEntry (l := l)]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

theorem sorted_insertEntry {e} : ∀ {l : List Entry}, l.Pairwise (entryLt · ·) → e ∉ l →
    (insertEntry e l).Pairwise (entryLt · ·)
  | [], _, _ => by simp [insertEntry]
  | e' :: l, h, n => by
    have ⟨h1, h2⟩ := List.pairwise_cons.1 h
    simp only [insertEntry]; split
    · next c =>
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, h⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact c
      · exact entryLt_trans c (h1 y hy)
    · next c =>
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, sorted_insertEntry h2 fun x => n (.tail _ x)⟩
      rcases mem_insertEntry.1 hy with rfl | hy
      · rcases entryLt_total y e' with e | e | e
        · exact absurd e c
        · exact absurd (e ▸ .head _) n
        · exact e
      · exact h1 y hy

theorem mem_insertEntries {p} : ∀ {ks : List Key} {es : List Entry} {e : Entry},
    e ∈ ks.foldl (fun es k => insertEntry (k, p) es) es ↔ (e.2 = p ∧ e.1 ∈ ks) ∨ e ∈ es
  | [], es, e => by simp
  | k :: ks, es, e => by
    rw [List.foldl_cons, mem_insertEntries, mem_insertEntry]
    obtain ⟨a, b⟩ := e
    simp only [Prod.mk.injEq, List.mem_cons]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | h) <;> simp [*]
    · rintro (⟨h, h' | h'⟩ | h) <;> simp [*]

theorem sorted_insertEntries {p} : ∀ {ks : List Key} {es : List Entry}, es.Pairwise (entryLt · ·) → ks.Nodup →
    (∀ k ∈ ks, (k, p) ∉ es) → (ks.foldl (fun es k => insertEntry (k, p) es) es).Pairwise (entryLt · ·)
  | [], es, h, _, _ => by simpa using h
  | k :: ks, es, h, d, n => by
    have ⟨d1, d2⟩ := List.nodup_cons.1 d
    refine sorted_insertEntries (es := insertEntry (k, p) es) (sorted_insertEntry h (n k (.head _))) d2 fun k' hk' => ?_
    rw [mem_insertEntry]
    rintro (e | e)
    · cases e; exact d1 hk'
    · exact n k' (.tail _ hk') e

/-! ## The pieces of `put` and `delete` -/

@[simp] theorem only_has {k k' : Key} : (only k).has k' = true ↔ k' = k := by
  simp only [Range.has, only, Bool.and_eq_true, Bool.or_eq_true, eq_iff, Bool.not_false, and_true]
  constructor
  · rintro ⟨h | h, h' | h'⟩
    · simp [lt_asymm h] at h'
    · exact h'.symm
    · exact h.symm
    · exact h'.symm
  · rintro rfl; simp

theorem delete_wellFormed {x} {s : Store} (h : Store.WellFormed x s) (r : Range) : (s.delete r).WellFormed x where
  sorted := h.sorted.filter _
  indexes j i hi := by
    simp only [Store.delete, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨i, hi, rfl⟩ := hi
    have w := h.indexes j i hi
    refine ⟨w.sorted.filter _, fun k p => ?_, fun u k p p' h1 h2 => ?_⟩
    · simp only [Store.delete, List.mem_filter, w.exact]
      constructor
      · rintro ⟨⟨⟨v, a⟩, b⟩, c⟩; exact ⟨⟨v, a, c⟩, b⟩
      · rintro ⟨⟨v, a, c⟩, b⟩; exact ⟨⟨⟨v, a⟩, b⟩, c⟩
    · exact w.unique u k p p' (List.mem_filter.1 h1).1 (List.mem_filter.1 h2).1

theorem storeInIndexes_get {k} : ∀ {is iks is'}, storeInIndexes is iks k = some is' → ∀ {j : Nat} {i' : Index}, is'[j]? = some i' →
    ∃ i, is[j]? = some i ∧ storeInIndex i (iks[j]?.getD .invalid) k = some i'
  | [], iks, is', h, j, i', hj => by simp [storeInIndexes] at h; subst h; simp at hj
  | i :: is, [], is', h, j, i', hj => by
    simp [storeInIndexes] at h; subst h
    exact ⟨i', hj, by simp [storeInIndex, IndexKey.keys]⟩
  | i :: is, ik :: iks, is', h, j, i', hj => by
    simp only [storeInIndexes, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    cases j with
    | zero => simp at hj; subst hj; exact ⟨i, by simp, by simpa using ha⟩
    | succ j => simpa using storeInIndexes_get hb (by simpa using hj)

/-- What a successful `put` did. -/
theorem put_some {s key v iks no s' k} (h : Store.put s key v iks no = some (s', k)) :
    ∃ g is, s' = ⟨g, insertRecord k v (s.delete (only k)).records, is⟩ ∧
      storeInIndexes (s.delete (only k)).indexes iks k = some is ∧
      (match (generalizing := false) key, s.generator with
        | none, some n => n ≤ maxGenerated ∧ k = natToKey n ∧ g = some (n + 1)
        | some k', some n => k = k' ∧ g = some (updateGenerator n k)
        | some k', none => k = k' ∧ g = none
        | none, none => False) ∧
      (no = true → ∀ x ∈ s.records, x.1 ≠ k) := by
  obtain ⟨gen, recs, idx⟩ := s
  have fin : ∀ (g : Option Nat) (k1 : Key),
      (if (no && recs.any (fun x => eq x.1 k1)) = true then none else
        (storeInIndexes ((⟨g, recs, idx⟩ : Store).delete (only k1)).indexes iks k1).bind fun is =>
          some ((⟨g, insertRecord k1 v ((⟨g, recs, idx⟩ : Store).delete (only k1)).records, is⟩ : Store), k1)) =
        some (s', k) →
      k1 = k ∧ (∃ is, s' = ⟨g, insertRecord k v ((⟨gen, recs, idx⟩ : Store).delete (only k)).records, is⟩ ∧
        storeInIndexes ((⟨gen, recs, idx⟩ : Store).delete (only k)).indexes iks k = some is) ∧
      (no = true → ∀ x ∈ recs, x.1 ≠ k) := by
    intro g k1 h
    split at h
    · contradiction
    next hno =>
    obtain ⟨is, h2, h3⟩ := Option.bind_eq_some_iff.1 h
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    refine ⟨rfl, ⟨is, rfl, h2⟩, fun hn x hx e => hno ?_⟩
    simp only [hn, Bool.true_and, List.any_eq_true]; exact ⟨x, hx, by simp [e]⟩
  cases key <;> cases gen <;> simp only [Store.put, bind, pure, Option.bind] at h
  · contradiction
  · split at h
    · contradiction
    · next e =>
      obtain ⟨rfl, ⟨is, h1, h2⟩, h3⟩ := fin _ _ h
      exact ⟨_, is, h1, h2, ⟨by omega, rfl, rfl⟩, h3⟩
  · obtain ⟨rfl, ⟨is, h1, h2⟩, h3⟩ := fin _ _ h
    exact ⟨_, is, h1, h2, ⟨rfl, rfl⟩, h3⟩
  · obtain ⟨rfl, ⟨is, h1, h2⟩, h3⟩ := fin _ _ h
    exact ⟨_, is, h1, h2, ⟨rfl, rfl⟩, h3⟩

/-- After a successful `put`, the store holds the new record and the old ones with other keys. -/
theorem put_records {s key v iks no s' k} (h : Store.put s key v iks no = some (s', k)) (p : Key) (w : Nat) :
    (p, w) ∈ s'.records ↔ (p = k ∧ w = v) ∨ (p ≠ k ∧ (p, w) ∈ s.records) := by
  obtain ⟨g, is, rfl, -⟩ := put_some h
  simp only [mem_insertRecord, Store.delete, List.mem_filter, Prod.mk.injEq, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, only_has]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact .inl h
    · exact .inr ⟨h', h⟩
  · rintro (h | ⟨h, h'⟩)
    · exact .inl h
    · exact .inr ⟨h', h⟩

/-- Remember that the value now at `k` gave the index keys `iks`. -/
def note (x : Key → List IndexKey) (k : Key) (iks : List IndexKey) : Key → List IndexKey :=
  fun p => if eq p k then iks else x p

/-- `distinct`: a multiEntry extraction gives no key twice. "Convert a value to a multiEntry key" guarantees it
("there is no item in keys equal to key"); without it the theorem is false, see `duplicate_subkeys_break_index`. -/
theorem put_wellFormed {x s key v iks no s' k} (w : Store.WellFormed x s)
    (distinct : ∀ ik ∈ iks, ik.keys.Nodup) (h : Store.put s key v iks no = some (s', k)) :
    s'.WellFormed (note x k iks) := by
  have hr := put_records h
  obtain ⟨g, is, rfl, his, -⟩ := put_some h
  have d := delete_wellFormed w (only k)
  have gone : ∀ v, (k, v) ∉ (s.delete (only k)).records := by simp [Store.delete, List.mem_filter]
  refine ⟨sorted_insertRecord d.sorted fun y hy e => gone y.2 (e ▸ hy), fun j i' hi' => ?_⟩
  obtain ⟨i, hi, hs⟩ := storeInIndexes_get his hi'
  have wi := d.indexes j i hi
  have goneI : ∀ a, (a, k) ∉ i.records := fun a ha =>
    let ⟨⟨v, hv⟩, _⟩ := (wi.exact a k).1 ha; gone v hv
  simp only [storeInIndex] at hs
  split at hs
  · contradiction
  next hu =>
  simp only [Option.some.injEq] at hs; subst hs
  have nd : (nthKeys iks j).Nodup := by
    simp only [nthKeys]
    cases e : iks[j]? with
    | none => simp [IndexKey.keys]
    | some ik => simpa using distinct ik (List.mem_of_getElem? e)
  refine ⟨sorted_insertEntries wi.sorted nd fun a _ => goneI a, fun a p => ?_, fun u a p p' h1 h2 => ?_⟩
  · rw [mem_insertEntries, wi.exact]
    simp only [mem_insertRecord, Prod.mk.injEq]
    by_cases e : p = k
    · subst e
      constructor
      · rintro (⟨_, h⟩ | ⟨⟨v, h⟩, _⟩)
        · exact ⟨⟨v, .inl ⟨rfl, rfl⟩⟩, by simpa [note, nthKeys] using h⟩
        · exact absurd h (gone v)
      · rintro ⟨_, h⟩; exact .inl ⟨rfl, by simpa [note, nthKeys] using h⟩
    · have : eq p k = false := by simpa using e
      simp [e, note, this]
  · have clash : ∀ q, a ∈ nthKeys iks j → (a, q) ∉ i.records := by
      intro q ha hq; apply hu
      exact Bool.and_eq_true_iff.2 ⟨u, List.any_eq_true.2 ⟨a, ha, List.any_eq_true.2 ⟨(a, q), hq, by simp⟩⟩⟩
    rw [mem_insertEntries] at h1 h2
    rcases h1 with ⟨h1, h1'⟩ | h1 <;> rcases h2 with ⟨h2, h2'⟩ | h2
    · exact h1.trans h2.symm
    · exact absurd h2 (clash _ h1')
    · exact absurd h1 (clash _ h2')
    · exact wi.unique u a p p' h1 h2

theorem empty_wellFormed {x} {s : Store} (h : s.records = []) (hi : ∀ i ∈ s.indexes, i.records = []) :
    s.WellFormed x := by
  refine ⟨by simp [h], fun j i hj => ?_⟩
  have := hi i (List.mem_of_getElem? hj)
  exact ⟨by simp [this], by simp [this, h], by simp [this]⟩

/-! ## Whole programs -/

/-- For each store and primary key, what the indexes extracted from the value there. -/
abbrev Extracted := Nat → Key → List IndexKey

def State.WellFormed (x : Extracted) (s : State) : Prop :=
  ∀ (n : Nat) (st : Store), s.stores[n]? = some st → st.WellFormed (x n)

/-- The store an operation writes a record to, with the value and its index keys. -/
def writes (s : State) : Op → Option (Nat × Nat × List IndexKey)
  | .put n _ v iks _ => some (n, v, iks)
  | .update v iks => s.cursor.map fun c => (c.store, v, iks)
  | _ => none

/-- What is remembered after an operation: a write that succeeded (its result is a key) replaces the memory of
that key. -/
def noteOp (x : Extracted) (s : State) (op : Op) : Extracted :=
  match writes s op, (run s op).2 with
  | some (n, _, iks), .key k => fun m => if m = n then note (x n) k iks else x m
  | _, _ => x

/-- Extraction never gives a multiEntry index the same subkey twice (see `put_wellFormed`). -/
def Op.Distinct : Op → Prop
  | .put _ _ _ iks _ | .update _ iks => ∀ ik ∈ iks, ik.keys.Nodup
  | _ => True

theorem setStore_get {s : State} {n m : Nat} {st st' : Store} (h : (s.setStore n st).stores[m]? = some st') :
    (m = n ∧ st' = st ∧ s.stores[n]? = some (s.store n)) ∨ (m ≠ n ∧ s.stores[m]? = some st') := by
  rw [State.setStore, List.getElem?_set] at h
  split at h
  · next e =>
    subst e
    split at h
    · next l => exact .inl ⟨rfl, by simpa using h.symm, by simp [State.store, l]⟩
    · contradiction
  · next e => exact .inr ⟨fun c => e c.symm, h⟩

@[simp] theorem move_stores (s : State) (c k p n) : (s.move c k p n).1.stores = s.stores := by
  simp only [State.move]; split <;> rfl

/-- Every operation either leaves the stores alone, or is a successful write, or deletes or clears. -/
theorem run_cases (s : State) (op : Op) :
    ((run s op).1.stores = s.stores ∧ ∀ x, noteOp x s op = x) ∨
    (∃ n key v iks no st k, writes s op = some (n, v, iks) ∧ (s.store n).put key v iks no = some (st, k) ∧
      run s op = (s.setStore n st, .key k)) ∨
    (∃ n r, run s op = (s.setStore n ((s.store n).delete r), .done)) ∨
    (∃ n, op = .clear n) := by
  have hput : ∀ n key v iks no, writes s op = some (n, v, iks) →
      run s op = storeResult s n ((s.store n).put key v iks no) →
      ((run s op).1.stores = s.stores ∧ ∀ x, noteOp x s op = x) ∨
      (∃ n key v iks no st k, writes s op = some (n, v, iks) ∧ (s.store n).put key v iks no = some (st, k) ∧
      run s op = (s.setStore n st, .key k)) := by
    intro n key v iks no hw hr
    cases e : (s.store n).put key v iks no with
    | none => left; constructor <;> simp [noteOp, hw, hr, e, storeResult]
    | some x => right; exact ⟨n, key, v, iks, no, x.1, x.2, hw, e, by rw [hr, e]; rfl⟩
  cases op with
  | put n key v iks no =>
    rcases hput n key v iks no rfl rfl with h | h
    · exact .inl h
    · exact .inr (.inl h)
  | delete n r => exact .inr (.inr (.inl ⟨n, r, rfl⟩))
  | clear n => exact .inr (.inr (.inr ⟨n, rfl⟩))
  | get | getKey | count | getAll => exact .inl ⟨rfl, fun _ => rfl⟩
  | openCursor n i r d ko =>
    refine .inl ⟨?_, fun _ => rfl⟩; simp only [run]; split
    · next h => simpa using congrArg (·.1.stores) h.symm
    · exact move_stores ..
  | «continue» | continuePrimaryKey | advance =>
    refine .inl ⟨?_, fun _ => rfl⟩; simp only [run]; repeat' split
    all_goals first | rfl | exact move_stores ..
  | update v iks =>
    cases hc : s.cursor with
    | none => left; simp [noteOp, writes, run, hc]
    | some c =>
      cases hg : c.gotValue <;> cases hk : c.keyOnly <;> cases ho : c.objectStorePosition with
      | none => left; simp [noteOp, writes, run, hc, hg, hk, ho]
      | some k =>
        first
        | (left; simp [noteOp, writes, run, hc, hg, hk, ho]; done)
        | rcases hput c.store (some k) v iks false (by simp [writes, hc]) (by simp [run, hc, hg, hk, ho]) with h | h
          · exact .inl h
          · exact .inr (.inl h)
  | deleteAtCursor =>
    cases hc : s.cursor with
    | none => left; simp [noteOp, writes, run, hc]
    | some c =>
      cases hg : c.gotValue <;> cases hk : c.keyOnly <;> cases ho : c.objectStorePosition with
      | none => left; simp [noteOp, writes, run, hc, hg, hk, ho]
      | some k =>
        first
        | (left; simp [noteOp, writes, run, hc, hg, hk, ho]; done)
        | exact .inr (.inr (.inl ⟨c.store, only k, by simp [run, hc, hg, hk, ho]⟩))

/-- Every operation keeps every store and index well formed. -/
theorem run_wellFormed {x s op} (w : State.WellFormed x s) (distinct : op.Distinct) :
    (run s op).1.WellFormed (noteOp x s op) := by
  rcases run_cases s op with ⟨h, h'⟩ | ⟨n, key, v, iks, no, st, k, hw, hp, hr⟩ | ⟨n, r, hr⟩ | ⟨n, rfl⟩
  · intro m st hm; rw [h'] ; exact w m st (h ▸ hm)
  · have nd : ∀ ik ∈ iks, ik.keys.Nodup := by
      cases op <;> simp only [writes, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hw
      · obtain ⟨-, -, rfl⟩ := hw; exact distinct
      · obtain ⟨-, -, -, -, rfl⟩ := hw; exact distinct
    simp only [noteOp, hw, hr]
    intro m st' (hm : (s.setStore n _).stores[m]? = _)
    rcases setStore_get hm with ⟨rfl, rfl, h⟩ | ⟨h, hm⟩
    · simpa using put_wellFormed (w _ _ h) nd hp
    · simpa [h] using w m st' hm
  · have : noteOp x s op = x := by simp only [noteOp, hr]; split <;> simp_all
    rw [this, hr]
    intro m st' (hm : (s.setStore n _).stores[m]? = _)
    rcases setStore_get hm with ⟨rfl, rfl, h⟩ | ⟨h, hm⟩
    · exact delete_wellFormed (w _ _ h) r
    · exact w m st' hm
  · intro m st' (hm : (s.setStore n _).stores[m]? = _)
    rcases setStore_get hm with ⟨rfl, rfl, h⟩ | ⟨h, hm⟩
    · exact empty_wellFormed rfl (by simp)
    · exact w m st' hm

/-- The state after a program. -/
def finish (s : State) (ops : List Op) : State := ops.foldl (fun s op => (run s op).1) s

def noteAll (x : Extracted) (s : State) : List Op → Extracted
  | [] => x
  | op :: ops => noteAll (noteOp x s op) (run s op).1 ops

/-- Stores without records, however many indexes and generators they have. -/
def State.Empty (s : State) : Prop := ∀ st ∈ s.stores, st.records = [] ∧ ∀ i ∈ st.indexes, i.records = []

theorem empty_state_wellFormed {x s} (h : State.Empty s) : s.WellFormed x := fun _ st hst =>
  have := h st (List.mem_of_getElem? hst); empty_wellFormed this.1 this.2

/-- **The invariant.** After any program at all, started from empty stores, every store and index is well formed. -/
theorem finish_wellFormed {x s ops} (w : State.WellFormed x s) (distinct : ∀ op ∈ ops, Op.Distinct op) :
    (finish s ops).WellFormed (noteAll x s ops) := by
  induction ops generalizing x s with
  | nil => exact w
  | cons op ops ih =>
    exact ih (run_wellFormed w (distinct op (.head _))) fun o h => distinct o (.tail _ h)

/-! ## The same with an extraction function instead of a memory -/

theorem valueOf_eq {s : Store} (h : s.records.Pairwise (fun a b => lt a.1 b.1)) {p v} (m : (p, v) ∈ s.records) :
    s.valueOf p = v := by
  have : s.records.find? (fun x => eq x.1 p) = some (p, v) := by
    generalize s.records = l at h m
    induction l with
    | nil => simp at m
    | cons a l ih =>
      have ⟨h1, h2⟩ := List.pairwise_cons.1 h
      rcases List.mem_cons.1 m with rfl | m
      · simp
      · have : eq a.1 p = false := by simpa using lt_ne (h1 _ m)
        simp only [List.find?_cons, this]; exact ih h2 m
  simp [Store.valueOf, this]

theorem Store.WellFormed.congr {x y s} (w : Store.WellFormed x s) (h : ∀ p v, (p, v) ∈ s.records → x p = y p) :
    s.WellFormed y := by
  refine ⟨w.sorted, fun j i hi => ?_⟩
  have wi := w.indexes j i hi
  refine ⟨wi.sorted, fun k p => ?_, wi.unique⟩
  rw [wi.exact]
  constructor <;> (rintro ⟨⟨v, hv⟩, h'⟩; refine ⟨⟨v, hv⟩, ?_⟩; have := h p v hv; simp_all)

/-- `ext n p v`: what the indexes of store `n` extract from value `v` stored at key `p`. The indexes of every store
hold exactly what `ext` gives for the values that are in the store now. -/
def State.Consistent (ext : Nat → Key → Nat → List IndexKey) (s : State) : Prop :=
  s.WellFormed fun n p => ext n p ((s.store n).valueOf p)

/-- The index keys handed to a write are the ones `ext` gives for the value and the key it is stored at. (The key may
be a generated one, so it is read from the result.) -/
def Op.Faithful (ext : Nat → Key → Nat → List IndexKey) (s : State) (op : Op) : Prop :=
  ∀ n v iks k, writes s op = some (n, v, iks) → (run s op).2 = .key k → iks = ext n k v

theorem store_eq {s : State} {n : Nat} {st : Store} (h : s.stores[n]? = some st) : s.store n = st := by
  simp [State.store, h]

theorem run_consistent {ext s op} (w : State.Consistent ext s) (distinct : op.Distinct) (f : op.Faithful ext s) :
    (run s op).1.Consistent ext := by
  have w' := run_wellFormed w distinct
  intro m st hm
  refine (w' m st hm).congr fun p v hv => ?_
  have old : s.stores[m]? = some st → ext m p ((s.store m).valueOf p) = ext m p (((run s op).1.store m).valueOf p) := by
    intro h; rw [store_eq h, store_eq hm]
  have val := valueOf_eq (w' m st hm).sorted hv
  rcases run_cases s op with ⟨h, h'⟩ | ⟨n, key, v', iks, no, st', k, hw, hp, hr⟩ | ⟨n, r, hr⟩ | ⟨n, rfl⟩
  · rw [h']; exact old (h ▸ hm)
  · have hm' : (s.setStore n st').stores[m]? = some st := by rw [hr] at hm; exact hm
    simp only [noteOp, hw, hr]
    rcases setStore_get hm' with ⟨rfl, rfl, h⟩ | ⟨h, h2⟩
    · simp only [ite_true, note]
      rw [show (s.setStore m st).store m = st from store_eq hm', val]
      rcases (put_records hp p v).1 hv with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
      · simpa using f _ _ _ _ hw (by rw [hr])
      · have : eq p k = false := by simpa using h1
        simp only [this, Bool.false_eq_true, ite_false]
        rw [valueOf_eq (w _ _ h).sorted h2]
    · rw [ite_eq_right h, store_eq hm', store_eq h2]
  · have e : noteOp (fun n p => ext n p ((s.store n).valueOf p)) s op = fun n p => ext n p ((s.store n).valueOf p) := by
      simp only [noteOp, hr]; split <;> simp_all
    have hm' : (s.setStore n ((s.store n).delete r)).stores[m]? = some st := by rw [hr] at hm; exact hm
    rw [e]
    rcases setStore_get hm' with ⟨rfl, rfl, h⟩ | ⟨h, h2⟩
    · show ext _ p _ = ext _ p _
      rw [store_eq hm, val]
      rw [valueOf_eq (w _ _ h).sorted (List.mem_filter.1 hv).1]
    · exact old h2
  · rcases setStore_get (show (s.setStore n _).stores[m]? = some st from hm) with ⟨rfl, rfl, h⟩ | ⟨h, h2⟩
    · simp at hv
    · exact old h2

/-- Every operation's index keys come from `ext`, as the program runs. -/
def FaithfulRun (ext : Nat → Key → Nat → List IndexKey) (s : State) : List Op → Prop
  | [] => True
  | op :: ops => op.Faithful ext s ∧ FaithfulRun ext (run s op).1 ops

/-- **The invariant without a memory.** For a program whose index keys come from an extraction function, started from
empty stores: at the end the index entries are exactly the pairs (k, p) where `p` is a key in the store and `k` is
extracted from the value that is there. -/
theorem finish_consistent {ext s ops} (w : State.Consistent ext s) (distinct : ∀ op ∈ ops, Op.Distinct op)
    (f : FaithfulRun ext s ops) : (finish s ops).Consistent ext := by
  induction ops generalizing s with
  | nil => exact w
  | cons op ops ih =>
    exact ih (run_consistent w (distinct op (.head _)) f.1) (fun o h => distinct o (.tail _ h)) f.2

/-- In a well-formed unique index the keys alone are strictly increasing. -/
theorem unique_index_strict {x recs i} (w : Index.WellFormed x recs i) (u : i.spec.unique) :
    i.records.Pairwise (fun a b => lt a.1 b.1) := by
  refine (List.pairwise_iff_forall_sublist.2 fun {a b} h => ?_)
  have hab := List.pairwise_iff_forall_sublist.1 w.sorted h
  have ha : a ∈ i.records := h.subset (by simp)
  have hb : b ∈ i.records := h.subset (by simp)
  rcases entryLt_iff.1 hab with h | ⟨h, h'⟩
  · exact h
  · have := w.unique u a.1 a.2 b.2 ha (by rw [h]; exact hb)
    exact absurd this (lt_ne h')

/-- `Op.Distinct` is needed. Given the same subkey twice, "store a record into an object store" puts two entries for
one key into a unique index: the check for a duplicate looks at the index before the first subkey is stored. The spec
is safe only because "convert a value to a multiEntry key" drops duplicates. -/
theorem duplicate_subkeys_break_index :
    (runAll { stores := [{ indexes := [{ spec := ⟨true, true⟩ }] }] }
      [.put 0 (some (.num 5)) 0 [.many [.num 1, .num 1]] false, .count 0 (some 0) (only (.num 1))]) =
    [.key (.num 5), .count 2] := by rfl

end Idb.Data
