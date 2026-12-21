import Idb.DataProofs.Reads

/-! # Cursors

`cursor_never_goes_back`: what a cursor returns is strictly increasing in its direction, whatever the program does to
the stores in between. `cursor_visits_all`: with no changes, it returns exactly what `getAll` lists.
`advance_eq_continues`: `advance(n)` is `n` times `continue()`. -/
namespace Idb.Data

theorem moves_irrefl (d a) : moves d a a = false := by cases d <;> simp [moves, recLt_irrefl]
theorem moves_trans {d a b c} (h : moves d a b) (k : moves d b c) : moves d a c := by
  cases d <;> simp only [moves] at *
  · exact recLt_trans h k
  · exact lt_trans h k
  · exact recLt_trans k h
  · exact lt_trans k h
/-- Every step goes strictly forward (next) or backward (prev) in (key, primary key); for the unique directions
`moves` says more, that the key itself changes. -/
theorem moves_recLt {d a b} (h : moves d a b) : if d.forward then recLt a b else recLt b a := by
  cases d <;> simp only [moves, Direction.forward, ite_true, Bool.false_eq_true, ite_false] at * <;>
    first | exact h | exact recLt_iff.2 (.inl h)

/-- `k` comes strictly before `k'` in the cursor's direction. -/
def ahead (d : Direction) (k k' : Key) : Bool := if d.forward then lt k k' else lt k' k

/-- The cursor stands at record `a`. -/
def Cursor.At (c : Cursor) (a : Rec) : Prop := c.position = some a.key ∧ c.objectStorePosition = some a.primary

/-! ## One search, over any list at all -/

/-- What "iterate a cursor" finds is a record that is there now, in range, not before the wanted key, and strictly
past the position. Nothing is assumed about the list, not even that it is sorted. -/
theorem find_spec {c : Cursor} {rs key pk r} (h : c.find rs key pk = some r) :
    r ∈ rs ∧ c.range.has r.key ∧ (∀ k, key = some k → ahead c.direction r.key k = false) ∧
    ∀ a, c.At a → moves c.direction a r := by
  obtain ⟨st, ix, rg, d, ko, pos, op, gv⟩ := c
  cases d <;> simp only [Cursor.find, Direction.forward, Direction.unique] at h
  case prevunique =>
    obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have e : r.key = t.key := by simpa using List.find?_some h2
    have h1 := List.find?_some h1
    simp only [Bool.and_eq_true] at h1
    refine ⟨List.mem_of_find?_eq_some h2, e ▸ h1.2, ?_, ?_⟩
    · rintro k rfl; simpa [ahead, Direction.forward, e] using h1.1.1.1
    · rintro a ⟨h3, h4⟩; simp only at h3 h4; subst h3 h4
      simpa [moves, e] using h1.1.2
  all_goals
    have m := List.mem_of_find?_eq_some h
    have h1 := List.find?_some h
    simp only [Bool.and_eq_true] at h1
    refine ⟨by simpa using m, h1.2, ?_, ?_⟩
    · rintro k rfl; simpa [ahead, Direction.forward] using h1.1.1.1
    · rintro a ⟨h3, h4⟩; simp only at h3 h4; subst h3 h4
      have := h1.1.2
      simp [moves, recLt_iff] at this ⊢
      first
      | exact this
      | (rcases this with h | ⟨⟨-, h⟩, h'⟩
         · exact .inl h
         · first | exact .inr ⟨h, h'⟩ | exact .inr ⟨h.symm, h'⟩)

/-- What never changes in a cursor. -/
def Cursor.Same (c c' : Cursor) : Prop :=
  c'.store = c.store ∧ c'.index = c.index ∧ c'.range = c.range ∧ c'.direction = c.direction ∧ c'.keyOnly = c.keyOnly

/-- The loop of "iterate a cursor", any number of rounds. -/
theorem iterate_spec {rs key pk} : ∀ {n} {c c' : Cursor} {o}, c.iterate rs key pk n = (c', o) →
    c.Same c' ∧ match o with
      | some r => r ∈ rs ∧ c.range.has r.key ∧ (∀ k, key = some k → ahead c.direction r.key k = false) ∧
          c'.At r ∧ c'.gotValue = true ∧ ∀ a, c.At a → moves c.direction a r
      | none => c'.gotValue = false ∨ (n = 0 ∧ c' = c)
  | 0, c, c', o, h => by cases h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩
  | n + 1, c, c', o, h => by
    simp only [Cursor.iterate] at h
    split at h
    · cases h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, .inl rfl⟩
    · next r hr =>
      have ⟨f1, f2, f3, f4⟩ := find_spec hr
      split at h
      · cases h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, f1, f2, f3, ⟨rfl, rfl⟩, rfl, f4⟩
      · have ⟨s1, s2⟩ := iterate_spec h
        refine ⟨s1, ?_⟩
        cases o with
        | none => exact .inl (s2.resolve_right fun e => absurd e.1 (by assumption))
        | some r' =>
          obtain ⟨a1, a2, a3, a4, a5, a6⟩ := s2
          exact ⟨a1, a2, a3, a4, a5, fun a ha => moves_trans (f4 a ha) (a6 r ⟨rfl, rfl⟩)⟩

/-! ## One operation -/

theorem move_eq (s : State) (c key pk n) : s.move c key pk n =
    ({ s with cursor := some (c.iterate ((s.store c.store).source c.index) key pk n).1 },
      match (c.iterate ((s.store c.store).source c.index) key pk n).2 with | some r => .cursor r | none => .none) := by
  simp only [State.move]
  rcases c.iterate ((s.store c.store).source c.index) key pk n with ⟨c', _ | r⟩ <;> rfl

theorem storeResult_cursor (s n o) : (storeResult s n o).1.cursor = s.cursor ∧ ∀ r, (storeResult s n o).2 ≠ .cursor r := by
  rcases o with _ | ⟨st, k⟩ <;> simp [storeResult, State.setStore]

def Op.IsOpen : Op → Prop | .openCursor .. => True | _ => False

/-- The key a call asks the cursor to go to. -/
def Op.target : Op → Option Key | .continue k => k | .continuePrimaryKey k _ => some k | _ => none

/-- An operation other than `openCursor` either leaves the cursor as it is and returns no cursor, or moves a cursor
that has a value. -/
theorem run_cursor_cases (s : State) (op : Op) (h : ¬ op.IsOpen) :
    ((run s op).1.cursor = s.cursor ∧ ∀ r, (run s op).2 ≠ .cursor r) ∨
    ∃ c pk n, s.cursor = some c ∧ c.gotValue = true ∧ run s op = s.move c op.target pk n := by
  cases op with
  | openCursor => exact absurd trivial h
  | put n key v iks no => exact .inl (storeResult_cursor ..)
  | delete | clear => exact .inl ⟨rfl, fun _ => nofun⟩
  | get n i r | getKey n i r => 
    refine .inl ⟨rfl, fun y => ?_⟩; simp only [run]; split <;> nofun
  | count | getAll => exact .inl ⟨rfl, fun _ => nofun⟩
  | _ =>
    cases hc : s.cursor with
    | none => left; simp [run, hc]
    | some c =>
      cases hg : c.gotValue
      · left; simp only [run, hc, hg]; split <;> simp [hc]
      · simp only [run, hc, hg, Op.target, Bool.not_true, Bool.false_eq_true, ite_false]
        repeat' split
        all_goals first
          | exact .inr ⟨c, _, _, rfl, hg, rfl⟩
          | (left; simp [hc, State.setStore]; done)
          | (left; have := storeResult_cursor s c.store; simp_all; done)

/-- **One step.** If `op` is not `openCursor` and returns the cursor at `r`, then the cursor was there and had a value;
`r` is at that moment in the store or index the cursor reads, in its range, not before the key asked for, and strictly
past the cursor's position. -/
theorem cursor_step {s op r} (h : ¬ op.IsOpen) (o : (run s op).2 = .cursor r) :
    ∃ c c', s.cursor = some c ∧ c.gotValue = true ∧ (run s op).1.cursor = some c' ∧ c.Same c' ∧ c'.At r ∧
      c'.gotValue = true ∧
      r ∈ (s.store c.store).source c.index ∧ c.range.has r.key ∧
      (∀ k, op.target = some k → ahead c.direction r.key k = false) ∧ ∀ a, c.At a → moves c.direction a r := by
  rcases run_cursor_cases s op h with ⟨_, h'⟩ | ⟨c, pk, n, hc, hg, hr⟩
  · exact absurd o (h' r)
  · rw [move_eq] at hr
    rw [hr] at o ⊢
    generalize e : c.iterate ((s.store c.store).source c.index) op.target pk n = x at o ⊢
    obtain ⟨c', o'⟩ := x
    have ⟨s1, s2⟩ := iterate_spec e
    cases o' with
    | none => simp at o
    | some r' =>
      cases o
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := s2
      exact ⟨c, c', hc, hg, rfl, s1, a4, a5, a1, a2, a3, a6⟩

/-! ## Whole programs -/

/-- The records at which a program's results show the cursor. -/
def cursorRecs (outs : List Out) : List Rec := outs.filterMap fun | .cursor r => some r | _ => none

/-- If the state has a cursor, its direction is `d`, and if it has a value, it stands at `a`. -/
def State.CursorAt (d : Direction) (a : Rec) (s : State) : Prop :=
  ∀ c, s.cursor = some c → c.direction = d ∧ (c.gotValue = true → c.At a)

theorem run_cursorAt {s op d a} (h : ¬ op.IsOpen) (i : s.CursorAt d a) :
    (∀ r, (run s op).2 = .cursor r → moves d a r ∧ (run s op).1.CursorAt d r) ∧
    ((∀ r, (run s op).2 ≠ .cursor r) → (run s op).1.CursorAt d a) := by
  constructor
  · intro r o
    obtain ⟨c, c', hc, hg, hc', same, hat, -, -, -, -, m⟩ := cursor_step h o
    have ⟨i1, i2⟩ := i c hc
    refine ⟨i1 ▸ m a (i2 hg), fun c2 h2 => ?_⟩
    rw [hc'] at h2; cases h2
    exact ⟨same.2.2.2.1.trans i1, fun _ => hat⟩
  · intro o
    rcases run_cursor_cases s op h with ⟨h', _⟩ | ⟨c, pk, n, hc, hg, hr⟩
    · intro c hc; exact i c (h' ▸ hc)
    · rw [move_eq] at hr
      rw [hr] at o ⊢
      generalize e : c.iterate ((s.store c.store).source c.index) op.target pk n = x at o ⊢
      obtain ⟨c', o'⟩ := x
      have ⟨s1, s2⟩ := iterate_spec e
      have ⟨i1, i2⟩ := i c hc
      cases o' with
      | some r' => exact absurd rfl (o r')
      | none =>
        intro c2 h2; cases h2
        refine ⟨s1.2.2.2.1.trans i1, fun g => ?_⟩
        rcases s2 with s2 | ⟨-, rfl⟩
        · simp [s2] at g
        · exact i2 g

theorem runAll_cons (s op ops) : runAll s (op :: ops) = (run s op).2 :: runAll (run s op).1 ops := rfl

theorem cursor_from {d} : ∀ {ops : List Op} {s a}, (∀ op ∈ ops, ¬ op.IsOpen) → s.CursorAt d a →
    (a :: cursorRecs (runAll s ops)).Pairwise (moves d · ·)
  | [], s, a, _, _ => by simp [runAll, cursorRecs]
  | op :: ops, s, a, h, i => by
    have ⟨h1, h2⟩ := run_cursorAt (h op (.head _)) i
    have h' : ∀ o ∈ ops, ¬ o.IsOpen := fun o ho => h o (.tail _ ho)
    rw [runAll_cons]
    by_cases o : ∃ r, (run s op).2 = .cursor r
    · obtain ⟨r, o⟩ := o
      have ⟨m, i'⟩ := h1 r o
      have ih := cursor_from h' i'
      rw [o]
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, ih⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact m
      · exact moves_trans m ((List.pairwise_cons.1 ih).1 y hy)
    · have n : ∀ r, (run s op).2 ≠ .cursor r := fun r e => o ⟨r, e⟩
      have ih := cursor_from h' (h2 n)
      have : cursorRecs ((run s op).2 :: runAll (run s op).1 ops) = cursorRecs (runAll (run s op).1 ops) := by
        simp only [cursorRecs]
        rw [List.filterMap_cons]; split
        · rfl
        · next e => split at e
                    · next r' e' => exact absurd e' (n r')
                    · cases e
      rw [this]; exact ih

theorem open_eq (s : State) (n i r d ko) : run s (.openCursor n i r d ko) =
    match Cursor.find ⟨n, i, r, d, ko, none, none, false⟩ ((s.store n).source i) none none with
    | none => ({ s with cursor := none }, .none)
    | some x => ({ s with cursor := some ⟨n, i, r, d, ko, some x.key, some x.primary, true⟩ }, .cursor x) := by
  simp only [run, State.move, Cursor.iterate]
  cases Cursor.find ⟨n, i, r, d, ko, none, none, false⟩ ((s.store n).source i) none none <;> rfl

/-- **A cursor never goes back and never repeats.** Open a cursor in any state, then run any operations except
opening another cursor: puts, deletes, clears, `update()`, cursor `delete()`, `continue`, `advance`. The records at
which the cursor shows up are strictly increasing in its direction: in (key, primary key) for `next`/`prev`, in the
key alone for the unique directions. Pairwise, so not only neighbours. The stores need not even be well formed. -/
theorem cursor_never_goes_back (s : State) (n i r d ko) {ops : List Op} (h : ∀ op ∈ ops, ¬ op.IsOpen) :
    (cursorRecs (runAll s (.openCursor n i r d ko :: ops))).Pairwise (moves d · ·) := by
  rw [runAll_cons, open_eq]
  split
  · refine (List.pairwise_cons.1 (cursor_from (a := default) h ?_)).2
    intro c hc; simp at hc
  · next x _ =>
    refine cursor_from (a := x) h ?_
    intro c hc; cases hc; exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

/-! ## A complete visit -/

theorem find?_congr_mem {α} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a (.head _), find?_congr_mem fun x hx => h x (.tail _ hx)]

theorem find?_firsts {p : Rec → Bool} (hp : ∀ a b : Rec, a.key = b.key → p a = p b) (l : List Rec) :
    (firsts l).find? p = l.find? p := by
  induction l using firsts.induct with
  | case1 => simp [firsts]
  | case2 => simp [firsts]
  | case3 r r' rs e ih =>
    have := hp r r' (eq_iff.1 e)
    simp only [firsts, e, ite_true, ih, List.find?_cons, ← this]
    cases p r <;> rfl
  | case4 r r' rs e ih => 
    have e : eq r.key r'.key = false := by simpa using e
    simp only [firsts, e, Bool.false_eq_true, ite_false, List.find?_cons, ih]

/-- The records still ahead of a cursor. -/
def Cursor.wants (c : Cursor) (x : Rec) : Bool :=
  match c.position, c.objectStorePosition with
  | some k, some p => moves c.direction ⟨k, p, 0⟩ x
  | _, _ => true

/-- On an unchanged list, a cursor finds the next one of the records `getAll` lists. -/
theorem find_getAll {c : Cursor} {rs} (hs : Sorted rs) (hk : c.index = none → ∀ x ∈ rs, x.primary = x.key)
    (hpos : (c.position = none ∧ c.objectStorePosition = none) ∨ ∃ a ∈ rs, c.At a) :
    c.find rs none none = (getAll rs c.range 0 c.direction).find? c.wants := by
  have hsp := getAll_spec hs c.range c.direction
  obtain ⟨st, ix, rg, d, ko, pos, op, gv⟩ := c
  simp only at *
  -- what the cursor tests is "wanted, and in range"
  have ok : ∀ x ∈ rs, ((match (generalizing := false) pos with
      | none => true
      | some q => (if d.forward then lt q x.key else lt x.key q) || (ix.isSome && !d.unique && eq x.key q &&
          (match (generalizing := false) op with | some o => (if d.forward then lt o x.primary else lt x.primary o) | none => false)))) =
      Cursor.wants ⟨st, ix, rg, d, ko, pos, op, gv⟩ x := by
    intro x hx
    rcases hpos with ⟨rfl, rfl⟩ | ⟨a, ha, h1, h2⟩
    · rfl
    · simp only at h1 h2; subst h1 h2
      cases ix with
      | some j =>
        rw [Bool.eq_iff_iff]
        cases d <;> simp [Cursor.wants, moves, recLt_iff, Direction.forward, Direction.unique, @eq_comm _ x.key a.key]
      | none =>
        have pa := hk rfl a ha; have px := hk rfl x hx
        rw [Bool.eq_iff_iff]
        cases d <;> simp [Cursor.wants, moves, recLt_iff, Direction.forward, pa, px] <;>
          (intro e; simp [e])
  have wk : d.unique = true → ∀ a b : Rec, a.key = b.key →
      Cursor.wants ⟨st, ix, rg, d, ko, pos, op, gv⟩ a = Cursor.wants ⟨st, ix, rg, d, ko, pos, op, gv⟩ b := by
    intro hd a b e
    cases d <;> simp only [Direction.unique, Bool.false_eq_true] at hd <;>
      simp only [Cursor.wants, moves, e]
  cases d
  case prevunique =>
    simp only [Direction.forward, Direction.unique, Bool.false_eq_true, ite_false] at ok
    simp only [Cursor.find, Direction.forward, Direction.unique, Bool.true_and, Bool.false_eq_true, ite_false, bind]
    generalize hW : Cursor.wants ⟨st, ix, rg, .prevunique, ko, pos, op, gv⟩ = W at ok wk ⊢
    refine (congrArg (fun o : Option Rec => o.bind fun t => rs.find? fun x => eq x.key t.key)
      (find?_congr_mem (q := fun x => W x && rg.has x.key) (l := rs.reverse)
        fun x hx => congrArg (· && rg.has x.key) (ok x (List.mem_reverse.1 hx)))).trans ?_
    cases hL : (getAll rs rg 0 .prevunique).find? W with
    | none =>
      cases ht : rs.reverse.find? fun x => W x && rg.has x.key with
      | none => rfl
      | some t =>
        exfalso
        have t1 := List.mem_reverse.1 (List.mem_of_find?_eq_some ht)
        have t2 := List.find?_some ht
        simp only [Bool.and_eq_true] at t2
        obtain ⟨x, hx, e⟩ := getAll_unique_complete hs rg .prevunique t1 t2.2
        have := List.find?_eq_none.1 hL x hx
        rw [wk rfl x t e] at this; exact this t2.1
    | some y =>
      have ⟨y1, y2, y3⟩ := find?_least hsp.1 hL
      have ⟨m1, m2, m3⟩ := (hsp.2 y).1 y1
      cases ht : rs.reverse.find? fun x => W x && rg.has x.key with
      | none => exact absurd (List.find?_eq_none.1 ht y (List.mem_reverse.2 m1)) (by simp [y2, m2])
      | some t =>
        have rev : rs.reverse.Pairwise (fun a b => recLt b a) := List.pairwise_reverse.2 hs
        have ⟨t1, t2, t3⟩ := find?_least (R := fun a b => recLt b a) rev ht
        simp only [Bool.and_eq_true] at t2
        have t1 := List.mem_reverse.1 t1
        -- the last wanted record has the key of the first one listed
        have e : y.key = t.key := by
          obtain ⟨z, hz, ez⟩ := getAll_unique_complete hs rg .prevunique t1 t2.2
          have a := y3 z hz (by rw [wk rfl z t ez]; exact t2.1)
          have b := t3 y (List.mem_reverse.2 m1) (by simp [y2, m2])
          rcases b with b | b
          · rw [b]
          rcases recLt_iff.1 b with b | b
          · rcases a with a | a
            · rw [← ez, a]
            · simp only [moves, ez] at a; simp [lt_asymm b] at a
          · exact b.1
        show rs.find? (fun x => eq x.key t.key) = some y
        cases hf : rs.find? fun x => eq x.key t.key with
        | none => exact absurd (List.find?_eq_none.1 hf y m1) (by simp [e])
        | some x =>
          have ⟨x1, x2, x3⟩ := find?_least hs hf
          have x2 := eq_iff.1 x2
          rcases m3 rfl x x1 (x2.trans e.symm) with h | h
          · rw [h]
          · rcases x3 y m1 (by simp [e]) with h' | h'
            · rw [h']
            · simp [recLt_asymm h] at h'
  all_goals
    simp only [Direction.forward, Direction.unique, Bool.false_eq_true, ite_false, ite_true] at ok
    simp only [Cursor.find, getAll, Direction.forward, Direction.unique, Bool.true_and, Bool.false_eq_true, ite_false,
      ite_true]
  case nextunique =>
    rw [find?_firsts (wk rfl), List.find?_filter]
    exact find?_congr_mem fun x hx => (congrArg (· && rg.has x.key) (ok x hx)).trans
      (by rw [Bool.eq_iff_iff]; simp [and_comm])
  case next =>
    rw [List.find?_filter]
    exact find?_congr_mem fun x hx => (congrArg (· && rg.has x.key) (ok x hx)).trans
      (by rw [Bool.eq_iff_iff]; simp [and_comm])
  case prev =>
    rw [← List.filter_reverse, List.find?_filter]
    exact find?_congr_mem fun x hx => (congrArg (· && rg.has x.key) (ok x (List.mem_reverse.1 hx))).trans
      (by rw [Bool.eq_iff_iff]; simp [and_comm])

/-- `continue()` on a cursor with a value, seen from the list. -/
theorem continue_eq {s c} (hc : s.cursor = some c) (hg : c.gotValue = true) :
    run s (.continue none) = match c.find ((s.store c.store).source c.index) none none with
      | none => ({ s with cursor := some { c with gotValue := false } }, .none)
      | some r => ({ s with cursor := some { c with position := some r.key, objectStorePosition := some r.primary } },
          .cursor r) := by
  obtain ⟨st, ix, rg, d, ko, pos, op, gv⟩ := c
  simp only at hg; subst hg
  simp only [run, hc, State.move, Cursor.iterate]
  cases Cursor.find ⟨st, ix, rg, d, ko, pos, op, true⟩ ((s.store st).source ix) none none <;> rfl

theorem source_none_primary (s : Store) (i : Option Nat) : i = none → ∀ x ∈ s.source i, x.primary = x.key := by
  rintro rfl x hx; exact (source_store.1 hx).1

theorem moves_antisymm {d a b} (h : moves d a b) : moves d b a = false := by
  cases k : moves d b a with
  | false => rfl
  | true => simpa [moves_irrefl] using moves_trans h k

theorem find?_rest {d a} {L1 L2 : List Rec} (h : (L1 ++ a :: L2).Pairwise (moves d · ·)) :
    (L1 ++ a :: L2).find? (moves d ⟨a.key, a.primary, 0⟩) = L2.head? := by
  have e : moves d ⟨a.key, a.primary, 0⟩ = moves d a := by cases d <;> rfl
  have ⟨_, h2, h3⟩ := List.pairwise_append.1 h
  have ⟨h4, _⟩ := List.pairwise_cons.1 h2
  have no : L1.find? (moves d a) = none := List.find?_eq_none.2 fun x hx => by
    simp [moves_antisymm (h3 x hx a (.head _))]
  rw [e, List.find?_append, no, Option.none_or, List.find?_cons, moves_irrefl]
  cases L2 with
  | nil => rfl
  | cons b L2 => simp [h4 b (.head _)]

theorem visit_rest {x s n i r d ko} (w : State.WellFormed x s) :
    ∀ (L2 L1 : List Rec) (a : Rec), getAll ((s.store n).source i) r 0 d = L1 ++ a :: L2 →
    runAll { s with cursor := some ⟨n, i, r, d, ko, some a.key, some a.primary, true⟩ }
      (List.replicate (L2.length + 1) (.continue none)) = L2.map .cursor ++ [.none] := by
  have hs := source_sorted (store_wellFormed w n) i
  have hp := getAll_spec hs r d
  intro L2
  induction L2 with
  | nil | cons b L2 ih =>
    intro L1 a e
    have ha : a ∈ (s.store n).source i := ((hp.2 a).1 (by simp [e])).1
    have f := find_getAll (c := ⟨n, i, r, d, ko, some a.key, some a.primary, true⟩) hs (source_none_primary _ i)
      (.inr ⟨a, ha, rfl, rfl⟩)
    simp only [e] at f
    have f := f.trans (find?_rest (e ▸ hp.1))
    rw [List.replicate_succ, runAll_cons, continue_eq rfl rfl]
    simp only [show ({ s with cursor := some ⟨n, i, r, d, ko, some a.key, some a.primary, true⟩ } : State).store n =
      s.store n from rfl, f, List.head?]
    first
    | rfl
    | (rw [List.map_cons, List.cons_append]
       exact congrArg _ (ih (L1 ++ [a]) b (by simp [e])))

/-- **A complete visit.** With no changes in between, opening a cursor and calling `continue()` until it is done shows
exactly the records that `getAll` lists for that range and direction, each once, and then `null`. By `getAll_spec`
those are all records in range, or for the unique directions one for every key. -/
theorem cursor_visits_all {x s} (w : State.WellFormed x s) (n i r d ko) :
    let all := getAll ((s.store n).source i) r 0 d
    runAll s (.openCursor n i r d ko :: List.replicate all.length (.continue none)) = all.map .cursor ++ [.none] := by
  intro all
  have hs := source_sorted (store_wellFormed w n) i
  have f := find_getAll (c := ⟨n, i, r, d, ko, none, none, false⟩) hs (source_none_primary _ i) (.inl ⟨rfl, rfl⟩)
  have f : _ = all.find? (fun _ => true) := f
  rw [runAll_cons, open_eq, f]
  cases e : all with
  | nil => rfl
  | cons a L => exact congrArg _ (visit_rest w L [] a e)

/-! ## `advance` -/

theorem finish_cons (s op ops) : finish s (op :: ops) = finish (run s op).1 ops := rfl

/-- Once a cursor has no value, more `continue()` calls only throw. -/
theorem finished_stays {s c} (hc : s.cursor = some c) (hg : c.gotValue = false) : ∀ n,
    finish s (List.replicate n (.continue none)) = s ∧
    ∀ o ∈ runAll s (List.replicate n (.continue none)), o = .throws "InvalidStateError"
  | 0 => ⟨rfl, by simp [runAll]⟩
  | n + 1 => by
    have e : run s (.continue none) = (s, .throws "InvalidStateError") := by simp [run, hc, hg]
    have ⟨h1, h2⟩ := finished_stays hc hg n
    rw [List.replicate_succ, finish_cons, runAll_cons, e]
    refine ⟨h1, fun o ho => ?_⟩
    rcases List.mem_cons.1 ho with rfl | ho
    · rfl
    · exact h2 o ho

/-- **`advance(n)` is `n` times `continue()`**, in any state, when nothing happens in between: the same state
afterwards, and `advance` shows the cursor at `r` exactly if the last `continue` does. `n = 0` is excluded:
`advance(0)` throws a TypeError in the spec and never gets here. -/
theorem advance_eq_continues (s : State) (n : Nat) (hn : n ≠ 0) :
    finish s (List.replicate n (.continue none)) = (run s (.advance n)).1 ∧
    ∀ r, (runAll s (List.replicate n (.continue none))).getLast? = some (.cursor r) ↔
      (run s (.advance n)).2 = .cursor r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  clear hn
  induction n generalizing s with
  | zero =>
    have : run s (.advance 1) = run s (.continue none) := by simp [run]
    simp [this, finish, runAll]
  | succ n ih =>
    rw [List.replicate_succ, finish_cons, runAll_cons]
    have last : ∀ (o : Out) (s' : State), (o :: runAll s' (List.replicate (n + 1) (.continue none))).getLast? =
        (runAll s' (List.replicate (n + 1) (.continue none))).getLast? := by
      intro o s'; rw [List.replicate_succ, runAll_cons, List.getLast?_cons_cons]
    simp only [Nat.succ_eq_add_one, last]
    cases hc : s.cursor with
    | none =>
      have e1 : run s (.continue none) = (s, .skipped) := by simp [run, hc]
      have e2 : ∀ m, run s (.advance m) = (s, .skipped) := by simp [run, hc]
      have := ih s; rw [Nat.succ_eq_add_one, e2] at this
      rw [e1, e2]; exact this
    | some c =>
      cases hg : c.gotValue with
      | false =>
        have e1 : run s (.continue none) = (s, .throws "InvalidStateError") := by simp [run, hc, hg]
        have e2 : ∀ m, run s (.advance m) = (s, .throws "InvalidStateError") := by simp [run, hc, hg]
        have := ih s; rw [Nat.succ_eq_add_one, e2] at this
        rw [e1, e2]; exact this
      | true =>
        have e2 : ∀ m, run s (.advance m) = s.move c none none m := by simp [run, hc, hg]
        rw [e2, continue_eq hc hg]
        cases hf : c.find ((s.store c.store).source c.index) none none with
        | none =>
          have ⟨h1, h2⟩ := finished_stays (s := { s with cursor := some { c with gotValue := false } }) rfl rfl (n + 1)
          simp only [State.move, Cursor.iterate, hf]
          refine ⟨h1, fun r => ⟨fun h => ?_, nofun⟩⟩
          cases h2 _ (List.mem_of_getLast? h)
        | some a =>
          have := ih { s with cursor := some { c with position := some a.key, objectStorePosition := some a.primary } }
          have e3 : run { s with cursor := some { c with position := some a.key, objectStorePosition := some a.primary } }
              (.advance (n + 1)) = s.move c none none (n + 2) := by
            simp only [run, hg, State.move]
            rw [show n + 2 = (n + 1) + 1 from rfl, Cursor.iterate.eq_2 _ _ _ _ (n + 1), hf]
            simp [State.store]
          rw [Nat.succ_eq_add_one, e3] at this
          exact this

end Idb.Data
