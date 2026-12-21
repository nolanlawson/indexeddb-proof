import Idb.JoinedProofs.World
import Idb.JoinedProofs.Replay
/-! # Part 2: the data is the completed transactions, one after another -/
namespace Idb.Tx
variable [Backend]

/-- A few more facts about one transaction. -/
structure Extra (p : Prog) (o : Opts) (x : Tx) : Prop where
  activeStarted : x.st = .active → x.cleanup = false → x.started = true
  deadBefore : o.cleanupOnlyActive = true → x.dead = true → x.st = .finished ∨ (x.before = [] ∧ x.started = true)
  roBefore : ∀ td, p.txs[x.id]? = some td → td.rw = false → x.before = []

theorem Extra.new (p o t) : Extra p o { id := t } := ⟨by simp, by simp, by simp⟩

theorem Extra.act {p o C E S S' x T L x' T' L'} (h : Extra p o x) (k : TxOk p o x T L) (a : Act p o C E S S' x T L x' T' L') :
    Extra p o x' := by
  obtain ⟨h1, h2, h3⟩ := h
  cases a with
  | same => exact ⟨h1, h2, h3⟩
  | start b a1 a2 a3 a4 a5 =>
    have hs := k.starts
    have := x.startQueued.toNat_le
    refine ⟨fun _ _ => rfl, fun hc hd => ?_, a4⟩
    rcases h2 hc hd with h | ⟨-, h⟩
    · exact .inl h
    · simp [h] at hs; omega
  | deliver r res a1 =>
    refine ⟨fun hs hc => ?_, fun hc hd => ?_, h3⟩
    rotate_left
    · rcases h2 hc hd with h | h
      · exact .inl (by simp [Tx.delivered, h])
      · exact .inr h
    cases e : x.started
    · exact absurd (List.mem_cons_self ..) ((k.notStarted e).2 r res)
    · exact e
  | cleanup =>
    simp only [Tx.cleaned]; split
    · refine ⟨fun hs _ => ?_, fun hc hd => ?_, h3⟩
      · simp only at hs; split at hs
        · rename_i hh; simp [hs] at hh
        · cases hs
      · simp only [hc, Bool.true_and]; split <;> simp_all
    · exact ⟨h1, h2, h3⟩
  | abort | landAbort => exact ⟨by simp [Tx.aborted], by simp [Tx.aborted], by simp [Tx.aborted]⟩
  | abortCommit e a1 a2 a3 a4 a5 a6 =>
    exact ⟨by simp [Tx.aborted, Tx.committed], fun _ _ => .inr ⟨rfl, h1 a1 a2⟩, by simp [Tx.aborted, Tx.committed]⟩
  | commit e' _ _ hs =>
    refine ⟨by simp [Tx.committed], fun hc hd => ?_, h3⟩
    rcases h2 hc hd with h | h
    · rcases hs with hs | hs <;> simp_all
    · exact .inr h
  | landComplete => exact ⟨h1, fun hc hd => by rcases h2 hc hd with h | h <;> simp_all, by simp⟩
  | deactivate | settle | queueStart | complete | abortEvent | execute | landNothing | place =>
    first
      | exact ⟨h1, h2, h3⟩
      | exact ⟨by simp, by simpa using h2, h3⟩
      | exact ⟨by simp_all [Tx.executed], h2, h3⟩
      | exact ⟨fun _ _ => h1 ‹_› ‹_›, h2, h3⟩
      | (constructor <;> simp_all [Tx.executed])

/-! ## Which transactions can run at the same time -/

/-- Two transactions that may run at the same time: both read-only, or with no store in common. -/
def Compat (p : Prog) (t u : Nat) : Prop :=
  ∀ a b, p.txs[t]? = some a → p.txs[u]? = some b → (a.rw = false ∧ b.rw = false) ∨ ∀ n, n ∈ a.scope → n ∉ b.scope

theorem Compat.symm {p t u} (h : Compat p t u) : Compat p u t := fun a b ha hb => by
  rcases h b a hb ha with h | h
  · exact .inl ⟨h.2, h.1⟩
  · exact .inr fun n hn hn' => h n hn' hn

/-- `t` was created before `u`. -/
def Before (I : List Nat) (t u : Nat) : Prop := t ∈ I ∧ u ∈ I ∧ I.idxOf t < I.idxOf u

/-- A transaction that has been allowed to start was compatible with every earlier one that was not over. -/
def Excl (p : Prog) (w : World) : Prop :=
  ∀ t u x y, Before w.ids t u → w.tx t = some x → w.tx u = some y → y.startQueued = true → Over x ∨ Compat p t u

theorem Over.act {p o C E S S' x T L x' T' L'} (h : Over x) (a : Act p o C E S S' x T L x' T' L') : Over x' := by
  rcases h with ⟨hf, hc⟩ | hd
  · cases a with
    | abort _ hs =>
      rcases hs with hs | hs | hs
      · simp_all
      · simp_all
      · simp_all
    | landAbort _ _ _ hs => exact absurd hf hs
    | abortCommit _ hs => simp_all
    | cleanup => left; simp [Tx.cleaned, hc, hf]
    | deliver => left; simp [Tx.delivered, hf, hc]
    | commit _ _ _ hs => rcases hs with hs | hs <;> simp_all
    | place _ _ _ hs => simp_all
    | deactivate hs => simp_all
    | landComplete _ _ hs => simp_all
    | _ => first | (left; exact ⟨hf, hc⟩) | (left; simp [hf, hc]) | (left; simp_all [Tx.executed])
  · right
    cases a <;> first | exact hd | simp [Tx.aborted, Tx.committed, Tx.executed, Tx.delivered, hd] | (simp only [Tx.cleaned]; split <;> exact hd)

theorem takeWhile_of_before {l : List Tx} (hn : (l.map (·.id)).Nodup) {x y} (hx : x ∈ l) (hy : y ∈ l)
    (h : (l.map (·.id)).idxOf x.id < (l.map (·.id)).idxOf y.id) : x ∈ l.takeWhile (·.id ≠ y.id) := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons, List.idxOf_cons] at h
    by_cases zy : z.id = y.id
    · simp [zy] at h
    rw [List.takeWhile_cons, if_pos (by simpa using zy)]
    by_cases zx : z = x
    · subst zx; exact .head _
    have hx' : x ∈ l := by simpa [zx, Ne.symm zx] using hx
    have zx' : z.id ≠ x.id := fun e => hn.1 (e ▸ List.mem_map_of_mem hx')
    have hy' : y ∈ l := by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd rfl zy
      · exact hy
    simp only [beq_iff_eq, zx', zy, ite_false] at h
    exact .tail _ (ih hn.2 hx' hy' (by omega))

theorem canStart_before {p w x y} (hn : w.ids.Nodup) (hc : canStart p w y = true) (hx : x ∈ w.txs) (hy : y ∈ w.txs)
    (h : w.ids.idxOf x.id < w.ids.idxOf y.id) : x.st = .finished ∨ Compat p x.id y.id := by
  have := List.all_eq_true.1 hc x (takeWhile_of_before hn hx hy h)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h | h
  · exact .inl h
  · right; apply Compat.symm; intro a b ha hb
    rw [ha, hb] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false,
      List.contains_iff_mem] at h
    rcases h with h | h
    · exact .inl h
    · exact .inr fun n hn hn' => by simpa using h n hn hn'

theorem before_append {I l : List Nat} {t u} (h : Before (I ++ l) t u) (hu : u ∈ I) : Before I t u := by
  obtain ⟨ht, -, hlt⟩ := h
  rw [List.idxOf_append, List.idxOf_append, if_pos hu] at hlt
  have hli := List.idxOf_lt_length_of_mem hu
  by_cases ht' : t ∈ I
  · rw [if_pos ht'] at hlt; exact ⟨ht', hu, hlt⟩
  · rw [if_neg ht'] at hlt; omega

theorem excl_step {p o w w'} (hj : JInv p o w) (hw : w' ∈ next p o w) (h : Excl p w) : Excl p w' := by
  have g := good_next hj.inv hw
  intro t u x' y' hb hx' hy' hq
  obtain ⟨l, hl⟩ := g.ids
  rw [hl] at hb
  cases hy : w.tx u with
  | none =>
    obtain ⟨-, -, h3⟩ := g.absent u hy
    rcases h3 with h3 | ⟨h3, -⟩ <;> rw [h3] at hy'
    · cases hy'
    · cases hy'; cases hq
  | some y =>
    have hu : u ∈ w.ids := by rw [← tx_id hy]; exact List.mem_map_of_mem (tx_mem hy)
    have hb := before_append hb hu
    have ht : t ∈ w.ids := hb.1
    obtain ⟨x, hx⟩ : ∃ x, w.tx t = some x := by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ht
      exact ⟨z, mem_tx hj.inv.nodup hz⟩
    obtain ⟨x1, hx1, -, ax⟩ := g.act t x hx
    obtain ⟨y1, hy1, -, ay⟩ := g.act u y hy
    cases hx1.symm.trans hx'; cases hy1.symm.trans hy'
    cases e : y.startQueued
    · have hc := (ay.queued hq).resolve_left (by simp [e])
      cases tx_id hx; cases tx_id hy
      rcases canStart_before hj.inv.nodup hc (tx_mem hx) (tx_mem hy) hb.2.2 with hf | hc
      · rcases (hj.books _ _ hx).finished hf with hd | ⟨-, hc⟩
        · exact .inl (Over.act (.inr hd) ax)
        · exact .inl (Over.act (.inl ⟨hf, hc⟩) ax)
      · exact .inr hc
    · rcases h t u x y hb hx hy e with ho | hc
      · exact .inl (ho.act ax)
      · exact .inr hc

#print axioms excl_step

/-! ## Helpers about replays, copies and segments -/

theorem replay_length {p : Prog} {S : Stores} {rs} (h : ∀ r ∈ rs, (p.reqs[r]?).isSome) :
    (replay p S rs).2.length = rs.length := by
  induction rs generalizing S with
  | nil => rfl
  | cons r rs ih =>
    simp only [replay]; split
    · rename_i hr; have := h r (.head _); simp [hr] at this
    · simp [ih fun r hr => h r (.tail _ hr)]

theorem restore_copy {S T : Stores} (l : List Nat) (h : Same T S) :
    Same (restore (l.map fun k => (k, getStore S k)) T) S := by
  unfold restore
  induction l generalizing T with
  | nil => exact h
  | cons k l ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih ((h.set k _).trans same_set_self)

/-- The requests performed by transaction `t`, with their results. -/
def seg (w : World) (t : Nat) : List (Nat × Res) := match w.tx t with | some x => x.ran | none => []

def World.ran (w : World) : List (Nat × Res) := w.ids.flatMap (seg w)
def World.ranBut (w : World) (u : Nat) : List (Nat × Res) := w.ids.flatMap fun t => if t = u then [] else seg w t

omit [Backend] in
theorem flatMap_congr' {α} {I : List Nat} {f g : Nat → List α} (h : ∀ t ∈ I, f t = g t) : I.flatMap f = I.flatMap g := by
  induction I with
  | nil => rfl
  | cons t I ih => simp [h t (.head _), ih fun t' ht' => h t' (.tail _ ht')]

omit [Backend] in
theorem flatMap_split {α} {I1 I2 : List Nat} {u : Nat} (hn : (I1 ++ u :: I2).Nodup) (f g : Nat → List α)
    (h : ∀ t, t ≠ u → f t = g t) : (I1 ++ u :: I2).flatMap f = I1.flatMap g ++ f u ++ I2.flatMap g := by
  have h1 : u ∉ I1 := fun hu => (List.nodup_append.1 hn).2.2 u hu u (.head _) rfl
  have h2 : u ∉ I2 := (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1
  have e1 : I1.flatMap f = I1.flatMap g := flatMap_congr' fun t ht => h t fun e => h1 (e ▸ ht)
  have e2 : I2.flatMap f = I2.flatMap g := flatMap_congr' fun t ht => h t fun e => h2 (e ▸ ht)
  simp [List.flatMap_append, e1, e2]

omit [Backend] in
theorem flatMap_ext_nil {α} {I l : List Nat} (f g : Nat → List α) (h : ∀ t ∈ I, f t = g t) (h' : ∀ t ∈ l, f t = []) :
    (I ++ l).flatMap f = I.flatMap g := by
  rw [List.flatMap_append, flatMap_congr' h]
  have : l.flatMap f = [] := by simp only [List.flatMap_eq_nil_iff]; exact h'
  rw [this, List.append_nil]

theorem ids_split {w : World} {u} (h : u ∈ w.ids) : ∃ I1 I2, w.ids = I1 ++ u :: I2 := List.append_of_mem h

/-- A complete event, once queued, stays queued or logged. -/
theorem Act.complete_mono {p o C E S S' x T L x' T' L'} (a : Act p o C E S S' x T L x' T' L')
    (h : Task.complete x.id ∈ T ∨ Ev.complete x.id ∈ L) : Task.complete x'.id ∈ T' ∨ Ev.complete x'.id ∈ L' := by
  rw [a.id_eq]
  cases a with
  | abort | landAbort | abortCommit => simpa [complete_abortTasks] using h
  | complete => right; exact .head _
  | queueStart | execute | landComplete => simpa using h
  | start | deliver | abortEvent => simpa using h
  | _ => exact h

/-- A transaction that has started, writes, and has not ended has its copy. -/
def Full (p : Prog) (x : Tx) (T : List Task) (L : List Ev) : Prop :=
  x.started = true → x.dead = false → Task.complete x.id ∉ T → Ev.complete x.id ∉ L →
    ∀ td, p.txs[x.id]? = some td → td.rw = true → x.before.map (·.1) = td.scope

theorem Full.act {p o C E S S' x T L x' T' L'} (h : Full p x T L) (k : TxOk p o x T L) (a : Act p o C E S S' x T L x' T' L') :
    Full p x' T' L' := by
  unfold Full at *; rw [a.id_eq]
  intro hs hd hT hL td htd hrw
  cases a with
  | start b _ _ a3 _ _ => rw [a3 td htd hrw, List.map_map]; simp [Function.comp_def]
  | abort | landAbort | abortCommit => simp [Tx.aborted, Tx.committed] at hd
  | landComplete => simp at hT
  | complete => simp at hL
  | queueStart => exact h hs hd (fun c => hT (by simp [c])) hL td htd hrw
  | deliver => exact h hs hd (fun c => hT (by simpa using c)) hL td htd hrw
  | abortEvent => exact h hs hd (fun c => hT (by simpa using c)) (fun c => hL (by simp [c])) td htd hrw
  | execute => exact h hs hd (fun c => hT (by simp [c])) hL td htd hrw
  | cleanup =>
    simp only [Tx.cleaned] at hs hd ⊢; split at hs <;> split at hd <;> simp_all
    all_goals first | exact h hs hd hT hL td htd hrw | simp_all
  | _ => first
    | exact h hs hd hT hL td htd hrw
    | (simp only [Tx.committed, Tx.delivered, Tx.executed] at hs hd ⊢; exact h hs hd hT hL td htd hrw)

/-! ## Facts about one transaction, from the invariants -/

/-- A transaction that may still be undone, and whose changes no one else can see. -/
def Live (x : Tx) (T : List Task) (L : List Ev) : Prop :=
  x.started = true ∧ ¬ Over x ∧ ((Task.complete x.id ∉ T ∧ Ev.complete x.id ∉ L) ∨ x.placed = [])

theorem Live.back {p o C E S S' x T L x' T' L'} (a : Act p o C E S S' x T L x' T' L') (h : Live x' T' L')
    (hs : x.started = true) (hp : x'.placed = [] → x.placed = []) : Live x T L := by
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨hs, fun ho => h2 (ho.act a), ?_⟩
  rcases h3 with ⟨h3, h4⟩ | h3
  · left
    refine ⟨fun c => ?_, fun c => ?_⟩ <;>
    · rcases a.complete_mono (by first | exact .inl c | exact .inr c) with c' | c'
      · exact h3 c'
      · exact h4 c'
  · exact .inr (hp h3)

/-- The requests of a transaction: their definitions belong to it and are in its scope. -/
theorem ran_kinds {p o x T L} (hS : p.Scoped) (b : Books p o x T L) {r} (hr : r ∈ x.ran.map (·.1)) :
    ∃ d td, p.reqs[r]? = some d ∧ d.tx = x.id ∧ p.txs[x.id]? = some td ∧ d.store ∈ td.scope ∧
      (td.rw = true ∨ Backend.isRead d.op = true) := by
  have hp : r ∈ x.placed := by
    cases hd : x.dead
    · rw [b.live hd]; exact List.mem_append_left _ hr
    · simp [(b.dead hd).1] at hr
  obtain ⟨d, td, h1, h2, h3, h4⟩ := b.kinds r hp
  exact ⟨d, td, h1, h2, h3, hS d (List.mem_of_getElem? h1) td (h2 ▸ h3), h4⟩

theorem journal_scope {p o x T L} (hS : p.Scoped) (b : Books p o x T L) {c} (hc : c ∈ x.journal) :
    ∃ td, p.txs[x.id]? = some td ∧ td.rw = true ∧ c.1 ∈ td.scope := by
  obtain ⟨r, hr, d, td, h1, h2, h3, h4⟩ := b.journal c hc
  obtain ⟨d', td', h1', h2', h3', -⟩ := b.kinds r hr
  cases h1.symm.trans h1'
  exact ⟨td, h2, h3, h4 ▸ hS d (List.mem_of_getElem? h1) td (h2' ▸ h2)⟩

theorem before_scope {p o x T L} (k : TxOk p o x T L) (e : Extra p o x) {c} (hc : c ∈ x.before) :
    ∃ td, p.txs[x.id]? = some td ∧ td.rw = true ∧ c.1 ∈ td.scope := by
  rcases k.before with h | ⟨td, h1, h2⟩
  · simp [h] at hc
  · refine ⟨td, h1, ?_, h2 ▸ List.mem_map_of_mem hc⟩
    cases hw : td.rw
    · simp [e.roBefore td h1 hw] at hc
    · rfl

/-- Undoing only touches the stores a transaction may write. -/
theorem undone_other {p o x T L} (hS : p.Scoped) (b : Books p o x T L) (k : TxOk p o x T L) (e : Extra p o x) {S n}
    (h : ∀ td, p.txs[x.id]? = some td → td.rw = true → n ∉ td.scope) : getStore (undone o x S) n = getStore S n := by
  unfold undone; split
  · exact undo_other fun c hc e' => by
      obtain ⟨td, h1, h2, h3⟩ := journal_scope hS b hc
      exact h td h1 h2 (e' ▸ h3)
  · exact restore_other fun c hc e' => by
      obtain ⟨td, h1, h2, h3⟩ := before_scope k e hc
      exact h td h1 h2 (e' ▸ h3)

theorem undone_congr {o x S S' n} (h : getStore S n = getStore S' n) (h' : hasStore S n ↔ hasStore S' n) :
    getStore (undone o x S) n = getStore (undone o x S') n := by
  unfold undone; split
  · exact undo_congr h h'
  · exact restore_congr h h'

theorem undone_hasStore {o x S n} : hasStore (undone o x S) n ↔ hasStore S n := by
  unfold undone; split
  · exact undo_hasStore
  · exact restore_hasStore

theorem undone_nil {o x S} (hj : x.journal = []) (hb : x.before = []) : undone o x S = S := by
  unfold undone; split
  · simp [hj, undo]
  · simp [hb, restore]

/-- Aborting a transaction whose complete event is queued: it never performed anything. -/
theorem abort_complete {p o C E S S' x T L x' T' L'} (a : Act p o C E S S' x T L x' T' L') (k : TxOk p o x T L)
    (b : Books p o x T L) (hd : x.dead = false) (hd' : x'.dead = true) (hc : Task.complete x.id ∈ T ∨ Ev.complete x.id ∈ L) :
    x.placed = [] := by
  rcases b.completed hc with ⟨-, hs⟩ | ⟨h, -⟩
  · obtain ⟨h1, h2, -⟩ := k.completed hc
    exfalso
    cases a with
    | abort _ hp =>
      rcases hp with hp | hp | ⟨hp, -, q, hq, hr⟩
      · rcases hs with h | h <;> simp_all
      · rcases hs with h | h <;> simp_all
      · have := h2 q hq; simp_all
    | landAbort _ _ hdm => simp [h1] at hdm
    | abortCommit _ hp => rcases hs with h | h <;> simp_all
    | cleanup => simp only [Tx.cleaned] at hd'; split at hd' <;> simp_all
    | _ => simp_all [Tx.committed, Tx.executed, Tx.delivered]
  · exact h

/-- Undoing clears what it needs only when the transaction completes or aborts. -/
theorem Act.clears {p o C E S S' x T L x' T' L'} (a : Act p o C E S S' x T L x' T' L') (k : TxOk p o x T L)
    (b : Books p o x T L) (hj : x'.journal = []) (hb : x'.before = []) :
    (x'.journal = x.journal ∧ x'.before = x.before) ∨ Task.complete x.id ∈ T' ∨ x'.dead = true := by
  cases a with
  | start bf =>
    left
    have hs := k.starts
    have := x.startQueued.toNat_le
    cases e : x.started
    · exact ⟨hj.trans (b.new e).2.symm, hb.trans (k.notStarted e).1.symm⟩
    · simp [e] at hs; omega
  | landComplete => right; left; simp
  | abort | landAbort | abortCommit => right; right; simp [Tx.aborted, Tx.committed]
  | execute r res j =>
    left; simp only [Tx.executed, List.append_eq_nil_iff] at hj ⊢; simp [hj.1]
  | cleanup => left; simp only [Tx.cleaned]; split <;> exact ⟨rfl, rfl⟩
  | _ => left; exact ⟨rfl, rfl⟩

theorem undone_eq {o x y S} (hj : y.journal = x.journal) (hb : y.before = x.before) : undone o y S = undone o x S := by
  simp [undone, hj, hb]

theorem tx_ids {w : World} {t x} (h : w.tx t = some x) : t ∈ w.ids := by
  rw [← tx_id h]; exact List.mem_map_of_mem (tx_mem h)

theorem seg_some {w : World} {t x} (h : w.tx t = some x) : seg w t = x.ran := by simp [seg, h]

theorem ranBut_nil {w : World} {t} (h : seg w t = []) : w.ranBut t = w.ran :=
  flatMap_congr' fun t' _ => by split <;> simp_all

theorem ran_nil {p o x T L} (b : Books p o x T L) (h : x.placed = []) : x.ran = [] := by
  cases hd : x.dead
  · have := b.live hd; rw [h] at this; simpa using (List.append_eq_nil_iff.1 this.symm).1
  · exact (b.dead hd).1

/-- The segments of a step where only the transactions in `I` change. -/
theorem ran_congr {w w' : World} {l} (hn : w'.ids.Nodup) (hl : w'.ids = w.ids ++ l) (h : ∀ t ∈ w.ids, seg w' t = seg w t)
    (h' : ∀ t, t ∉ w.ids → seg w' t = []) : w'.ran = w.ran ∧ ∀ u, w'.ranBut u = w.ranBut u := by
  rw [hl] at hn
  have hl' : ∀ t ∈ l, t ∉ w.ids := fun t ht hm => (List.nodup_append.1 hn).2.2 t hm t ht rfl
  refine ⟨?_, fun u => ?_⟩
  · unfold World.ran; rw [hl]
    exact flatMap_ext_nil _ _ h fun t ht => h' t (hl' t ht)
  · unfold World.ranBut; rw [hl]
    refine flatMap_ext_nil _ _ (fun t ht => by rw [h t ht]) fun t ht => ?_
    split
    · rfl
    · exact h' t (hl' t ht)

structure DInv (p : Prog) (o : Opts) (S0 : Stores) (w : World) : Prop where
  j : JInv p o w
  extra : ∀ t x, w.tx t = some x → Extra p o x
  full : ∀ t x, w.tx t = some x → Full p x (w.tasksOf t) (w.endingsOf t)
  excl : Excl p w
  same : Same w.stores (replay p S0 (w.ran.map (·.1))).1
  res : (replay p S0 (w.ran.map (·.1))).2 = w.ran
  own : ∀ t x a n, w.tx t = some x → Live x (w.tasksOf t) (w.endingsOf t) → p.txs[t]? = some a → a.rw = true →
    n ∈ a.scope → getStore (undone o x w.stores) n = getStore (replay p S0 ((w.ranBut t).map (·.1))).1 n

/-- The part of `DInv` about the data. -/
def Data3 (p : Prog) (o : Opts) (S0 : Stores) (w : World) : Prop :=
  Same w.stores (replay p S0 (w.ran.map (·.1))).1 ∧ (replay p S0 (w.ran.map (·.1))).2 = w.ran ∧
  ∀ t x a n, w.tx t = some x → Live x (w.tasksOf t) (w.endingsOf t) → p.txs[t]? = some a → a.rw = true →
    n ∈ a.scope → getStore (undone o x w.stores) n = getStore (replay p S0 ((w.ranBut t).map (·.1))).1 n

theorem tx_of_ids {w : World} (hn : w.ids.Nodup) {t} (h : t ∈ w.ids) : ∃ x, w.tx t = some x := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨x, mem_tx hn hx⟩

theorem calm_case {p o S0 w w'} (h : DInv p o S0 w) (g : Good p o w w') (hs : w'.stores = w.stores)
    (hold : ∀ t x, w.tx t = some x → ∃ x', w'.tx t = some x' ∧ Calm p w x x')
    (hnew : ∀ t, w.tx t = none → w'.tx t = none ∨ w'.tx t = some { id := t }) : Data3 p o S0 w' := by
  obtain ⟨l, hl⟩ := g.ids
  have hseg : ∀ t ∈ w.ids, seg w' t = seg w t := fun t ht => by
    obtain ⟨x, hx⟩ := tx_of_ids h.j.inv.nodup ht
    obtain ⟨x', hx', c⟩ := hold t x hx
    rw [seg_some hx, seg_some hx', c.1]
  have hseg' : ∀ t, t ∉ w.ids → seg w' t = [] := fun t ht => by
    cases hx : w.tx t with
    | some x => exact absurd (tx_ids hx) ht
    | none => rcases hnew t hx with e | e <;> simp [seg, e]
  obtain ⟨hr, hrb⟩ := ran_congr g.nodup hl hseg hseg'
  refine ⟨by rw [hs, hr]; exact h.same, by rw [hr]; exact h.res, fun t x' a n hx' hlv ha hrw hn => ?_⟩
  rw [hs, hrb t]
  cases hx : w.tx t with
  | none =>
    rcases hnew t hx with e | e <;> rw [e] at hx' <;> cases hx'
    exact absurd hlv.1 (by simp)
  | some x =>
    obtain ⟨x2, hx2, c⟩ := hold t x hx
    cases hx2.symm.trans hx'
    obtain ⟨x3, hx3, -, ax⟩ := g.act t x hx
    cases hx3.symm.trans hx'
    obtain ⟨c1, c2, c3, c4⟩ := c
    have k := h.j.inv.tx t x hx
    have b := h.j.books t x hx
    have same_case : x'.journal = x.journal → x'.before = x.before → x'.started = x.started →
        getStore (undone o x' w.stores) n = getStore (replay p S0 ((w.ranBut t).map (·.1))).1 n := fun e1 e2 e3 => by
      rw [undone_eq e1 e2]
      exact h.own t x a n hx (hlv.back ax (e3 ▸ hlv.1) (by rw [c3]; exact id)) ha hrw hn
    rcases c4 with ⟨e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · exact same_case e1 e2 e3
    · have hran := (b.new e0).1
      have hj0 := (b.new e0).2
      rw [ranBut_nil (by rw [seg_some hx, hran]), ← (h.same n).1]
      unfold undone; split
      · simp [e2, hj0, undo]
      · rw [e3]; cases tx_id hx; simp only [snapshot, ha, hrw, ite_true]; exact (restore_copy a.scope Same.rfl n).1
    · have direct : x.placed = [] →
          getStore (undone o x' w.stores) n = getStore (replay p S0 ((w.ranBut t).map (·.1))).1 n := fun hpl => by
        rw [ranBut_nil (by rw [seg_some hx, ran_nil b hpl]), undone_nil e1 e2]; exact (h.same n).1
      rcases hlv.2.2 with ⟨hT, -⟩ | hpl
      · rcases ax.clears k b e1 e2 with ⟨f1, f2⟩ | hc | hd
        · exact same_case f1 f2 e3
        · rw [ax.id_eq, tx_id hx] at hT; rw [tx_id hx] at hc; exact absurd hc hT
        · exact absurd (Or.inr hd) hlv.2.1
      · exact direct (c3 ▸ hpl)

/-- A step that changes no stores and no segments, and only undo-relevant nothing. -/
theorem quiet_case {p o S0 w w'} (h : DInv p o S0 w) (g : Good p o w w') (hs : w'.stores = w.stores)
    (hseg : ∀ t, seg w' t = seg w t)
    (hx : ∀ t x', w'.tx t = some x' → ∃ x, w.tx t = some x ∧ x'.journal = x.journal ∧ x'.before = x.before ∧
      x'.started = x.started ∧ (x'.placed = [] → x.placed = [])) : Data3 p o S0 w' := by
  obtain ⟨l, hl⟩ := g.ids
  have hseg' : ∀ t, t ∉ w.ids → seg w' t = [] := fun t ht => by
    rw [hseg]; cases hx : w.tx t with
    | some x => exact absurd (tx_ids hx) ht
    | none => simp [seg, hx]
  obtain ⟨hr, hrb⟩ := ran_congr g.nodup hl (fun t _ => hseg t) hseg'
  refine ⟨by rw [hs, hr]; exact h.same, by rw [hr]; exact h.res, fun t x' a n hx' hlv ha hrw hn => ?_⟩
  rw [hs, hrb t]
  obtain ⟨x, hx0, e1, e2, e3, e4⟩ := hx t x' hx'
  obtain ⟨x3, hx3, -, ax⟩ := g.act t x hx0
  cases hx3.symm.trans hx'
  rw [undone_eq e1 e2]
  exact h.own t x a n hx0 (hlv.back ax (e3 ▸ hlv.1) e4) ha hrw hn

theorem place_case {p o S0 w w'} (h : DInv p o S0 w) (g : Good p o w w') {r} {d : ReqDef} {x} (hx : w.tx d.tx = some x)
    (hs : w'.stores = w.stores)
    (hv : ∀ t, w'.tx t = if t = d.tx then some { x with reqs := x.reqs ++ [{ id := r }], placed := x.placed ++ [r] } else w.tx t) :
    Data3 p o S0 w' := by
  refine quiet_case h g hs (fun t => ?_) fun t x' hx' => ?_
  · unfold seg; rw [hv]
    by_cases e : t = d.tx
    · subst e; simp [hx]
    · simp only [e, ite_false]
  · rw [hv] at hx'; split at hx'
    · rename_i e; subst e; cases hx'; exact ⟨x, hx, rfl, rfl, rfl, by simp⟩
    · exact ⟨x', hx', rfl, rfl, rfl, id⟩

/-! ## Exclusivity, used -/

theorem before_of_split {I1 I2 : List Nat} {u v} (hn : (I1 ++ u :: I2).Nodup) (hv : v ∈ I2) :
    Before (I1 ++ u :: I2) u v := by
  have h1 : u ∉ I1 := fun hu => (List.nodup_append.1 hn).2.2 u hu u (.head _) rfl
  have h2 : v ∉ I1 := fun hv' => (List.nodup_append.1 hn).2.2 v hv' v (.tail _ hv) rfl
  have h3 : u ≠ v := fun e => (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 (e ▸ hv)
  refine ⟨by simp, by simp [hv], ?_⟩
  rw [List.idxOf_append, List.idxOf_append, if_neg h1, if_neg h2, List.idxOf_cons, List.idxOf_cons]
  simp [h3]

theorem before_total {I : List Nat} {t u} (ht : t ∈ I) (hu : u ∈ I) (h : t ≠ u) : Before I t u ∨ Before I u t := by
  have e1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ht)
  have e2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hu)
  rcases Nat.lt_or_ge (I.idxOf t) (I.idxOf u) with c | c
  · exact .inl ⟨ht, hu, c⟩
  · rcases Nat.lt_or_ge (I.idxOf u) (I.idxOf t) with c' | c'
    · exact .inr ⟨hu, ht, c'⟩
    · have : I.idxOf t = I.idxOf u := by omega
      exact absurd (e1.symm.trans (by simp only [this]; exact e2)) h

theorem started_queued {p o x T L} (k : TxOk p o x T L) (h : x.started = true) : x.startQueued = true := by
  have := k.starts; cases e : x.startQueued <;> simp_all

/-- Two transactions that may both still be undone can run together. -/
theorem DInv.compat {p o S0 w} (h : DInv p o S0 w) {t u x y} (hx : w.tx t = some x) (hy : w.tx u = some y) (htu : t ≠ u)
    (hxs : x.started = true) (hys : y.started = true) (hxo : ¬ Over x) (hyo : ¬ Over y) : Compat p t u := by
  rcases before_total (tx_ids hx) (tx_ids hy) htu with hb | hb
  · exact (h.excl t u x y hb hx hy (started_queued (h.j.inv.tx u y hy) hys)).resolve_left hxo
  · exact ((h.excl u t y x hb hy hx (started_queued (h.j.inv.tx t x hx) hxs)).resolve_left hyo).symm

theorem ran_started {p o x T L} (b : Books p o x T L) {r} (hr : r ∈ x.ran.map (·.1)) : x.started = true := by
  cases e : x.started
  · simp [(b.new e).1] at hr
  · rfl

theorem seg_tx {w : World} {t r} (hr : r ∈ (seg w t).map (·.1)) : ∃ x, w.tx t = some x ∧ r ∈ x.ran.map (·.1) := by
  unfold seg at hr; split at hr
  · rename_i x hx; exact ⟨x, hx, hr⟩
  · cases hr

theorem ran_defined {p o S0 w} (hS : p.Scoped) (h : DInv p o S0 w) {I : List Nat} (f : Nat → List (Nat × Res))
    (hf : ∀ t, f t = [] ∨ f t = seg w t) : ∀ r ∈ (I.flatMap f).map (·.1), (p.reqs[r]?).isSome := by
  intro r hr
  simp only [List.map_flatMap, List.mem_flatMap] at hr
  obtain ⟨t, -, hr⟩ := hr
  rcases hf t with e | e <;> rw [e] at hr
  · cases hr
  · obtain ⟨x, hx, hr⟩ := seg_tx hr
    obtain ⟨d, -, h1, -⟩ := ran_kinds hS (h.j.books t x hx) hr
    simp [h1]

/-! ## A request is performed -/

theorem executed_stores {w : World} {x r d s' res} (hP : Backend.perform d.store d.op (getStore w.stores d.store) = (s', res)) :
    (executedWorld w x r d).stores = setStore w.stores d.store s' := by
  unfold executedWorld; rw [hP]; rfl

theorem executed_tx' {w : World} {x r d s' res t} (hx : w.tx x.id = some x)
    (hP : Backend.perform d.store d.op (getStore w.stores d.store) = (s', res)) :
    (executedWorld w x r d).tx t = if t = x.id then
      some (x.executed r res (if Backend.isRead d.op then [] else [(d.store, Backend.diff (getStore w.stores d.store) s')]))
      else w.tx t := by
  rw [executed_tx hx, hP]

theorem executed_ids {w : World} {x r d} : (executedWorld w x r d).ids = w.ids := by
  unfold executedWorld; exact ids_setTx (w := { w with stores := _ }) (fun _ => rfl)

theorem execute_case {Ok} (L : Laws Ok) {p o S0 w w'} (hS : p.Scoped) (h0 : o.undoLog = true → ∀ n, Ok n (getStore S0 n))
    (h : DInv p o S0 w) (g : Good p o w w') {y q d} (hy : w.tx y.id = some y) (hys : y.started = true)
    (hfin : y.st ≠ .finished) (hq : q ∈ y.reqs)
    (hres : q.result = none) (hd : p.reqs[q.id]? = some d) (he : w' = executedWorld w y q.id d) : Data3 p o S0 w' := by
  subst he
  have k := h.j.inv.tx _ _ hy
  have b := h.j.books _ _ hy
  obtain ⟨⟨s', res⟩, hP⟩ : ∃ P, Backend.perform d.store d.op (getStore w.stores d.store) = P := ⟨_, rfl⟩
  have hstores := executed_stores (x := y) (r := q.id) hP
  have htx := fun t => executed_tx' (r := q.id) (t := t) hy hP
  have hids : (executedWorld w y q.id d).ids = w.ids := executed_ids
  have hwait : q.id ∈ y.waiting := List.mem_map_of_mem (List.mem_filter.2 ⟨hq, by simp [hres]⟩)
  have hdead : y.dead = false := by
    cases e : y.dead
    · rfl
    · simp [(b.dead e).2.2.1] at hwait
  have hyo : ¬ Over y := by
    rintro (⟨hf, -⟩ | hd')
    · exact hfin hf
    · simp [hdead] at hd'
  have hcomp : Task.complete y.id ∉ w.tasksOf y.id ∧ Ev.complete y.id ∉ w.endingsOf y.id := by
    constructor <;> intro c
    · have := (k.completed (.inl c)).2.1 q hq; simp [hres] at this
    · have := (k.completed (.inr c)).2.1 q hq; simp [hres] at this
  have hlive : Live y (w.tasksOf y.id) (w.endingsOf y.id) := ⟨hys, hyo, .inl hcomp⟩
  -- the request and its transaction
  obtain ⟨d0, yd, h1, h2, h3⟩ := k.known q hq
  cases hd.symm.trans h1
  have hm : d.store ∈ yd.scope := hS d (List.mem_of_getElem? hd) yd (h2 ▸ h3)
  have hkind : yd.rw = true ∨ Backend.isRead d.op = true := by
    obtain ⟨d1, td1, e1, -, e3, e4⟩ := b.kinds q.id (b.reqs.subset (List.mem_map_of_mem hq))
    cases hd.symm.trans e1; cases h3.symm.trans e3; exact e4
  -- segments
  obtain ⟨I1, I2, hI⟩ := ids_split (tx_ids hy)
  have hnd : (I1 ++ y.id :: I2).Nodup := hI ▸ h.j.inv.nodup
  have hsegu : seg (executedWorld w y q.id d) y.id = y.ran ++ [(q.id, res)] := by
    simp [seg, htx, Tx.executed]
  have hsego : ∀ t, t ≠ y.id → seg (executedWorld w y q.id d) t = seg w t := fun t ht => by
    simp only [seg, htx, ht, ite_false]
  have hran : w.ran = I1.flatMap (seg w) ++ y.ran ++ I2.flatMap (seg w) := by
    unfold World.ran; rw [hI, flatMap_split hnd (seg w) (seg w) (fun _ _ => rfl), seg_some hy]
  have hran' : (executedWorld w y q.id d).ran = I1.flatMap (seg w) ++ (y.ran ++ [(q.id, res)]) ++ I2.flatMap (seg w) := by
    unfold World.ran; rw [hids, hI, flatMap_split hnd _ (seg w) hsego, hsegu]
  -- the later transactions do not see the request
  have hB : ∀ r ∈ (I2.flatMap (seg w)).map (·.1), ∃ d' zd, p.reqs[r]? = some d' ∧ p.txs[d'.tx]? = some zd ∧
      d'.store ∈ zd.scope ∧ (zd.rw = true ∨ Backend.isRead d'.op = true) ∧ Compat p y.id d'.tx := by
    intro r hr
    simp only [List.map_flatMap, List.mem_flatMap] at hr
    obtain ⟨v, hv, hr⟩ := hr
    obtain ⟨z, hz, hr⟩ := seg_tx hr
    have bz := h.j.books v z hz
    obtain ⟨d', zd, e1, e2, e3, e4, e5⟩ := ran_kinds hS bz hr
    rw [tx_id hz] at e2 e3
    refine ⟨d', zd, e1, e2 ▸ e3, e4, e5, ?_⟩
    rw [e2]
    have hb : Before w.ids y.id v := by rw [hI]; exact before_of_split hnd hv
    exact (h.excl _ _ y z hb hy hz (started_queued (h.j.inv.tx v z hz) (ran_started bz hr))).resolve_left hyo
  have hapart : Apart p d ((I2.flatMap (seg w)).map (·.1)) := by
    by_cases hr : Backend.isRead d.op = true
    · refine .inr ⟨hr, fun r hr' d' hd' e => ?_⟩
      obtain ⟨d'', zd, e1, e2, e3, e4, e5⟩ := hB r hr'
      cases hd'.symm.trans e1
      rcases e5 yd zd h3 e2 with ⟨-, hz⟩ | hz
      · rcases e4 with e4 | e4
        · simp [hz] at e4
        · exact e4
      · exact absurd (e ▸ e3) (hz _ hm)
    · have hw : yd.rw = true := hkind.resolve_right hr
      refine .inl fun r hr' d' hd' e => ?_
      obtain ⟨d'', zd, e1, e2, e3, -, e5⟩ := hB r hr'
      cases hd'.symm.trans e1
      rcases e5 yd zd h3 e2 with ⟨hz, -⟩ | hz
      · simp [hz] at hw
      · exact hz _ hm (e ▸ e3)
  -- the data before and after
  have hA := replay_insert L (S := S0) (A := (I1.flatMap (seg w) ++ y.ran).map (·.1)) hd hapart
  have hsame := h.same
  have hres0 := h.res
  rw [hran] at hsame hres0
  simp only [List.map_append, List.append_assoc] at hA hsame hres0
  have hold : getStore (replay p S0 ((I1.flatMap (seg w)).map (·.1) ++ (y.ran.map (·.1) ++ (I2.flatMap (seg w)).map (·.1)))).1 d.store =
      getStore w.stores d.store := (hsame d.store).1.symm
  rw [hold, hP] at hA
  have hAseg : ∀ r ∈ (I1.flatMap (seg w) ++ y.ran).map (·.1), (p.reqs[r]?).isSome := by
    intro r hr
    simp only [List.map_append, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ran_defined hS h (seg w) (fun _ => .inr rfl) r hr
    · obtain ⟨d', -, e1, -⟩ := ran_kinds hS b hr; simp [e1]
  have hlen := replay_length (S := S0) hAseg
  -- the results
  have hres1 : (replay p S0 ((I1.flatMap (seg w) ++ y.ran).map (·.1))).2 = I1.flatMap (seg w) ++ y.ran ∧
      (replay p (replay p S0 ((I1.flatMap (seg w) ++ y.ran).map (·.1))).1 ((I2.flatMap (seg w)).map (·.1))).2 =
        I2.flatMap (seg w) := by
    have e := hres0
    have e2 : ((I1.flatMap (seg w)).map (·.1) ++ (y.ran.map (·.1) ++ (I2.flatMap (seg w)).map (·.1))) =
        (I1.flatMap (seg w) ++ y.ran).map (·.1) ++ (I2.flatMap (seg w)).map (·.1) := by simp
    rw [e2, replay_append] at e
    simp only at e
    rw [show I1.flatMap (seg w) ++ (y.ran ++ I2.flatMap (seg w)) = (I1.flatMap (seg w) ++ y.ran) ++ I2.flatMap (seg w) by simp] at e
    exact List.append_inj e (by rw [hlen]; simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [hstores, hran']
    have := (hsame.set d.store s').trans hA.1
    simpa using this
  · rw [hran']
    have := hA.2
    simp only [List.map_append] at hres1
    rw [hres1.1, hres1.2] at this
    simpa using this
  · intro t x' a n hx' hlv ha hrw hn
    rw [hstores]
    by_cases htu : t = y.id
    · subst htu
      rw [htx, if_pos rfl] at hx'
      cases hx'
      have hrb : (executedWorld w y q.id d).ranBut y.id = w.ranBut y.id := by
        unfold World.ranBut; rw [hids]
        exact flatMap_congr' fun t' _ => by
          split
          · rfl
          · rename_i e; rw [hsego t' e]
      rw [hrb, ← h.own y.id y a n hy hlive ha hrw hn]
      unfold undone; split
      · rename_i hu
        have hok : Ok d.store (getStore w.stores d.store) := by
          rw [(h.same d.store).1]; exact replay_ok L (h0 (by simpa using hu)) _
        simp only [Tx.executed]
        by_cases hr : Backend.isRead d.op = true
        · have : s' = getStore w.stores d.store := by
            have := L.read (n := d.store) (s := getStore w.stores d.store) hr; rw [hP] at this; exact this
          rw [if_pos hr, List.nil_append, this]
          exact (Same.undo same_set_self _ n).1
        · rw [if_neg hr]
          have := undo_step L (S := w.stores) (m := d.store) (op := d.op) (j := y.journal) hok
          simp only [hP] at this
          exact (this n).1
      · simp only [Tx.executed]
        refine restore_mem ?_ hasStore_setStore
        rw [h.full _ _ hy hys hdead hcomp.1 hcomp.2 a ha hrw]; exact hn
    · rw [htx, if_neg htu] at hx'
      obtain ⟨x3, hx3, -, ax⟩ := g.act t x' hx'
      rw [htx, if_neg htu] at hx3
      cases hx3.symm.trans hx'
      have hlv0 := hlv.back ax hlv.1 id
      have hc := h.compat hx' hy htu hlv.1 hys hlv0.2.1 hyo
      have hne : d.store ≠ n := by
        rcases hc a yd ha h3 with ⟨hw, -⟩ | hc
        · simp [hw] at hrw
        · intro e; exact hc n hn (e ▸ hm)
      rw [undone_congr (set_other hne) hasStore_setStore, h.own t x' a n hx' hlv0 ha hrw hn]
      have hsplit : ∀ (W : World) (f : Nat → List (Nat × Res)), W.ids = w.ids → (∀ t', t' ≠ y.id → seg W t' = seg w t') →
          seg W y.id = f y.id →
          W.ranBut t = (I1.flatMap fun t' => if t' = t then [] else seg w t') ++ f y.id ++
            (I2.flatMap fun t' => if t' = t then [] else seg w t') := by
        intro W f hW hs hf
        unfold World.ranBut; rw [hW, hI]
        rw [flatMap_split hnd _ (fun t' => if t' = t then [] else seg w t') (fun t' e => by simp only [hs t' e])]
        simp only [Ne.symm htu, ite_false, hf]
      rw [hsplit _ (fun _ => y.ran ++ [(q.id, res)]) hids hsego hsegu, hsplit w (fun _ => y.ran) rfl (fun _ _ => rfl) (seg_some hy)]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      have := replay_remove_at L (p := p) (S := S0) (n := n)
        (A := (I1.flatMap fun t' => if t' = t then [] else seg w t').map (·.1) ++ y.ran.map (·.1)) (X := [q.id])
        (B := (I2.flatMap fun t' => if t' = t then [] else seg w t').map (·.1))
        (fun r hr d' hd' e => by simp at hr; subst hr; cases hd.symm.trans hd'; exact absurd e hne)
      simpa using this.symm

/-! ## A transaction is aborted -/

theorem ids_same {w w' : World} (g : ∃ l, w'.ids = w.ids ++ l) (hn : w'.ids.Nodup)
    (h : ∀ t, t ∉ w.ids → w'.tx t = none) : w'.ids = w.ids := by
  obtain ⟨l, hl⟩ := g
  cases l with
  | nil => simpa using hl
  | cons t l =>
    exfalso
    have ht : t ∈ w'.ids := by rw [hl]; simp
    have ht' : t ∉ w.ids := fun hm => by
      rw [hl] at hn; exact (List.nodup_append.1 hn).2.2 t hm t (.head _) rfl
    obtain ⟨x, hx⟩ := tx_of_ids hn ht
    simp [h t ht'] at hx

theorem abort_case {Ok} (L : Laws Ok) {p o S0 w w'} (hS : p.Scoped) (hmode : o.undoLog = true ∨ o.cleanupOnlyActive = true)
    (h : DInv p o S0 w) (g : Good p o w w') {y y'} (hy : w.tx y.id = some y) (hs : y.st ≠ .finished)
    (hy' : w'.tx y.id = some y') (hran : y'.ran = []) (hdead' : y'.dead = true)
    (hS' : w'.stores = undone o y w.stores) (hother : ∀ t, t ≠ y.id → w'.tx t = w.tx t) : Data3 p o S0 w' := by
  have k := h.j.inv.tx _ _ hy
  have b := h.j.books _ _ hy
  have ex := h.extra _ _ hy
  obtain ⟨y3, hy3, -, ay⟩ := g.act y.id y hy
  cases hy3.symm.trans hy'
  have hids : w'.ids = w.ids := ids_same g.ids g.nodup fun t ht => by
    rw [hother t fun e => ht (e ▸ tx_ids hy)]
    cases hx : w.tx t with
    | none => rfl
    | some x => exact absurd (tx_ids hx) ht
  have hsego : ∀ t, t ≠ y.id → seg w' t = seg w t := fun t ht => by simp only [seg, hother t ht]
  have hsegu : seg w' y.id = [] := by simp [seg, hy', hran]
  obtain ⟨I1, I2, hI⟩ := ids_split (tx_ids hy)
  have hnd : (I1 ++ y.id :: I2).Nodup := hI ▸ h.j.inv.nodup
  -- the segments of the others, with or without one of them
  have hsplit : ∀ (W : World) (u : Option Nat), W.ids = w.ids → (∀ t', t' ≠ y.id → seg W t' = seg w t') →
      (W.ids.flatMap fun t' => if some t' = u then [] else seg W t') =
        (I1.flatMap fun t' => if some t' = u then [] else seg w t') ++
          (if some y.id = u then [] else seg W y.id) ++ (I2.flatMap fun t' => if some t' = u then [] else seg w t') := by
    intro W u hW hs'
    rw [hW, hI, flatMap_split hnd _ (fun t' => if some t' = u then [] else seg w t') (fun t' e => by simp only [hs' t' e])]
  have hran_eq : ∀ W : World, W.ran = W.ids.flatMap fun t' => if some t' = (none : Option Nat) then [] else seg W t' := by
    intro W; simp [World.ran]
  have hranBut_eq : ∀ (W : World) t, W.ranBut t = W.ids.flatMap fun t' => if some t' = some t then [] else seg W t' := by
    intro W t; simp [World.ranBut]
  -- an abort that changes nothing
  by_cases hinert : y.ran = [] ∧ undone o y w.stores = w.stores
  · have hr : w'.ran = w.ran ∧ ∀ u, w'.ranBut u = w.ranBut u := by
      refine ⟨?_, fun u => ?_⟩
      · unfold World.ran; rw [hids]
        exact flatMap_congr' fun t _ => by
          by_cases e : t = y.id
          · subst e; rw [hsegu, seg_some hy, hinert.1]
          · exact hsego t e
      · unfold World.ranBut; rw [hids]
        exact flatMap_congr' fun t _ => by
          split
          · rfl
          · by_cases e : t = y.id
            · subst e; rw [hsegu, seg_some hy, hinert.1]
            · exact hsego t e
    refine ⟨by rw [hS', hinert.2, hr.1]; exact h.same, by rw [hr.1]; exact h.res, fun t x' a n hx' hlv ha hrw hn => ?_⟩
    by_cases e : t = y.id
    · subst e; cases hy'.symm.trans hx'; exact absurd (Or.inr hdead') hlv.2.1
    · rw [hother t e] at hx'
      obtain ⟨x3, hx3, -, ax⟩ := g.act t x' hx'
      rw [hother t e] at hx3
      cases hx3.symm.trans hx'
      rw [hS', hinert.2, hr.2 t]
      exact h.own t x' a n hx' (hlv.back ax hlv.1 id) ha hrw hn
  have hys : y.started = true := by
    cases e : y.started
    · exact absurd ⟨(b.new e).1, undone_nil (b.new e).2 (k.notStarted e).1⟩ hinert
    · rfl
  have hyd : y.dead = false := by
    cases e : y.dead
    · rfl
    · exfalso; apply hinert
      refine ⟨(b.dead e).1, ?_⟩
      unfold undone; split
      · simp [(b.dead e).2.1, undo]
      · rename_i hu
        have hc : o.cleanupOnlyActive = true := hmode.resolve_left (by simpa using hu)
        rcases ex.deadBefore hc e with hf | ⟨hb0, -⟩
        · exact absurd hf hs
        · simp [hb0, restore]
  have hyo : ¬ Over y := by
    rintro (⟨hf, -⟩ | hd')
    · exact hs hf
    · simp [hyd] at hd'
  have hlive : Live y (w.tasksOf y.id) (w.endingsOf y.id) := by
    refine ⟨hys, hyo, ?_⟩
    by_cases hc : Task.complete y.id ∈ w.tasksOf y.id ∨ Ev.complete y.id ∈ w.endingsOf y.id
    · exact .inr (abort_complete ay k b hyd hdead' hc)
    · exact .inl ⟨fun c => hc (.inl c), fun c => hc (.inr c)⟩
  -- the transaction's own requests
  have hX : ∀ r ∈ y.ran.map (·.1), ∀ d', p.reqs[r]? = some d' → ∃ yd, p.txs[y.id]? = some yd ∧ d'.store ∈ yd.scope ∧
      (yd.rw = true ∨ Backend.isRead d'.op = true) := by
    intro r hr d' hd'
    obtain ⟨d0, yd, e1, -, e3, e4, e5⟩ := ran_kinds hS b hr
    cases hd'.symm.trans e1
    exact ⟨yd, e3, e4, e5⟩
  have hran1 : w.ran = I1.flatMap (seg w) ++ y.ran ++ I2.flatMap (seg w) := by
    unfold World.ran; rw [hI, flatMap_split hnd (seg w) (seg w) (fun _ _ => rfl), seg_some hy]
  have hran2 : w'.ran = I1.flatMap (seg w) ++ I2.flatMap (seg w) := by
    unfold World.ran; rw [hids, hI, flatMap_split hnd _ (seg w) hsego, hsegu]; simp
  have hranBut : w.ranBut y.id = I1.flatMap (seg w) ++ I2.flatMap (seg w) := by
    unfold World.ranBut; rw [hI, flatMap_split hnd _ (seg w) (fun t e => by simp [e])]; simp
  have hdef1 : ∀ r ∈ (I1.flatMap (seg w)).map (·.1), (p.reqs[r]?).isSome :=
    ran_defined hS h (seg w) (fun _ => .inr rfl)
  have hdefY : ∀ r ∈ y.ran.map (·.1), (p.reqs[r]?).isSome := fun r hr => by
    obtain ⟨d', -, e1, -⟩ := ran_kinds hS b hr; simp [e1]
  refine ⟨fun n => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hS']
    by_cases hw : ∃ a, p.txs[y.id]? = some a ∧ a.rw = true ∧ n ∈ a.scope
    · obtain ⟨a, ha, hrw, hn⟩ := hw
      rw [h.own y.id y a n hy hlive ha hrw hn, hranBut, hran2]
    · rw [undone_other hS b k ex (fun td htd hrw hn => hw ⟨td, htd, hrw, hn⟩), (h.same n).1, hran1, hran2]
      simp only [List.map_append]
      exact replay_remove_at L fun r hr d' hd' e => by
        obtain ⟨yd, e1, e2, e3⟩ := hX r hr d' hd'
        rcases e3 with e3 | e3
        · exact absurd ⟨yd, e1, e3, e ▸ e2⟩ hw
        · exact e3
  · rw [hS', undone_hasStore, (h.same n).2, replay_hasStore, replay_hasStore]
  · have hB : ∀ r ∈ (I2.flatMap (seg w)).map (·.1), ∀ d, p.reqs[r]? = some d → ∀ r' ∈ y.ran.map (·.1), ∀ d',
        p.reqs[r']? = some d' → d'.store = d.store → Backend.isRead d'.op = true := by
      intro r hr d hd r' hr' d' hd' e
      simp only [List.map_flatMap, List.mem_flatMap] at hr
      obtain ⟨v, hv, hr⟩ := hr
      obtain ⟨z, hz, hr⟩ := seg_tx hr
      have bz := h.j.books v z hz
      obtain ⟨d0, zd, e1, e2, e3, e4, -⟩ := ran_kinds hS bz hr
      cases hd.symm.trans e1
      rw [tx_id hz] at e2 e3
      have hb : Before w.ids y.id v := by rw [hI]; exact before_of_split hnd hv
      have hc := (h.excl _ _ y z hb hy hz (started_queued (h.j.inv.tx v z hz) (ran_started bz hr))).resolve_left hyo
      obtain ⟨yd, f1, f2, f3⟩ := hX r' hr' d' hd'
      rcases hc yd zd f1 e3 with ⟨hw, -⟩ | hc
      · rcases f3 with f3 | f3
        · simp [hw] at f3
        · exact f3
      · exact absurd (e ▸ e4) (hc _ f2)
    have hr3 := replay_remove_res L (S := S0) (A := (I1.flatMap (seg w)).map (·.1)) (X := y.ran.map (·.1))
      (B := (I2.flatMap (seg w)).map (·.1)) hB
    have hres0 := h.res
    rw [hran1] at hres0
    simp only [List.map_append] at hres0
    rw [hr3] at hres0
    have l1 := replay_length (S := S0) hdef1
    have l2 := replay_length (S := (replay p S0 ((I1.flatMap (seg w)).map (·.1))).1) hdefY
    simp only [List.length_map] at l1 l2
    obtain ⟨a1, a2⟩ := List.append_inj hres0 (by simp [l1, l2])
    obtain ⟨a3, a4⟩ := List.append_inj a1 (by simp [l1])
    rw [hran2, List.map_append, replay_append]
    simp only
    rw [a3, a2]
  · intro t x' a n hx' hlv ha hrw hn
    by_cases e : t = y.id
    · subst e; cases hy'.symm.trans hx'; exact absurd (Or.inr hdead') hlv.2.1
    rw [hother t e] at hx'
    obtain ⟨x3, hx3, -, ax⟩ := g.act t x' hx'
    rw [hother t e] at hx3
    cases hx3.symm.trans hx'
    have hlv0 := hlv.back ax hlv.1 id
    have hc := h.compat hx' hy e hlv.1 hys hlv0.2.1 hyo
    have hno : ∀ td, p.txs[y.id]? = some td → td.rw = true → n ∉ td.scope := fun td htd _ hn' => by
      rcases hc a td ha htd with ⟨hw, -⟩ | hc
      · simp [hw] at hrw
      · exact hc n hn hn'
    rw [hS', undone_congr (undone_other hS b k ex hno) undone_hasStore, h.own t x' a n hx' hlv0 ha hrw hn]
    have hs1 : w'.ranBut t = (I1.flatMap fun t' => if t' = t then [] else seg w t') ++
        (I2.flatMap fun t' => if t' = t then [] else seg w t') := by
      unfold World.ranBut; rw [hids, hI, flatMap_split hnd _ (fun t' => if t' = t then [] else seg w t')
        (fun t' e' => by simp only [hsego t' e'])]
      simp [Ne.symm e, hsegu]
    have hs2 : w.ranBut t = (I1.flatMap fun t' => if t' = t then [] else seg w t') ++ y.ran ++
        (I2.flatMap fun t' => if t' = t then [] else seg w t') := by
      unfold World.ranBut; rw [hI, flatMap_split hnd _ (fun t' => if t' = t then [] else seg w t') (fun _ _ => rfl)]
      simp [Ne.symm e, seg_some hy]
    rw [hs1, hs2]
    simp only [List.map_append]
    exact replay_remove_at L fun r hr d' hd' e' => by
      obtain ⟨yd, e1, e2, -⟩ := hX r hr d' hd'
      exact absurd (e' ▸ e2) (by
        rcases hc a yd ha e1 with ⟨hw, -⟩ | hc
        · simp [hw] at hrw
        · exact hc n hn)

/-! ## The invariant holds everywhere -/

theorem step_view {p o w w'} (h : Inv p o w) (g : Good p o w w') (t x') (hx' : w'.tx t = some x') :
    (∃ x, w.tx t = some x ∧ Act p o (canStart p w x = true) (dispatching w' x.id) w.stores w'.stores x (w.tasksOf t)
        (w.endingsOf t) x' (w'.tasksOf t) (w'.endingsOf t)) ∨
      (x' = { id := t } ∧ w'.tasksOf t = [] ∧ w'.endingsOf t = []) := by
  cases hx : w.tx t with
  | some x =>
    obtain ⟨y, hy, -, a⟩ := g.act t x hx
    cases hy.symm.trans hx'
    exact .inl ⟨x, rfl, a⟩
  | none =>
    obtain ⟨h1, h2, h3⟩ := g.absent t hx
    obtain ⟨h4, h5⟩ := h.absent t hx
    rcases h3 with h3 | ⟨h3, -⟩ <;> rw [h3] at hx'
    · cases hx'
    · cases hx'; exact .inr ⟨rfl, h1.trans h4, h2.trans h5⟩

theorem DInv.step {Ok} (L : Laws Ok) {p o S0 w w'} (hS : p.Scoped) (h0 : o.undoLog = true → ∀ n, Ok n (getStore S0 n))
    (hmode : o.undoLog = true ∨ o.cleanupOnlyActive = true) (h : DInv p o S0 w) (hw : w' ∈ next p o w) :
    DInv p o S0 w' := by
  have g := good_next h.j.inv hw
  have d : Data3 p o S0 w' := by
    cases step_kind h.j.inv hw with
    | calm hs _ hold hnew => exact calm_case h g hs hold hnew
    | place r d x _ _ hx _ hs _ hv => exact place_case h g hx hs hv
    | execute x q d hx hst hfin hq hres _ hd he => exact execute_case L hS h0 h g hx hst hfin hq hres hd he
    | abort x x' hx hs hx' hran hdead _ _ _ hS' _ hother => exact abort_case L hS hmode h g hx hs hx' hran hdead hS' hother
  refine ⟨h.j.step hw, fun t x' hx' => ?_, fun t x' hx' => ?_, excl_step h.j hw h.excl, d.1, d.2.1, d.2.2⟩
  · rcases step_view h.j.inv g t x' hx' with ⟨x, hx, a⟩ | ⟨rfl, -, -⟩
    · exact (h.extra t x hx).act (h.j.inv.tx t x hx) a
    · exact Extra.new p o t
  · rcases step_view h.j.inv g t x' hx' with ⟨x, hx, a⟩ | ⟨rfl, -, -⟩
    · exact (h.full t x hx).act (h.j.inv.tx t x hx) a
    · intro hs; simp at hs

theorem Reachable.dinv {Ok} (L : Laws Ok) {p o S0 w} (hS : p.Scoped) (h0 : o.undoLog = true → ∀ n, Ok n (getStore S0 n))
    (hmode : o.undoLog = true ∨ o.cleanupOnlyActive = true) (h : Reachable p o S0 w) : DInv p o S0 w := by
  induction h with
  | init =>
    have e : ∀ t, (Tx.init p S0).tx t = none := fun t => by simp [Tx.init, World.tx]
    refine ⟨Reachable.init.jinv, fun t x hx => ?_, fun t x hx => ?_, fun t u x y _ hx => ?_, ?_, ?_, fun t x a n hx => ?_⟩
    all_goals first | simp [e] at hx | skip
    · simp [World.ran, World.ids, Tx.init, replay]; exact Same.rfl
    · simp [World.ran, World.ids, Tx.init, replay]
  | step _ hw ih => exact ih.step L hS h0 hmode hw

#print axioms Reachable.dinv
end Idb.Tx
