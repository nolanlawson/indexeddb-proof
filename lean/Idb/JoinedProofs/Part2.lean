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

end Idb.Tx
