import Idb.Proofs.Act
/-! # The invariant holds in every reachable world

`good_next` shows that a step does one `Act` to each transaction; `Inv` collects what follows by induction. -/
namespace Idb.Tx
variable [Backend]

/-- The main thread is idle, or it runs a script, then the cleanup steps, then maybe the end of an event. -/
inductive Shape : List Step → Prop
  | nil : Shape []
  | after (t e) : Shape [.after t e]
  | cleanup : Shape [.cleanup]
  | cleanupAfter (t e) : Shape [.cleanup, .after t e]
  | run (i) {s} : Shape s → .cleanup ∈ s → Shape (.run i :: s)

/-- A new transaction still has its cleanup coming, and an active one is new or has the end of its event coming. -/
structure MainOk (main : List Step) (x : Tx) : Prop where
  new : x.cleanup = true → .cleanup ∈ main
  active : x.st = .active → x.cleanup = true ∨ ∃ e, .after x.id e ∈ main
  pending : x.pending.isSome → ∃ e, .after x.id e ∈ main

structure Inv (p : Prog) (o : Opts) (w : World) : Prop where
  nodup : w.ids.Nodup
  shape : Shape w.main
  absent : ∀ t, w.tx t = none → w.tasksOf t = [] ∧ w.endingsOf t = []
  main : ∀ t x, w.tx t = some x → MainOk w.main x
  tx : ∀ t x, w.tx t = some x → TxOk p o x (w.tasksOf t) (w.endingsOf t)

/-- What is true of every step. -/
structure Good (p : Prog) (o : Opts) (w w' : World) : Prop where
  nodup : w'.ids.Nodup
  shape : Shape w'.main
  ids : ∃ l, w'.ids = w.ids ++ l
  absent : ∀ t, w.tx t = none → w'.tasksOf t = w.tasksOf t ∧ w'.endingsOf t = w.endingsOf t ∧
    (w'.tx t = none ∨ (w'.tx t = some { id := t } ∧ .cleanup ∈ w'.main))
  act : ∀ t x, w.tx t = some x → ∃ x', w'.tx t = some x' ∧ MainOk w'.main x' ∧
    Act p o (canStart p w x = true) (dispatching w' x.id) w.stores w'.stores x (w.tasksOf t) (w.endingsOf t) x' (w'.tasksOf t) (w'.endingsOf t)

theorem Good.inv {p o w w'} (h : Inv p o w) (g : Good p o w w') : Inv p o w' := by
  refine ⟨g.nodup, g.shape, fun t ht => ?_, fun t x' hx' => ?_, fun t x' hx' => ?_⟩ <;> cases hw : w.tx t
  · have := g.absent t hw; have := h.absent t hw; simp_all
  · obtain ⟨_, h1, _⟩ := g.act t _ hw; simp_all
  · rcases (g.absent t hw).2.2 with h1 | ⟨h1, h2⟩
    · simp_all
    · cases h1.symm.trans hx'; exact ⟨fun _ => h2, fun _ => .inl rfl, by simp⟩
  · obtain ⟨_, h1, h2, _⟩ := g.act t _ hw; simp_all
  · have h0 := h.absent t hw
    obtain ⟨h1, h2, h3 | ⟨h3, -⟩⟩ := g.absent t hw
    · simp_all
    · cases h3.symm.trans hx'; rw [h1, h2, h0.1, h0.2]; exact TxOk.new p o t
  · obtain ⟨_, h1, _, h3⟩ := g.act t _ hw
    cases h1.symm.trans hx'; exact (h.tx t _ hw).act h3

/-- A step that only touches transaction `t`, taking it from `x` to `x'`. -/
theorem Good.one {p o w w'} (h : Inv p o w) {t x x' T' L'} (hx : w.tx t = some x) (nodup : w'.ids = w.ids)
    (shape : Shape w'.main) (tx : ∀ t', w'.tx t' = if t' = t then some x' else w.tx t')
    (tasks : ∀ t', w'.tasksOf t' = if t' = t then T' else w.tasksOf t')
    (log : ∀ t', w'.endingsOf t' = if t' = t then L' else w.endingsOf t')
    (main : ∀ t' x, t' ≠ t → w.tx t' = some x → MainOk w'.main x) (main' : MainOk w'.main x')
    (act : Act p o (canStart p w x = true) (dispatching w' x.id) w.stores w'.stores x (w.tasksOf t) (w.endingsOf t) x' T' L') : Good p o w w' := by
  refine ⟨nodup ▸ h.nodup, shape, ⟨[], by simp [nodup]⟩, fun t' ht => ?_, fun t' y hy => ?_⟩ <;> by_cases e : t' = t
  · simp_all
  · simp_all
  · subst e; cases hx.symm.trans hy; refine ⟨x', by simp [tx], main', ?_⟩; simpa [tasks, log] using act
  · refine ⟨y, by simp [tx, e, hy], main _ _ e hy, ?_⟩; simpa [tasks, log, e] using .same

omit [Backend] in
theorem ite_same' {α} {t' t : Nat} (f : Nat → α) : f t' = if t' = t then f t else f t' := by
  split <;> simp_all

/-- A step that no transaction notices. -/
theorem Good.none {p o w w'} (h : Inv p o w) (nodup : w'.ids = w.ids) (shape : Shape w'.main)
    (tx : ∀ t', w'.tx t' = w.tx t')
    (tasks : ∀ t', w'.tasksOf t' = w.tasksOf t') (log : ∀ t', w'.endingsOf t' = w.endingsOf t')
    (main : ∀ t' x, w.tx t' = some x → MainOk w'.main x) : Good p o w w' :=
  ⟨nodup ▸ h.nodup, shape, ⟨[], by simp [nodup]⟩, fun t' ht => ⟨tasks _, log _, .inl (by rw [tx, ht])⟩,
   fun t' x hx => ⟨x, by rw [tx, hx], main _ _ hx, by rw [tasks, log]; exact .same⟩⟩

omit [Backend] in
theorem skipScript_mem {main : List Step} {s} (hs : ∀ i, s ≠ .run i) : s ∈ skipScript main ↔ s ∈ main := by
  induction main with
  | nil => rfl
  | cons a l ih => cases a <;> simp [skipScript, ih, hs]

omit [Backend] in
theorem Shape.skip {main} (h : Shape main) : Shape (skipScript main) := by
  induction h with
  | run i _ _ ih => exact ih
  | _ => constructor

theorem MainOk.imp {m m' x x'} (h : MainOk m x) (hi : x'.id = x.id) (hc : x'.cleanup = true → x.cleanup = true)
    (ha : x'.st = .active → x.st = .active ∧ (x.cleanup = true → x'.cleanup = true))
    (hm : ∀ s, (∀ i, s ≠ .run i) → s ∈ m → s ∈ m')
    (hp : x'.pending.isSome → x.pending.isSome ∨ ∃ e, .after x.id e ∈ m := by first | exact .inl | simp [Tx.aborted]) : MainOk m' x' := by
  refine ⟨fun c => hm _ (by simp) (h.new (hc c)), fun a => ?_, fun a => ?_⟩
  case refine_2 =>
    rcases hp a with a | ⟨e, he⟩
    · obtain ⟨e, he⟩ := h.pending a; exact ⟨e, hm _ (by simp) (hi ▸ he)⟩
    · exact ⟨e, hm _ (by simp) (hi ▸ he)⟩
  rcases h.active (ha a).1 with c | ⟨e, he⟩
  · exact .inl ((ha a).2 c)
  · exact .inr ⟨e, hm _ (by simp) (hi ▸ he)⟩

/-- One instruction of a script. -/
theorem good_instr {p o w} (h : Inv p o w) {i main} (hm : w.main = .run i :: main) :
    Good p o w (runInstr p o { w with main } i) := by
  have hs : Shape main ∧ .cleanup ∈ main := by have := h.shape; rw [hm] at this; cases this; exact ⟨‹_›, ‹_›⟩
  have hmem : ∀ s, (∀ i, s ≠ .run i) → s ∈ w.main → s ∈ main := by intro s hs hs'; simp_all
  have hmain : ∀ t x, w.tx t = some x → MainOk main x := fun t x hx =>
    (h.main t x hx).imp rfl id (fun a => ⟨a, id⟩) hmem
  have skip : ∀ w', w'.txs = w.txs → w'.tasks = w.tasks → (∀ t, w'.endingsOf t = w.endingsOf t) → w'.main = main →
      Good p o w w' := fun w' h1 h2 h3 h4 =>
    .none h (by simp [World.ids, h1]) (h4 ▸ hs.1) (fun _ => by simp [World.tx, h1])
      (fun _ => by simp [World.tasksOf, h2]) h3 (h4 ▸ hmain)
  cases i with
  | openTx t =>
    simp only [runInstr]
    split
    · exact skip _ rfl rfl (fun _ => rfl) rfl
    · rename_i ht
      have ht : w.tx t = none := Option.not_isSome_iff_eq_none.1 ht
      have htx : ∀ t' x, w.tx t' = some x → World.tx { w with main, txs := w.txs ++ [{ id := t }] } t' = some x := by
        intro t' x hx; simp only [World.tx] at hx ⊢; simp [hx]
      refine ⟨?_, hs.1, ⟨[t], by simp [World.ids]⟩, fun t' ht' => ⟨rfl, rfl, ?_⟩, fun t' x hx => ⟨x, htx _ _ hx, hmain _ _ hx, .same⟩⟩
      · have h1 := tx_none.1 ht
        have h2 := h.nodup
        simp only [World.ids, List.map_append, List.nodup_append] at h1 h2 ⊢
        grind
      · by_cases e : t' = t
        · subst e; right; refine ⟨?_, hs.2⟩
          simp only [World.tx] at ht ⊢; simp [ht]
        · left; simp only [World.tx] at ht' ⊢; simp [ht', Ne.symm e]
  | place r =>
    simp only [runInstr]
    split
    · exact skip _ rfl rfl (fun _ => rfl) rfl
    split
    · exact skip _ rfl rfl (fun _ => rfl) rfl
    rename_i d hd
    split
    · rename_i x td hx htd
      split
      · exact skip _ rfl rfl (fun _ => rfl) rfl
      rename_i hst
      split
      · exact skip _ rfl rfl (fun _ => rfl) rfl
      rename_i hro
      have hx : w.tx d.tx = some x := hx
      have hid := tx_id hx
      refine .one h hx (ids_setTx (w := { w with main }) (by intro _; rfl)) hs.1
        (fun _ => tx_setTx_some (w := { w with main }) hx (by intro _; rfl))
        (fun _ => ite_same' w.tasksOf) (fun _ => ite_same' w.endingsOf) (fun t' x _ hx => hmain t' x hx) ?_
        (.place r d td (by simpa using hst) hd hid.symm (hid ▸ htd) (by cases h : td.rw <;> simp_all))
      exact (hmain _ _ hx).imp rfl id (fun a => ⟨a, id⟩) (fun _ _ a => a)
    · exact skip _ rfl rfl (fun _ => rfl) rfl
  | commit t =>
    simp only [runInstr]
    split
    · exact skip _ rfl rfl (fun _ => rfl) rfl
    rename_i x hx
    split
    · exact skip _ rfl rfl (fun _ => rfl) rfl
    rename_i hst
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := commitTx_view o hx
    refine .one h hx c2 (c1 ▸ hs.1) c4 (fun _ => (congrArg _ c5).trans (ite_same' w.tasksOf))
      (fun _ => (congrArg _ c6).trans (ite_same' w.endingsOf)) (fun t' x _ hx => c1 ▸ hmain t' x hx) ?_
      (.commit _ (by simp [lateError]; grind) (by simp only [lateError, dispatching, c1]) (.inl (by simpa using hst)))
    exact c1 ▸ (hmain _ _ hx).imp rfl id (by simp [Tx.committed]) (fun _ _ a => a) (fun a => .inr (lateError_some a))
  | abort t =>
    simp only [runInstr]
    split
    · exact skip _ rfl rfl (fun _ => rfl) rfl
    rename_i x hx
    split
    · exact skip _ rfl rfl (fun _ => rfl) rfl
    rename_i hst
    cases tx_id hx
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abortTx_view o none hx (by simp_all)
    refine .one h hx c2 (c1 ▸ hs.1) c4 c5 (fun t' => (c6 t').trans (ite_same' w.endingsOf))
      (fun t' x _ hx => c1 ▸ hmain t' x hx) ?_
      (.abort none (by cases hs : x.st <;> simp_all) c3)
    exact c1 ▸ (hmain _ _ hx).imp rfl id (by simp [Tx.aborted]) (fun _ _ a => a)
  | prevent => exact skip _ rfl rfl (fun _ => rfl) rfl
  | throw =>
    refine .none h rfl hs.1.skip (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun t x hx => ?_)
    exact (hmain _ _ hx).imp rfl id (fun a => ⟨a, id⟩) (fun s hs a => (skipScript_mem hs).2 a)
/-- The cleanup steps, the only ones that touch every transaction. -/
theorem good_cleanup {p o w} (h : Inv p o w) {main} (hm : w.main = .cleanup :: main) :
    Good p o w (runStep p o { w with main } .cleanup) := by
  have hs : main = [] ∨ ∃ t e, main = [.after t e] := by
    have := h.shape; rw [hm] at this; cases this <;> simp
  have htx : ∀ t, (runStep p o { w with main } .cleanup).tx t = (w.tx t).map (Tx.cleaned o) := by
    intro t
    suffices ∀ l : List Tx, (l.map (Tx.cleaned o)).find? (·.id = t) = (l.find? (·.id = t)).map (Tx.cleaned o) from this w.txs
    intro l
    have : ∀ x : Tx, (x.cleaned o).id = x.id := by intro x; simp only [Tx.cleaned]; split <;> rfl
    induction l with
    | nil => rfl
    | cons y l ih => simp only [List.map_cons, List.find?_cons, ih, this]; grind
  have hids : (runStep p o { w with main } .cleanup).ids = w.ids := by
    simp only [runStep, World.ids, List.map_map]
    apply List.map_congr_left; intro x _; simp only [Function.comp]; split <;> rfl
  refine ⟨hids ▸ h.nodup, ?_, ⟨[], by simp [hids]⟩, fun t ht => ⟨rfl, rfl, .inl (by simp [htx, ht])⟩,
    fun t x hx => ⟨_, by rw [htx, hx]; rfl, ?_, .cleanup⟩⟩
  · show Shape main
    rcases hs with rfl | ⟨t, e, rfl⟩ <;> constructor
  · show MainOk main _
    have := h.main t x hx
    rw [hm] at this
    obtain ⟨h1, h2, h3⟩ := this
    constructor <;> simp only [Tx.cleaned] <;> split <;> grind

/-- The end of an event. -/
theorem good_after {p o w} (h : Inv p o w) {main t e} (hm : w.main = .after t e :: main) :
    Good p o w (runStep p o { w with main } (.after t e)) := by
  have hs : main = [] := by have := h.shape; rw [hm] at this; cases this; rfl
  subst hs
  have hnew : ∀ t x, w.tx t = some x → x.cleanup = false := fun t x hx => by
    have := (h.main t x hx).new; simpa [hm] using this
  have hother : ∀ t' x, (t' ≠ t ∨ (x.st ≠ .active ∧ x.pending = none)) → w.tx t' = some x → MainOk [] x := fun t' x ht hx => by
    have h1 := (h.main t' x hx).active; have h3 := (h.main t' x hx).pending; have h2 := hnew _ _ hx; have := tx_id hx
    constructor <;> grind
  simp only [runStep, afterEvent]
  split
  · rename_i ht
    have ht : w.tx t = none := ht
    exact .none h rfl .nil (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun t' x hx => hother t' x (.inl (by rintro rfl; simp_all)) hx)
  rename_i x hx
  have hx : w.tx t = some x := hx
  split
  · split
    · exact .none h rfl .nil (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun t' y hy => hother t' y (by by_cases e : t' = t <;> simp_all) hy)
    · rename_i hst _ e hp
      cases tx_id hx
      refine .one h hx (ids_setTx (w := { w with main := [] }) (by intro _; rfl)) .nil
        (fun _ => tx_setTx_some (w := { w with main := [] }) hx (by intro _; rfl)) (fun _ => ite_same' w.tasksOf)
        (fun _ => ite_same' w.endingsOf) (fun t' y ht hy => hother t' y (.inl ht) hy)
        ⟨by simp [hnew _ _ hx], by simp [hst], by simp⟩ (.settle _ (by simp [hp]) ?_ (by simp [dispatching]))
      split <;> cases x.doomed <;> simp
  rename_i hst
  have hst : x.st = .active := by simpa using hst
  have hc := hnew _ _ hx
  cases tx_id hx
  -- the transaction made inactive, and then maybe aborted or committed
  let w1 := ({ w with main := [] } : World).setTx x.id fun x => { x with st := .inactive }
  let x1 : Tx := { x with st := .inactive }
  have v1 : ∀ t', w1.tx t' = if t' = x.id then some x1 else w.tx t' := fun _ =>
    tx_setTx_some (w := { w with main := [] }) hx (by intro _; rfl)
  have i1 : w1.ids = w.ids := ids_setTx (w := { w with main := [] }) (by intro _; rfl)
  have hx1 : w1.tx x.id = some x1 := by simp [v1]
  have hpd : x.pending = none := by
    have := (h.tx _ _ hx).pendingSt; cases hq : x.pending <;> simp_all
  have deact : Good p o w w1 := .one h hx i1 .nil v1 (fun _ => ite_same' w.tasksOf) (fun _ => ite_same' w.endingsOf)
    (fun t' y ht hy => hother t' y (.inl ht) hy) ⟨by simp [x1, hc], by simp [x1], by simp [x1, hpd]⟩ (.deactivate hst hc (by simp [dispatching, w1]))
  have commit : Good p o w (commitTx o w1 x.id) := by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := commitTx_view o hx1
    exact .one h hx (c2.trans i1) (c1 ▸ .nil) (fun t' => (c4 t').trans (by rw [v1, lateError_idle rfl]; split <;> rfl)) (fun _ => (congrArg _ c5).trans (ite_same' w.tasksOf))
      (fun _ => (congrArg _ c6).trans (ite_same' w.endingsOf)) (fun t' y ht hy => c1 ▸ hother t' y (.inl ht) hy)
      (c1 ▸ ⟨by simp [Tx.committed, hc], by simp [Tx.committed], by simp [Tx.committed]⟩) (.commit (x := x) none (by simp) (by simp [dispatching, c1, w1]) (.inl hst))
  have abort : ∀ e, Good p o w (abortTx o w1 x.id e) := fun e => by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abortTx_view o e hx1 (by simp [x1])
    exact .one h hx (c2.trans i1) (c1 ▸ .nil) (fun t' => (c4 t').trans (by rw [v1]; split <;> rfl)) c5
      (fun t' => (c6 t').trans (ite_same' w.endingsOf)) (fun t' y ht hy => c1 ▸ hother t' y (.inl ht) hy)
      (c1 ▸ ⟨by simp [Tx.aborted, hc], by simp [Tx.aborted], by simp [Tx.aborted]⟩) (.abort (x := x) e (.inl hst) c3)
  have both : ∀ e, x.reqs = [] → o.throwTerminates = false → Good p o w (commitTx o (abortTx o w1 x.id e) x.id) := fun e hr ho => by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abortTx_view o e hx1 (by simp [x1])
    have hx2 : (abortTx o w1 x.id e).tx x.id = some x1.aborted := by simp [c4]
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := commitTx_view o hx2
    have d1 := d1.trans c1
    exact .one h hx (d2.trans (c2.trans i1)) (d1 ▸ .nil) (fun t' => (d4 t').trans (by rw [c4, v1, lateError_idle c1]; split <;> rfl))
      (fun t' => (congrArg (List.filter _) d5).trans (c5 t'))
      (fun t' => (congrArg (List.filter _) d6).trans ((c6 t').trans (ite_same' w.endingsOf)))
      (fun t' y ht hy => d1 ▸ hother t' y (.inl ht) hy)
      (d1 ▸ ⟨by simp [Tx.committed, Tx.aborted, hc], by simp [Tx.committed], by simp [Tx.committed]⟩)
      (.abortCommit (x := x) e hst hc hr ho (by simp [dispatching, d1, w1]) (d3.trans c3))
  cases e <;> simp only
  · split
    · split
      · exact abort _
      · split
        · exact both _ (by simp_all) (by simp_all)
        · exact abort _
    · split
      · exact commit
      · exact deact
  · split
    · exact abort _
    split
    · exact abort _
    split
    · exact commit
    · exact deact

/-- One queued task. The main thread is idle, so no transaction is new or active. -/
theorem good_task {p o w} (h : Inv p o w) (hm : w.main = []) {a tasks} (ht : w.tasks = a :: tasks) :
    Good p o w (runTask p { w with tasks } a) := by
  have hnew : ∀ t x, w.tx t = some x → x.cleanup = false := fun t x hx => by
    have := (h.main t x hx).new; simpa [hm] using this
  have hidle : ∀ main t x, w.tx t = some x → MainOk main x := fun main t x hx => by
    have := (h.main t x hx).active; have := (h.main t x hx).pending; have := hnew _ _ hx; constructor <;> simp_all
  have handler_shape : ∀ r e s, Shape s → .cleanup ∈ s → Shape (handler p r e ++ s) := fun r e s hs hc => by
    simp only [handler]; split
    · exact hs
    · generalize (if e = true then _ else _) = l
      induction l with
      | nil => exact hs
      | cons i l ih => exact .run i ih (by simp [hc])
  have hof : ∀ t, w.tasksOf t = if a.about t then a :: tasks.filter (Task.about t) else tasks.filter (Task.about t) := by
    intro t; simp only [World.tasksOf, ht, List.filter_cons]
  -- a task about a transaction finds it
  have hfind : ∀ t, a.about t = true → ∃ x, w.tx t = some x := fun t ha => by
    cases hx : w.tx t with
    | some x => exact ⟨x, rfl⟩
    | none => have := (h.absent t hx).1; simp [hof, ha] at this
  have hne : ∀ t t', a.about t = true → t' ≠ t → a.about t' = false := fun t t' h1 h2 => by
    cases a <;> simp_all [Task.about] <;> grind
  have rest : ∀ t, a.about t = true → ∀ t', tasks.filter (Task.about t') = if t' = t then tasks.filter (Task.about t) else w.tasksOf t' :=
    fun t ha t' => by
      split
      · simp_all
      · rename_i hn; rw [hof, hne t t' ha hn]; rfl
  cases a with
  | start t =>
    have ha : Task.about t (.start t) = true := by simp [Task.about]
    obtain ⟨x, hx⟩ := hfind t ha
    cases tx_id hx
    refine .one h hx (ids_setTx (w := { w with tasks }) (by intro _; rfl)) (hm ▸ .nil)
      (fun _ => tx_setTx_some (w := { w with tasks }) hx (by intro _; rfl))
      (rest _ ha) (fun _ => ite_same' w.endingsOf) (fun t' y _ hy => hidle _ _ _ hy) ?_ ?_
    · exact (hidle _ _ _ hx).imp rfl id (fun a => ⟨a, id⟩) (fun _ _ a => a)
    · rw [hof, ite_eq_left ha]
      refine .start _ (hnew _ _ hx) ?_ (fun d hd hw => by simp [snapshot, hd, hw]) (fun d hd hw => by simp [snapshot, hd, hw]) rfl
      simp only [snapshot]
      split
      · rename_i d hd
        split
        · exact .inr ⟨d, hd, by simp [Function.comp_def]⟩
        · exact .inl rfl
      · exact .inl rfl
  | deliver t r res =>
    have ha : Task.about t (.deliver t r res) = true := by simp [Task.about]
    obtain ⟨x, hx⟩ := hfind t ha
    cases tx_id hx
    cases res <;> simp only [runTask]
    all_goals
      refine .one h hx ?_ (by exact handler_shape _ _ _ (.cleanupAfter _ _) (by simp))
        (fun _ => tx_setTx_some (w := { w with tasks }) hx (by intro _; rfl))
        (rest _ ha) (fun _ => ite_same' w.endingsOf) (fun t' y _ hy => hidle _ _ _ hy) ?_ ?_ (x' := x.delivered r)
    all_goals first
      | exact ids_setTx (w := { w with tasks }) (by intro _; rfl)
      | exact ⟨fun _ => List.mem_append_right _ (.head _), fun _ => .inr ⟨_, List.mem_append_right _ (.tail _ (.head _))⟩,
          fun _ => ⟨_, List.mem_append_right _ (.tail _ (.head _))⟩⟩
      | rw [hof, ite_eq_left ha]; exact .deliver _ _ (hnew _ _ hx)
  | aborted r =>
    refine .none h rfl (handler_shape _ _ _ .cleanup (by simp)) (fun _ => rfl) (fun t => (hof t).symm ▸ rfl)
      (fun _ => rfl) (fun t x hx => hidle _ _ _ hx)
  | complete t =>
    have ha : Task.about t (.complete t) = true := by simp [Task.about]
    obtain ⟨x, hx⟩ := hfind t ha
    cases tx_id hx
    refine .one h hx (ids_setTx (w := { w with tasks }) (by intro _; rfl)) (hm ▸ .nil)
      (fun _ => tx_setTx_some (w := { w with tasks }) hx (by intro _; rfl))
      (rest _ ha) (L' := .complete x.id :: w.endingsOf x.id) (fun t' => ?_) (fun t' y _ hy => hidle _ _ _ hy) ?_ ?_
    · simp only [runTask, World.endingsOf, World.say, List.filter_cons, isEnding, log_setTx]; grind
    · exact ⟨by simp [hnew _ _ hx], by simp, (hidle _ _ _ hx).pending⟩
    · rw [hof, ite_eq_left ha]; exact .complete (hnew _ _ hx)
  | abortEvent t e =>
    have ha : Task.about t (.abortEvent t e) = true := by simp [Task.about]
    obtain ⟨x, hx⟩ := hfind t ha
    cases tx_id hx
    refine .one h hx rfl (hm ▸ .nil) (fun _ => (ite_same' w.tx).trans (by rw [hx]))
      (rest _ ha) (L' := .aborted x.id e :: w.endingsOf x.id) (fun t' => ?_) (fun t' y _ hy => hidle _ _ _ hy)
      (hidle _ _ _ hx) ?_
    · simp only [runTask, World.endingsOf, World.say, List.filter_cons, isEnding]; grind
    · rw [hof, ite_eq_left ha]; exact .abortEvent _ (hnew _ _ hx)

/-- The world after a request was processed. -/
def executedWorld (w : World) (x : Tx) (r : Nat) (d : ReqDef) : World :=
  let (s, res) := Backend.perform d.store d.op (getStore w.stores d.store)
  (({ w with stores := setStore w.stores d.store s } : World).setTx x.id (·.executed r res (if Backend.isRead d.op then [] else [(d.store, Backend.diff (getStore w.stores d.store) s)]))).queue [.deliver x.id r res]

omit [Backend] in
theorem guard_some {c : Prop} [Decidable c] {u} : (guard c : Option Unit) = some u ↔ c := by
  by_cases h : c <;> simp [guard, h, failure]

/-- `execute`, without the monad. -/
theorem execute_cases {p o w x w'} (h : execute p o w x = some w') :
    x.started = true ∧ x.st ≠ .finished ∧ ∃ q ∈ x.reqs, q.result = none ∧ x.reqs.find? (·.result.isNone) = some q ∧ ∃ d, p.reqs[q.id]? = some d ∧
      ((x.st = .committing ∧ ∃ e, w' = abortTx o w x.id (some e)) ∨ w' = executedWorld w x q.id d) := by
  simp only [execute, bind, Option.bind_eq_some_iff, guard_some] at h
  obtain ⟨_, hg, q, hq, d, hd, h⟩ := h
  have hg : x.started = true ∧ x.st ≠ .finished := by simpa using hg
  refine ⟨hg.1, hg.2, q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq, hq, d, hd, ?_⟩
  split at h
  · rename_i e _ hs _; exact .inl ⟨hs, e, (Option.some.inj h).symm⟩
  · exact .inr (Option.some.inj h).symm

/-- `execute` finds something to do whenever a request is left. -/
theorem execute_enabled {p o w x} (h1 : x.started = true) (h2 : x.st ≠ .finished) {q} (hq : q ∈ x.reqs)
    (hr : q.result = none) (hd : ∀ q ∈ x.reqs, ∃ d, p.reqs[q.id]? = some d) : (execute p o w x).isSome := by
  cases hf : x.reqs.find? (·.result.isNone) with
  | none => have := List.find?_eq_none.1 hf q hq; simp [hr] at this
  | some q' =>
    obtain ⟨d, hd⟩ := hd q' (List.mem_of_find?_eq_some hf)
    have hg : (guard (x.started && x.st ≠ .finished) : Option Unit) = some () := guard_some.2 (by simp [h1, h2])
    simp only [execute, hg, hf, hd, bind, Option.bind]
    split <;> rfl

/-- `land`, without the monad. -/
theorem land_cases {w : World} {x w'} {o : Opts} (h : land o w x = some w') :
    0 < x.commits ∧ x.pending = none ∧ (∀ q ∈ x.reqs, q.result.isSome) ∧
    let w1 := w.setTx x.id fun x => { x with commits := x.commits - 1 }
    ((x.doomed.isSome ∧ x.reqs = [] ∧ w.main = [] ∧ w' = abortTx o w1 x.id x.doomed) ∨
     (x.doomed = none ∧ x.st = .committing ∧
        w' = (w1.setTx x.id fun x => { x with before := [], journal := [] }).queue [.complete x.id]) ∨
     (x.doomed = none ∧ x.st ≠ .committing ∧ w' = w1)) := by
  simp only [land, bind, Option.bind_eq_some_iff, guard_some] at h
  obtain ⟨_, hg, h⟩ := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.isEmpty_iff] at hg
  refine ⟨hg.1.1.1, by simpa using hg.1.1.2, hg.1.2, ?_⟩
  split at h
  · rename_i hd
    have : x.reqs = [] ∧ w.main = [] := by cases hx : x.doomed <;> simp_all
    exact .inl ⟨hd, this.1, this.2, (Option.some.inj h).symm⟩
  · rename_i hd
    split at h
    · exact .inr (.inl ⟨by simpa using hd, ‹_›, (Option.some.inj h).symm⟩)
    · exact .inr (.inr ⟨by simpa using hd, ‹_›, (Option.some.inj h).symm⟩)

/-- What can happen in parallel, for transaction `x`. -/
inductive Background (p : Prog) (o : Opts) (w : World) (x : Tx) : World → Prop
  | queueStart : x.startQueued = false → x.st ≠ .finished → canStart p w x = true →
      Background p o w x ((w.setTx x.id fun x => { x with startQueued := true }).queue [.start x.id])
  | execute {w'} : execute p o w x = some w' → Background p o w x w'
  | land {w'} : land o w x = some w' → Background p o w x w'
  | prose : o.prose = true → x.started = true → x.st = .inactive → x.reqs = [] → w.main = [] →
      Background p o w x (commitTx o w x.id)

/-- `next`, as cases. -/
theorem next_cases {p o w w'} : w' ∈ next p o w ↔
    (∃ s main, w.main = s :: main ∧ w' = runStep p o { w with main } s) ∨
    (w.main = [] ∧ ∃ a tasks, w.tasks = a :: tasks ∧ w' = runTask p { w with tasks } a) ∨
    ∃ x ∈ w.txs, Background p o w x w' := by
  simp only [next, List.mem_append, List.mem_flatMap]
  rw [← or_assoc]
  apply or_congr
  · split <;> simp_all
    all_goals exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h1, h2⟩, h⟩ => h1 ▸ h2 ▸ h⟩
  · apply exists_congr; intro x; apply and_congr_right; intro _
    constructor
    · rintro (((h | h) | h) | h)
      · split at h
        · rename_i hc
          simp only [List.mem_singleton] at h; subst h
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
          exact .queueStart hc.1.1 hc.1.2 hc.2
        · simp at h
      · exact .execute (by simpa using h)
      · exact .land (by simpa using h)
      · split at h
        · rename_i hc
          simp only [List.mem_singleton] at h; subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hc
          exact .prose hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2
        · simp at h
    · intro h
      cases h with
      | queueStart h1 h2 h3 => simp [h1, h2, h3]
      | execute h => simp [h]
      | land h => simp [h]
      | prose h1 h2 h3 h4 h5 => simp [h1, h2, h3, h4, h5]

theorem good_background {p o w x w'} (h : Inv p o w) (hx : w.tx x.id = some x) (hb : Background p o w x w') :
    Good p o w w' := by
  have hmain := h.main _ _ hx
  have hother : ∀ t' y, t' ≠ x.id → w.tx t' = some y → MainOk w.main y := fun t' y _ hy => h.main t' y hy
  have hq : ∀ a : Task, a.about x.id = true → (∀ t', a.about t' = true → t' = x.id) → ∀ t',
      (w.tasks ++ [a]).filter (Task.about t') = if t' = x.id then w.tasksOf x.id ++ [a] else w.tasksOf t' := by
    intro a ha1 ha2 t'
    rw [List.filter_append]
    split
    · simp_all [World.tasksOf]
    · have : a.about t' = false := by have := ha2 t'; grind
      simp [this, World.tasksOf]
  cases hb with
  | queueStart h1 h2 h3 =>
    exact .one h hx (by exact ids_setTx (w := w) (by intro _; rfl)) h.shape (fun _ => tx_setTx_some hx (by intro _; rfl))
      (hq _ (by simp [Task.about]) (by simp [Task.about])) (fun _ => ite_same' w.endingsOf) hother
      (hmain.imp rfl id (fun a => ⟨a, id⟩) (fun _ _ a => a)) (.queueStart h3 h1 h2)
  | execute he =>
    obtain ⟨h1, h2, q, hq1, hq2, hq3, d, hd, ⟨hs, e, rfl⟩ | rfl⟩ := execute_cases he
    · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abortTx_view o (some e) hx h2
      exact .one h hx c2 (c1 ▸ h.shape) c4 c5 (fun t' => (c6 t').trans (ite_same' w.endingsOf))
        (c1 ▸ hother) (c1 ▸ hmain.imp rfl id (by simp [Tx.aborted]) (fun _ _ a => a))
        (.abort _ (.inr (.inr ⟨hs, h1, q, hq1, hq2⟩)) c3)
    · exact .one h hx (by exact ids_setTx (w := { w with stores := _ }) (by intro _; rfl)) h.shape
        (fun _ => tx_setTx_some (w := { w with stores := _ }) hx (by intro _; rfl))
        (hq _ (by simp [Task.about]) (by simp [Task.about])) (fun _ => ite_same' w.endingsOf) hother
        (hmain.imp rfl id (fun a => ⟨a, id⟩) (fun _ _ a => a)) (.execute _ _ _ h1 h2 ⟨q, hq1, rfl, hq2, hq3⟩ ⟨d, hd, by intro h; simp [h], by intro c; split <;> simp_all⟩)
  | land hl =>
    obtain ⟨h1, h1', h2, ⟨hd, hr, hm, rfl⟩ | ⟨hd, hs, rfl⟩ | ⟨hd, hs, rfl⟩⟩ := land_cases hl
    all_goals
      have v1 := fun t' => tx_setTx_some (t' := t') (f := fun x => { x with commits := x.commits - 1 }) hx (by intro _; rfl)
      have hx1 := (v1 x.id).trans (ite_eq_left rfl)
      have i1 : (w.setTx x.id fun x => { x with commits := x.commits - 1 }).ids = w.ids := ids_setTx (by intro _; rfl)
    · by_cases hf : x.st = .finished
      · have : abortTx o (w.setTx x.id fun x => { x with commits := x.commits - 1 }) x.id x.doomed =
          (w.setTx x.id fun x => { x with commits := x.commits - 1 }) := by simp only [abortTx, hx1, hf, ite_true]
        rw [this]
        exact .one h hx i1 h.shape v1 (fun _ => ite_same' w.tasksOf) (fun _ => ite_same' w.endingsOf) hother
          (hmain.imp rfl id (fun a => ⟨a, id⟩) (fun _ _ a => a)) (.landNothing h1 (by simp [hf]))
      · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abortTx_view o x.doomed hx1 hf
        exact .one h hx (c2.trans i1) (c1 ▸ h.shape) (fun t' => (c4 t').trans (by rw [v1]; split <;> rfl)) c5
          (fun t' => (c6 t').trans (ite_same' w.endingsOf))
          (c1 ▸ hother) (c1 ▸ hmain.imp rfl id (by simp [Tx.aborted]) (fun _ _ a => a))
          (.landAbort _ h1 hd hf c3)
    · exact .one h hx (by exact (ids_setTx (by intro _; rfl)).trans i1) h.shape
        (fun t' => (tx_setTx_some hx1 (by intro _; rfl)).trans (by rw [v1]; split <;> rfl))
        (hq _ (by simp [Task.about]) (by simp [Task.about])) (fun _ => ite_same' w.endingsOf) hother
        (hmain.imp rfl id (fun a => ⟨a, id⟩) (fun _ _ a => a)) (.landComplete h1 h1' hs hd h2)
        (x' := { x with commits := x.commits - 1, before := [], journal := [] })
    · exact .one h hx i1 h.shape v1 (fun _ => ite_same' w.tasksOf) (fun _ => ite_same' w.endingsOf) hother
          (hmain.imp rfl id (fun a => ⟨a, id⟩) (fun _ _ a => a)) (.landNothing h1 hs)
  | prose _ h1 h2 h3 h4 =>
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := commitTx_view o hx
    exact .one h hx c2 (c1 ▸ h.shape) c4 (fun _ => (congrArg _ c5).trans (ite_same' w.tasksOf))
      (fun _ => (congrArg _ c6).trans (ite_same' w.endingsOf)) (c1 ▸ hother)
      (c1 ▸ hmain.imp rfl id (by simp [Tx.committed]) (fun _ _ a => a) (fun a => .inr (lateError_some a))) (.commit _ (by simp [lateError]; grind) (by simp [lateError, dispatching, c1, h4]) (.inr ⟨h2, h3, lateError_idle h4⟩))

theorem good_next {p o w w'} (h : Inv p o w) (hw : w' ∈ next p o w) : Good p o w w' := by
  rcases next_cases.1 hw with ⟨s, main, hm, rfl⟩ | ⟨hm, a, tasks, ht, rfl⟩ | ⟨x, hx, hb⟩
  · cases s with
    | run i => exact good_instr h hm
    | cleanup => exact good_cleanup h hm
    | after t e => exact good_after h hm
  · exact good_task h hm ht
  · exact good_background h (mem_tx h.nodup hx) hb

theorem inv_init (p o stores) : Inv p o (init p stores) := by
  refine ⟨by simp [init, World.ids], ?_, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp only [init]
    induction p.main with
    | nil => exact .cleanup
    | cons i l ih => exact .run i ih (by simp)
  all_goals intro t x hx; simp [init, World.tx] at hx

theorem Reachable.inv {p o stores w} (h : Reachable p o stores w) : Inv p o w := by
  induction h with
  | init => exact inv_init p o stores
  | step _ hw ih => exact (good_next ih hw).inv ih

theorem Later.inv {p o w w'} (h : Later p o w w') (hi : Inv p o w) : Inv p o w' := by
  induction h with
  | refl => exact hi
  | step _ hw ih => exact (good_next ih hw).inv ih

/-- One step, seen from one transaction. -/
theorem step_act {p o w w' t x x'} (h : Inv p o w) (hw : w' ∈ next p o w) (hx : w.tx t = some x) (hx' : w'.tx t = some x') :
    Act p o (canStart p w x = true) (dispatching w' x.id) w.stores w'.stores x (w.tasksOf t) (w.endingsOf t) x' (w'.tasksOf t) (w'.endingsOf t) := by
  obtain ⟨_, h1, _, h3⟩ := (good_next h hw).act t x hx
  cases h1.symm.trans hx'; exact h3

/-- Transactions are never forgotten. -/
theorem step_tx {p o w w' t x} (h : Inv p o w) (hw : w' ∈ next p o w) (hx : w.tx t = some x) : ∃ x', w'.tx t = some x' :=
  let ⟨x', h1, _⟩ := (good_next h hw).act t x hx; ⟨x', h1⟩

#print axioms good_next
#print axioms Reachable.inv
end Idb.Tx
