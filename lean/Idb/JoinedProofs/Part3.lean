import Idb.JoinedProofs.World
/-! # Part 3, proved: `UnhandledAborts` holds with `failureDooms` and `eventDooms`

Nothing else is needed: neither `prose`, nor `cleanupOnlyActive`, nor `throwTerminates`, nor a way of undoing. -/
namespace Idb.Tx
variable [Backend]

theorem abortTx_mc {o w t e} : (abortTx o w t e).main = w.main ∧ (abortTx o w t e).canceled = w.canceled := by
  unfold abortTx; split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

theorem commitTx_mc {o w t} : (commitTx o w t).main = w.main ∧ (commitTx o w t).canceled = w.canceled := by
  unfold commitTx; split <;> exact ⟨rfl, rfl⟩

theorem background_mc {p o w x w'} (h : Background p o w x w') : w'.main = w.main ∧ w'.canceled = w.canceled := by
  cases h with
  | queueStart => exact ⟨rfl, rfl⟩
  | prose => exact commitTx_mc
  | execute he =>
    obtain ⟨-, -, q, -, -, -, d, -, ⟨-, e, rfl⟩ | rfl⟩ := execute_cases he
    · exact abortTx_mc
    · exact ⟨rfl, rfl⟩
  | land hl =>
    obtain ⟨-, -, -, ⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := land_cases hl
    · exact abortTx_mc
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

theorem afterEvent_main {o w t e} : (afterEvent o w t e).main = w.main := by
  unfold afterEvent
  split
  · rfl
  split
  · split
    · rfl
    · rfl
  cases e <;> simp only <;> repeat' (first | split | exact abortTx_mc.1 | exact commitTx_mc.1 | rfl)
  all_goals first
    | exact abortTx_mc.1
    | exact commitTx_mc.1.trans abortTx_mc.1
    | exact commitTx_mc.1
    | rfl

omit [Backend] in
theorem skipScript_sub {m : List Step} {s} (h : s ∈ skipScript m) : s ∈ m := by
  induction m with
  | nil => exact h
  | cons a m ih =>
    cases a with
    | run i => exact .tail _ (ih h)
    | _ => exact h

theorem runStep_main {p o w s} {s'} (h : s' ∈ (runStep p o w s).main) : s' ∈ w.main := by
  cases s with
  | run i =>
    cases i with
    | throw => exact skipScript_sub h
    | _ =>
      simp only [runStep, runInstr] at h
      repeat' split at h
      all_goals first | exact h | (rw [abortTx_mc.1] at h; exact h) | (rw [commitTx_mc.1] at h; exact h)
  | cleanup => exact h
  | after t e => have : (runStep p o w (.after t e)).main = w.main := afterEvent_main
                 rw [this] at h; exact h

theorem handler_run {p r b s} (h : s ∈ handler p r b) : ∃ i, s = .run i := by
  unfold handler at h; split at h
  · cases h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; exact ⟨i, rfl⟩

theorem dispatching_of_shape {w : World} {t e} (hs : Shape w.main) (h : Step.after t e ∈ w.main) : dispatching w t = e := by
  unfold dispatching
  generalize w.main = m at hs h
  induction hs with
  | nil => cases h
  | after t' e' => simp at h; obtain ⟨rfl, rfl⟩ := h; simp
  | cleanup => simp at h
  | cleanupAfter t' e' => simp at h; obtain ⟨rfl, rfl⟩ := h; simp
  | run i _ _ ih => simp at h; simpa using ih h

/-- During an error event's dispatch, its transaction is in `Disp` or `Gone`. -/
def DispOk (w : World) : Prop :=
  ∀ t e, Step.after t (some e) ∈ w.main → ∃ x, w.tx t = some x ∧
    (Disp x (w.tasksOf t) (w.endingsOf t) ∨ Gone x (w.tasksOf t) (w.endingsOf t))

/-- The start of an error event's dispatch. -/
theorem disp_deliver {p o w x r e} (hf : o.failureDooms = true) (hj : JInv p o w) (hx : w.tx x.id = some x)
    (hd : Task.deliver x.id r (.err e) ∈ w.tasksOf x.id) {T'} (hT : ∀ a ∈ T', a ∈ w.tasksOf x.id) :
    Disp (x.delivered r) T' (w.endingsOf x.id) := by
  have k := hj.inv.tx _ _ hx
  have b := hj.books _ _ hx
  have od := hj.ord _ _ hx
  obtain ⟨-, hdead, q, hq, -, hres⟩ := b.deliver _ _ hd
  have hst : x.started = true := by
    cases h : x.started
    · exact absurd hd ((k.notStarted h).2 r _)
    · rfl
  have hcl : x.cleanup = false := by
    cases h : x.cleanup
    · rfl
    · exact absurd (k.newNotStarted h) (by simp [hst])
  have hL : Ev.complete x.id ∉ w.endingsOf x.id := fun h => od.2 h r _ hd
  have hfin : x.st ≠ .finished := fun h => by
    rcases b.finished h with h | ⟨h, -⟩
    · simp [h] at hdead
    · exact hL h
  have hdoom : x.st = .committing → x.doomed.isSome := fun h => k.dooms hf h q hq e hres
  have hT : Task.complete x.id ∉ w.tasksOf x.id := fun hc => by
    obtain ⟨h1, -, h3⟩ := k.completed (.inl hc)
    rcases h3 with ⟨-, h | h⟩ | ⟨h, h', -⟩
    · simp [h1] at hdoom; exact hdoom h
    · exact hfin h
    · simp [h] at hq
  refine ⟨hcl, hst, fun h => hT (hT' _ h), hL, ?_⟩
  · simp only [Tx.delivered]
    cases h : x.st <;> simp_all
where hT' := hT

theorem dispOk_step {p o w w'} (he : o.eventDooms = true) (hf : o.failureDooms = true) (hj : JInv p o w) (hd : DispOk w)
    (hw : w' ∈ next p o w) : DispOk w' := by
  intro t e hm'
  have g := good_next hj.inv hw
  by_cases hm : Step.after t (some e) ∈ w.main
  · obtain ⟨x, hx, hdg⟩ := hd t e hm
    obtain ⟨x', hx', -, a⟩ := g.act t x hx
    have hE : dispatching w' x.id = some e := by rw [tx_id hx]; exact dispatching_of_shape g.shape hm'
    rw [hE] at a
    refine ⟨x', hx', ?_⟩
    rcases hdg with h | h
    · exact h.act he a
    · exact .inr (h.act a)
  rcases next_cases.1 hw with ⟨s, main, hmain, rfl⟩ | ⟨hmain, a, tasks, ht, rfl⟩ | ⟨y, hy, hb⟩
  · rw [hmain] at hm; exact absurd (.tail _ (runStep_main hm')) hm
  · cases a with
    | deliver t' r res =>
      simp only [runTask] at hm'
      have hm'' : Step.after t (some e) ∈ handler p r (match res with | .err e => (Ev.error r e, some e) | v => (Ev.success r v, none)).2.isSome ++
          [.cleanup, .after t' (match res with | .err e => (Ev.error r e, some e) | v => (Ev.success r v, none)).2] := by
        cases res <;> exact hm'
      simp only [List.mem_append, List.mem_cons] at hm''
      rcases hm'' with h | h | h | h
      · obtain ⟨i, hi⟩ := handler_run h; cases hi
      · cases h
      · obtain ⟨rfl, h⟩ := Step.after.inj h
        cases res with
        | err e' =>
          cases h
          have hd0 : Task.deliver t r (.err e) ∈ w.tasksOf t := by simp [World.tasksOf, ht, Task.about]
          cases hx : w.tx t with
          | none => simp [(hj.inv.absent t hx).1] at hd0
          | some x =>
            cases tx_id hx
            have hx' := tx_setTx_some (w := { w with tasks }) (t' := x.id) (f := fun x : Tx => { x with reqs := x.reqs.filter (·.id ≠ r), st := if x.st = .inactive then .active else x.st }) hx (by intro _; rfl)
            simp only [ite_true] at hx'
            refine ⟨x.delivered r, hx', .inl ?_⟩
            have hTs : World.tasksOf { (World.setTx { w with tasks } x.id fun x => { x with reqs := x.reqs.filter (·.id ≠ r), st := if x.st = .inactive then .active else x.st }).say (.error r e) with threw := false, canceled := false, main := handler p r true ++ [.cleanup, .after x.id (some e)] } x.id = tasks.filter (Task.about x.id) := rfl
            have hLs : World.endingsOf { (World.setTx { w with tasks } x.id fun x => { x with reqs := x.reqs.filter (·.id ≠ r), st := if x.st = .inactive then .active else x.st }).say (.error r e) with threw := false, canceled := false, main := handler p r true ++ [.cleanup, .after x.id (some e)] } x.id = w.endingsOf x.id := by
              simp [World.endingsOf, World.say, isEnding]
            show Disp (x.delivered r) (World.tasksOf { (World.setTx { w with tasks } x.id fun x => { x with reqs := x.reqs.filter (·.id ≠ r), st := if x.st = .inactive then .active else x.st }).say (.error r e) with threw := false, canceled := false, main := handler p r true ++ [.cleanup, .after x.id (some e)] } x.id) (World.endingsOf { (World.setTx { w with tasks } x.id fun x => { x with reqs := x.reqs.filter (·.id ≠ r), st := if x.st = .inactive then .active else x.st }).say (.error r e) with threw := false, canceled := false, main := handler p r true ++ [.cleanup, .after x.id (some e)] } x.id)
            rw [hTs, hLs]
            exact disp_deliver hf hj hx hd0 (fun a ha => by simp only [World.tasksOf, ht, List.filter_cons] at ha ⊢; split <;> simp_all)
        | ok => cases h
        | value v => cases h
      · cases h
    | start t' => simp [runTask, hmain] at hm'
    | aborted r =>
      simp only [runTask, List.mem_append, List.mem_cons] at hm'
      rcases hm' with h | h | h
      · obtain ⟨i, hi⟩ := handler_run h; cases hi
      · cases h
      · cases h
    | complete t' => simp [runTask, World.say, hmain] at hm'
    | abortEvent t' e' => simp [runTask, World.say, hmain] at hm'
  · rw [(background_mc hb).1] at hm'; exact absurd hm' hm

theorem Reachable.dispOk {p o stores w} (he : o.eventDooms = true) (hf : o.failureDooms = true) (h : Reachable p o stores w) :
    DispOk w := by
  induction h with
  | init =>
    intro t e hm
    simp only [Tx.init, List.mem_append, List.mem_map, List.mem_singleton] at hm
    rcases hm with ⟨i, -, h⟩ | h <;> cases h
  | step hr hw ih => exact dispOk_step he hf hr.jinv ih hw

/-- The end of the dispatch, when nobody called `preventDefault()`. -/
theorem after_gone {o} {w : World} {t e main x} (hc : w.canceled = false) (hx : w.tx t = some x)
    (h : Disp x (w.tasksOf t) (w.endingsOf t) ∨ Gone x (w.tasksOf t) (w.endingsOf t)) :
    let w' := afterEvent o { w with main } t (some e)
    ∃ x', w'.tx t = some x' ∧ Gone x' (w'.tasksOf t) (w'.endingsOf t) := by
  have hx0 : ({ w with main } : World).tx t = some x := hx
  have hT : ({ w with main } : World).tasksOf t = w.tasksOf t := rfl
  have hL : ({ w with main } : World).endingsOf t = w.endingsOf t := rfl
  cases tx_id hx
  have hg : Gone x (w.tasksOf x.id) (w.endingsOf x.id) ∨ (Disp x (w.tasksOf x.id) (w.endingsOf x.id) ∧ x.st = .active) ∨
      (Disp x (w.tasksOf x.id) (w.endingsOf x.id) ∧ x.st = .committing ∧ x.pending.isSome) := by
    rcases h with ⟨h1, h2, h3, h4, h5⟩ | h
    · rcases h5 with h5 | h5 | ⟨h5, h6 | h6⟩
      · exact .inr (.inl ⟨⟨h1, h2, h3, h4, .inl h5⟩, h5⟩)
      · exact .inl ⟨h1, h3, h4, .inl h5⟩
      · exact .inl ⟨h1, h3, h4, .inr ⟨h5, h6⟩⟩
      · exact .inr (.inr ⟨⟨h1, h2, h3, h4, .inr (.inr ⟨h5, .inr h6⟩)⟩, h5, h6⟩)
    · exact .inl h
  simp only [afterEvent, hx0]
  rcases hg with hg | ⟨⟨h1, h2, h3, h4, -⟩, hs⟩ | ⟨⟨h1, h2, h3, h4, -⟩, hs, hp⟩
  · have hs : x.st ≠ .active := by
      rcases hg.2.2.2 with h | h
      · simp [h]
      · simp [h.1]
    rw [if_pos hs]
    split
    · exact ⟨x, hx0, hg⟩
    · refine ⟨_, tx_setTx_some (w := { w with main }) hx0 (by intro _; rfl) |>.trans (ite_eq_left rfl), ?_⟩
      obtain ⟨g1, g2, g3, g4⟩ := hg
      refine ⟨g1, g2, g3, ?_⟩
      simp only [hc]
      rcases g4 with g4 | g4
      · exact .inl g4
      · exact .inr ⟨g4.1, by cases x.doomed <;> simp⟩
  · rw [if_neg (by simp [hs])]
    let w1 := ({ w with main } : World).setTx x.id fun x => { x with st := .inactive }
    have hx1 : w1.tx x.id = some { x with st := .inactive } :=
      (tx_setTx_some (w := { w with main }) hx0 (by intro _; rfl)).trans (ite_eq_left rfl)
    have ab : ∀ e', ∃ x', (abortTx o w1 x.id e').tx x.id = some x' ∧
        Gone x' ((abortTx o w1 x.id e').tasksOf x.id) ((abortTx o w1 x.id e').endingsOf x.id) := fun e' => by
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abortTx_view o e' hx1 (by simp)
      refine ⟨_, (c4 x.id).trans (ite_eq_left rfl), h1, ?_, ?_, .inl rfl⟩
      · show Task.complete x.id ∉ _
        rw [c5, ite_eq_left rfl, complete_abortTasks]; exact h3
      · rw [c6]; exact h4
    split
    · exact ab _
    · rw [if_pos (by simp [World.setTx, hc])]; exact ab _
  · rw [if_pos (by simp [hs])]
    obtain ⟨e0, he0⟩ := Option.isSome_iff_exists.1 hp
    simp only [he0]
    refine ⟨_, tx_setTx_some (w := { w with main }) hx0 (by intro _; rfl) |>.trans (ite_eq_left rfl), h1, h3, h4, ?_⟩
    simp only [hc]
    exact .inr ⟨hs, by cases x.doomed <;> simp⟩

/-- **Part 3.** With the #242 rule and the fifth correction, a transaction whose error event nobody handled never
completes. -/
theorem unhandledAborts {o : Opts} (he : o.eventDooms = true) (hf : o.failureDooms = true) : UnhandledAborts o := by
  intro p stores w w' t e main hr hm hc hl
  have key : ∀ w', Later p o w w' → Reachable p o stores w' ∧ ∃ x, w'.tx t = some x ∧
      (Gone x (w'.tasksOf t) (w'.endingsOf t) ∨
       (w'.main = w.main ∧ w'.canceled = false ∧ (Disp x (w'.tasksOf t) (w'.endingsOf t) ∨ Gone x (w'.tasksOf t) (w'.endingsOf t)))) := by
    intro w' hl
    induction hl with
    | refl =>
      obtain ⟨x, hx, h⟩ := hr.dispOk he hf t e (by rw [hm]; exact .head _)
      exact ⟨hr, x, hx, .inr ⟨rfl, hc, h⟩⟩
    | @step w1 w2 _ hw ih =>
      obtain ⟨hr1, x, hx, h⟩ := ih
      have g := good_next hr1.inv hw
      refine ⟨hr1.step hw, ?_⟩
      rcases h with h | ⟨hm1, hc1, h⟩
      · obtain ⟨x', hx', -, a⟩ := g.act t x hx
        exact ⟨x', hx', .inl (h.act a)⟩
      rcases next_cases.1 hw with ⟨s, main', hmain, rfl⟩ | ⟨hmain, -⟩ | ⟨y, hy, hb⟩
      · rw [hm1, hm] at hmain
        obtain ⟨rfl, rfl⟩ := List.cons.inj hmain
        obtain ⟨x', hx', hg⟩ := after_gone (o := o) (main := main) (e := e) hc1 hx h
        exact ⟨x', hx', .inl hg⟩
      · rw [hm1, hm] at hmain; cases hmain
      · obtain ⟨b1, b2⟩ := background_mc hb
        obtain ⟨x', hx', -, a⟩ := g.act t x hx
        have hE : dispatching w2 x.id = some e := by
          rw [tx_id hx, dispatching, b1, hm1, hm]; simp
        rw [hE] at a
        refine ⟨x', hx', ?_⟩
        rcases h with h | h
        · rcases h.act he a with h' | h'
          · exact .inr ⟨b1.trans hm1, b2.trans hc1, .inl h'⟩
          · exact .inl h'
        · exact .inl (h.act a)
  obtain ⟨-, x, hx, h⟩ := key w' hl
  have : Ev.complete t ∉ w'.endingsOf t := by
    rcases h with h | ⟨-, -, h | h⟩
    · exact (tx_id hx) ▸ h.2.2.1
    · exact (tx_id hx) ▸ h.2.2.2.1
    · exact (tx_id hx) ▸ h.2.2.1
  intro hc'; exact this (List.mem_filter.2 ⟨hc', by simp [isEnding]⟩)

theorem corrected_unhandledAborts : UnhandledAborts corrected := unhandledAborts rfl rfl

/-- **Part 3, the other reading** (that of the algorithm, and of Chromium and Firefox): an unhandled error aborts the
transaction only if it is still active when the dispatch ends; `commit()` in the handler counts as handling it. Then, for
any options, if the dispatch of an error event ends with nobody calling `preventDefault()` and the transaction still
active, it never completes. Neither `eventDooms` nor `failureDooms` is needed. -/
theorem unhandledAborts_active {o : Opts} {p stores w w' t e main x} (hr : Reachable p o stores w)
    (hm : w.main = .after t (some e) :: main) (hc : w.canceled = false) (hx : w.tx t = some x)
    (hs : x.st = .active) (hst : x.started = true)
    (hl : Later p o (runStep p o { w with main } (.after t (some e))) w') : Ev.complete t ∉ w'.log := by
  have k := hr.inv.tx t x hx
  have hid := tx_id hx
  subst hid
  have hnc : ∀ (c : Task.complete x.id ∈ w.tasksOf x.id ∨ Ev.complete x.id ∈ w.endingsOf x.id), False := by
    intro c
    rcases (k.completed c).2.2 with ⟨-, h | h⟩ | ⟨-, -, h⟩ <;> simp_all
  have hcl : x.cleanup = false := by
    cases e : x.cleanup
    · rfl
    · simp [k.newNotStarted e] at hst
  have hD : Disp x (w.tasksOf x.id) (w.endingsOf x.id) := ⟨hcl, hst, fun c => hnc (.inl c), fun c => hnc (.inr c), .inl hs⟩
  obtain ⟨x1, hx1, hg⟩ := after_gone (o := o) (main := main) (e := e) hc hx (.inl hD)
  have hw1 : runStep p o { w with main } (.after x.id (some e)) ∈ next p o w := next_cases.2 (.inl ⟨_, _, hm, rfl⟩)
  have key : ∀ w', Later p o (runStep p o { w with main } (.after x.id (some e))) w' →
      Reachable p o stores w' ∧ ∃ y, w'.tx x.id = some y ∧ Gone y (w'.tasksOf x.id) (w'.endingsOf x.id) := by
    intro w' hl
    induction hl with
    | refl => exact ⟨hr.step hw1, x1, hx1, hg⟩
    | step _ hw ih =>
      obtain ⟨hr1, y, hy, h⟩ := ih
      obtain ⟨y', hy', -, a⟩ := (good_next hr1.inv hw).act x.id y hy
      exact ⟨hr1.step hw, y', hy', h.act a⟩
  obtain ⟨-, y, hy, h⟩ := key w' hl
  intro c; exact ((tx_id hy) ▸ h.2.2.1) (List.mem_filter.2 ⟨c, by simp [isEnding]⟩)

#print axioms unhandledAborts_active
#print axioms Reachable.dispOk
#print axioms unhandledAborts
end Idb.Tx
