/-! One started transaction whose success handler runs `store.add(duplicate); tx.commit()`.
Port of `../antt-spike/src/Commit.antt`, plus a theorem about the fix that covers every schedule. -/
namespace Commit

inductive TxState | active | committing | finished deriving DecidableEq, Repr
inductive Outcome | pending | complete | aborted deriving DecidableEq, Repr
/-- `failed`: the operation gave a ConstraintError and nothing has looked at the state yet.
`processed`: its error event is queued. `delivered`: its error event has fired. -/
inductive Request | unplaced | placed | failed | processed | delivered deriving DecidableEq, Repr

structure World where
  tx : TxState
  req : Request
  outcome : Outcome
  deriving DecidableEq, Repr

inductive Move | handlerAdds | handlerCommits | engineRuns | engineReports | eventFires | commitLands
  deriving DecidableEq, Repr

/-- Who moves next. A move that isn't enabled does nothing. `fixed` adds one rule to the spec:
an error event that fires while the transaction is committing aborts it. -/
def move (fixed : Bool) (w : World) : Move → World
  | .handlerAdds => match w with
    | ⟨.active, .unplaced, o⟩ => ⟨.active, .placed, o⟩ | w => w
  | .handlerCommits => match w with
    | ⟨.active, r, o⟩ => ⟨.committing, r, o⟩ | w => w
  | .engineRuns => match w with
    | ⟨t, .placed, o⟩ => ⟨t, .failed, o⟩ | w => w
  | .engineReports => match w with
    | ⟨.committing, .failed, _⟩ => ⟨.finished, .delivered, .aborted⟩
    | ⟨.active, .failed, o⟩ => ⟨.active, .processed, o⟩ | w => w
  | .eventFires => match w with
    | ⟨.active, .processed, _⟩ => ⟨.finished, .delivered, .aborted⟩
    | ⟨.committing, .processed, o⟩ =>
      if fixed then ⟨.finished, .delivered, .aborted⟩ else ⟨.committing, .delivered, o⟩
    | w => w
  | .commitLands => match w with
    | ⟨.committing, .delivered, _⟩ => ⟨.finished, .delivered, .complete⟩ | w => w

def start : World := ⟨.active, .unplaced, .pending⟩
def run (fixed : Bool) (ms : List Move) : World := ms.foldl (move fixed) start

/-- The engine is slow: the operation fails after `commit()`. -/
theorem may_abort :
    (run false [.handlerAdds, .handlerCommits, .engineRuns, .engineReports]).outcome = .aborted := rfl

/-- The engine is fast: it fails between the handler's two statements. The failed write is forgiven. -/
theorem may_complete :
    (run false [.handlerAdds, .engineRuns, .engineReports, .handlerCommits, .eventFires, .commitLands]).outcome
      = .complete := rfl

def Safe (w : World) : Prop := w.outcome ≠ .complete ∧ (w.req = .delivered → w.tx = .finished)

theorem safe_move (w : World) (m : Move) (h : Safe w) : Safe (move true w m) := by
  obtain ⟨t, r, o⟩ := w
  cases t <;> cases r <;> cases o <;> cases m <;> simp_all [Safe, move]

/-- With the fix, NO schedule, of any length, lets the transaction complete. -/
theorem fixed_never_completes (ms : List Move) : (run true ms).outcome ≠ .complete := by
  have go : ∀ (ms : List Move) (w : World), Safe w → Safe (ms.foldl (move true) w) := by
    intro ms
    induction ms with
    | nil => exact fun _ h => h
    | cons m ms ih => exact fun w h => ih _ (safe_move w m h)
  exact (go ms start (by simp [Safe, start])).1

/-- For Node: moves as bytes 0–5, in the order `Move` lists them. Answers 0 pending, 1 complete, 2 aborted. -/
@[export idb_run]
def idbRun (fixed : UInt8) (moves : ByteArray) : UInt8 :=
  let decode : UInt8 → Move
    | 0 => .handlerAdds | 1 => .handlerCommits | 2 => .engineRuns
    | 3 => .engineReports | 4 => .eventFires | _ => .commitLands
  match (run (fixed != 0) (moves.toList.map decode)).outcome with
  | .pending => 0 | .complete => 1 | .aborted => 2

end Commit
#print axioms Commit.fixed_never_completes
