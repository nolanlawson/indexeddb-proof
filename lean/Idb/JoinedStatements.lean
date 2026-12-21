import Idb.Statements
/-! # What is claimed about transactions and their data together

"All or nothing" in three parts (`research/OPTION-1.md`). Part 1, that every index matches its store, is about the real
stores only, and is stated in `Idb/JoinedProofs/Main.lean`. The other two make sense for any stores, and are here. -/
namespace Idb.Tx
variable [Backend]

/-- Perform requests one after another, with nothing else going on: no transactions, events or tasks. Gives the stores
and each request's result. -/
def replay (p : Prog) (S : Stores) : List Nat → Stores × List (Nat × Res)
  | [] => (S, [])
  | r :: rs =>
    match p.reqs[r]? with
    | none => replay p S rs
    | some d =>
      let (s, res) := Backend.perform d.store d.op (getStore S d.store)
      let (S', out) := replay p (setStore S d.store s) rs
      (S', (r, res) :: out)

/-- The transactions that got a complete event, in the order in which they were created. -/
def World.completed (w : World) : List Nat := (w.txs.map (·.id)).filter fun t => w.log.any fun | .complete t' => t' = t | _ => false

/-- The requests placed against a transaction, in order. -/
def World.requestsOf (p : Prog) (w : World) (t : Nat) : List Nat :=
  w.placed.reverse.filter fun r => (p.reqs[r]?).any (·.tx = t)

/-- The requests of the completed transactions, one transaction after another. -/
def World.serial (p : Prog) (w : World) : List Nat := w.completed.flatMap (w.requestsOf p)

/-- **Part 2.** When all transactions have finished, the data is what the completed transactions give when they run one
after another, in the order of their creation, with nothing else going on: the others leave nothing behind. And the
events of the completed ones reported exactly the results of that serial run. -/
def AddsUp (o : Opts) : Prop :=
  ∀ p stores w, p.Scoped → Reachable p o stores w → (∀ x ∈ w.txs, x.st = .finished) →
    (∀ n, getStore w.stores n = getStore (replay p stores (w.serial p)).1 n) ∧
    ∀ r ∈ w.serial p,
      (∀ res, Ev.success r res ∈ w.log → (r, res) ∈ (replay p stores (w.serial p)).2) ∧
      (∀ e, Ev.error r e ∈ w.log → (r, .err e) ∈ (replay p stores (w.serial p)).2)

/-- **Part 3.** If an error event at a request of transaction `t` was dispatched, and at the end of the dispatch nobody
has called `preventDefault()`, then `t` never completes. (`FailureAborts` is about the requests that failed before
`commit()` and whose event had not been fired by then.) -/
def UnhandledAborts (o : Opts) : Prop :=
  ∀ p stores w w' t e main, Reachable p o stores w → w.main = .after t (some e) :: main → w.canceled = false →
    Later p o w w' → Ev.complete t ∉ w'.log

/-- The two ways of undoing, putting back a copy and undoing each recorded change, allow the same worlds. -/
def SameUndo (o : Opts) : Prop :=
  ∀ p stores w, p.Scoped → (stores.map (·.1)).Nodup →
    (Reachable p { o with undoLog := true } stores w ↔ Reachable p { o with undoLog := false } stores w)

/-- `amended`, and `commit()` in an error handler no longer cancels the abort. -/
def corrected : Opts := { amended with eventDooms := true }

end Idb.Tx
