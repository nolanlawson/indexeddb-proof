/-! w3c/IndexedDB#480, `getAll*` on an index with `nextunique`, transcribed literally without `count`.
Records are just their index keys. `none` is what the spec gives no meaning to: reading past the end. -/
namespace GetAll

/-- `left` is rangeRecordsLength - i. -/
def loop : (left : Nat) → (all : List Nat) → (i : Nat) → (out : List Nat) → Option (List Nat)
  | 0, _, _, out => some out
  | left + 1, all, i, out => do
    let i := i + 1
    let here ← all[i]?
    let before ← all[i - 1]?
    loop left all i (if here = before then out else out ++ [here])

def literal (all : List Nat) : Option (List Nat) := loop all.length all 0 []

theorem ends (left : Nat) (all : List Nat) (i : Nat) (out : List Nat)
    (h : i + (left + 1) = all.length) : loop (left + 1) all i out = none := by
  induction left generalizing i out with
  | zero => simp [loop, List.getElem?_eq_none (show all.length ≤ i + 1 by omega)]
  | succ n ih =>
    rw [loop]
    simp only [Option.bind_eq_bind]
    cases all[i + 1]? <;> cases all[i + 1 - 1]? <;> simp
    exact ih _ _ (by omega)

theorem literal_always_fails (x : Nat) (xs : List Nat) : literal (x :: xs) = none :=
  ends xs.length (x :: xs) 0 [] (by simp)

end GetAll
#print axioms GetAll.literal_always_fails
