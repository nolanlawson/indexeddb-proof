import Idb.DataProofs.Failures

/-! Only `propext`, `Classical.choice` and `Quot.sound` may be listed here. -/
open Idb.Data
-- 1. keys
#print axioms key_total_order
#print axioms cmp_self
#print axioms cmp_eq
#print axioms cmp_swap
#print axioms cmp_trans
-- 2. stores and indexes
#print axioms run_wellFormed
#print axioms finish_wellFormed
#print axioms finish_consistent
#print axioms empty_state_wellFormed
#print axioms unique_index_strict
#print axioms duplicate_subkeys_break_index
#print axioms put_records
-- 3. reads
#print axioms source_sorted
#print axioms source_store
#print axioms source_index
#print axioms get_lowest
#print axioms count_eq_getAll
#print axioms run_getAll
#print axioms getAll_unique_complete
-- 4. cursors
#print axioms cursor_step
#print axioms cursor_never_goes_back
#print axioms moves_recLt
#print axioms cursor_visits_all
#print axioms advance_eq_continues
-- 5. failures and generators
#print axioms failed_changes_nothing
#print axioms put_generator
#print axioms generator_only_by_writes
#print axioms generator_never_decreases
#print axioms text_advance_differs
