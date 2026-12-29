module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls03
public import Proofs.Simulation.Calls04
public import Proofs.Simulation.Calls05

/-! The functions that both runs of the query and of the mandatory analysis call, part 6 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.astep.lists.keys_of_lists_loop.body
  Lemma.eval.query.astep.lists.keys_of_lists_loop
  Lemma.eval.query.astep.lists.keys_of_lists
  Lemma.eval.query.astep.lists.top_reading
  Lemma.eval.query.astep.lists.first_outcomes_loop.body
  Lemma.eval.query.astep.lists.first_outcomes_loop
  Lemma.eval.query.astep.lists.first_outcomes
  Lemma.eval.query.astep.lists.request_row_keys_loop.body
  Lemma.eval.query.astep.lists.request_row_keys_loop
  Lemma.eval.query.astep.lists.request_row_keys
  Lemma.eval.query.astep.lists.try_keyed
  Lemma.eval.query.astep.lists.lookup_keys_loop0.body
  Lemma.eval.query.astep.lists.lookup_keys_loop0
  Lemma.eval.query.astep.lists.lookup_keys
  Lemma.math.naturals.try_copy
  Lemma.eval.heap.Heap.try_rational
  Lemma.math.naturals.try_from_u128
  Lemma.math.rationals.try_small_parts
  Lemma.math.rationals.try_compare_magnitudes
  Lemma.math.rationals.try_compare_parts
  Lemma.math.rationals.try_compare
  Lemma.eval.orders.try_op_cmp
  Lemma.eval.query.decide.raise_lower
  Lemma.eval.query.decide.lower_candidate_loop.body
  Lemma.eval.query.decide.lower_candidate_loop
  Lemma.eval.query.decide.lower_candidate
  Lemma.eval.lists.try_membership
  Lemma.eval.keyed.matches_value
  Lemma.eval.query.decide.all_match_loop.body
  Lemma.eval.query.decide.all_match_loop
  Lemma.eval.query.decide.all_match
  Lemma.eval.query.decide.place_matches
  Lemma.eval.query.decide.lookup_row_loop.body
  Lemma.eval.query.decide.lookup_row_loop
  Lemma.eval.query.decide.lookup_row
  Lemma.eval.query.astep.lists.matching_rows_loop.body
  Lemma.eval.query.astep.lists.matching_rows_loop
  Lemma.eval.query.astep.lists.matching_rows
  Lemma.eval.query.astep.lists.lookup_candidates_loop.body
  Lemma.eval.query.astep.lists.lookup_candidates_loop
  Lemma.eval.query.astep.lists.lookup_candidates
  Lemma.eval.query.astep.lists.lookup_decision
  Lemma.eval.query.astep.lists.try_lookup
  Lemma.eval.query.astep.finish_fold
  Lemma.eval.query.astep.try_strict_fold
  Lemma.eval.query.astep.try_abstract_step
