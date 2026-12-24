module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls03
public import Proofs.Simulation.Calls04

/-! The functions that both runs of the query and of the mandatory analysis call, part 5 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.astep.try_need_in_order_loop.body
  Lemma.eval.query.astep.try_need_in_order_loop
  Lemma.eval.query.astep.try_need_in_order
  Lemma.eval.query.astep.lists.try_elementwise
  Lemma.eval.query.astep.lists.find_conditions_loop.body
  Lemma.eval.query.astep.lists.find_conditions_loop
  Lemma.eval.query.astep.lists.find_conditions
  Lemma.eval.query.astep.lists.try_forced_of
  Lemma.eval.query.astep.lists.find_candidates_loop.body
  Lemma.eval.query.astep.lists.find_candidates_loop
  Lemma.eval.query.astep.lists.find_candidates
  Lemma.eval.query.astep.lists.find_results_loop.body
  Lemma.eval.query.astep.lists.find_results_loop
  Lemma.eval.query.astep.lists.find_results
  Lemma.eval.query.astep.lists.try_find
  Lemma.eval.query.astep.lists.try_quantifier
  Lemma.eval.query.astep.lists.over_list
  Lemma.eval.query.astep.lists.over_lists_loop.body
  Lemma.eval.query.astep.lists.over_lists_loop
  Lemma.eval.query.astep.lists.over_lists
  Lemma.eval.query.astep.lists.try_body_operator
  Lemma.eval.query.astep.lists.end_of
  Lemma.eval.query.astep.lists.ends_of_loop.body
  Lemma.eval.query.astep.lists.ends_of_loop
  Lemma.eval.query.astep.lists.ends_of
  Lemma.eval.query.astep.lists.try_end
  Lemma.eval.keyed.try_key_place
  Lemma.eval.query.astep.lists.key_places_loop.body
  Lemma.eval.query.astep.lists.key_places_loop
  Lemma.eval.query.astep.lists.key_places
  Lemma.eval.query.astep.lists.reps_in_order_loop.body
  Lemma.eval.query.astep.lists.reps_in_order_loop
  Lemma.eval.query.astep.lists.reps_in_order
  Lemma.eval.query.astep.lists.instance_keys_loop1.body
  Lemma.eval.query.astep.lists.instance_keys_loop1
  Lemma.eval.query.astep.lists.instance_keys
  Lemma.eval.query.astep.lists.instance_candidates_loop.body
  Lemma.eval.query.astep.lists.instance_candidates_loop
  Lemma.eval.query.astep.lists.instance_candidates
  Lemma.eval.query.astep.lists.element_keys
  Lemma.eval.query.astep.lists.keys_of_list_loop.body
  Lemma.eval.query.astep.lists.keys_of_list_loop
  Lemma.eval.query.astep.lists.keys_of_list
