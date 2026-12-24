module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls03

/-! The functions that both runs of the query and of the mandatory analysis call, part 4 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.astep.search_memo
  Lemma.eval.query.astep.push_items_loop.body
  Lemma.eval.query.astep.push_items_loop
  Lemma.eval.query.astep.push_items
  Lemma.eval.query.astep.push_values
  Lemma.eval.query.astep.push_witnesses
  Lemma.eval.query.astep.try_witnesses
  Lemma.eval.query.astep.remaining_needs_loop.body
  Lemma.eval.query.astep.remaining_needs_loop
  Lemma.eval.query.astep.remaining_needs
  Lemma.eval.query.astep.try_search_loop.body
  Lemma.eval.query.astep.try_search_loop
  Lemma.eval.query.astep.try_search
  Lemma.eval.query.astep.project_places_loop.body
  Lemma.eval.query.astep.project_places_loop
  Lemma.eval.query.astep.project_places
  Lemma.eval.query.astep.try_need_all_loop.body
  Lemma.eval.query.astep.try_need_all_loop
  Lemma.eval.query.astep.try_need_all
  Lemma.eval.query.astep.Gathered.try_join_rep
  Lemma.eval.query.astep.project_results_loop.body
  Lemma.eval.query.astep.project_results_loop
  Lemma.eval.query.astep.project_results
  Lemma.eval.query.astep.try_abstract_member
  Lemma.eval.query.astep.Gathered.try_join
  Lemma.eval.query.astep.try_distinct_loop.body
  Lemma.eval.query.astep.try_distinct_loop
  Lemma.eval.query.astep.try_distinct
  Lemma.eval.query.astep.lists.rep_copy
  Lemma.eval.query.astep.lists.junction_operands_loop.body
  Lemma.eval.query.astep.lists.junction_operands_loop
  Lemma.eval.query.astep.lists.junction_operands
  Lemma.eval.query.astep.lists.junction_boolean
  Lemma.eval.query.astep.lists.junction_results_loop.body
  Lemma.eval.query.astep.lists.junction_results_loop
  Lemma.eval.query.astep.lists.junction_results
  Lemma.eval.query.astep.lists.try_junction
  Lemma.eval.query.astep.try_and_or
  Lemma.eval.query.astep.lists.violation_rep
  Lemma.eval.cells.try_element
  Lemma.eval.query.astep.lists.try_element_places_loop.body
  Lemma.eval.query.astep.lists.try_element_places_loop
  Lemma.eval.query.astep.lists.try_element_places
