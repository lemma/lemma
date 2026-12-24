module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls01
public import Proofs.Simulation.Calls02
public import Proofs.Simulation.Calls03
public import Proofs.Simulation.Calls04
public import Proofs.Simulation.Dispatch

/-! The functions that both runs of the query and of the mandatory analysis call, part 7 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.world.run_astep_loop.body
  Lemma.eval.query.world.run_astep_loop
  Lemma.eval.query.world.run_astep
  Lemma.eval.query.world.try_astep
  Lemma.eval.query.world.World.try_late
  Lemma.eval.query.world.World.project_member
  Lemma.eval.query.world.World.late_project_loop.body
  Lemma.eval.query.world.World.late_project_loop
  Lemma.eval.query.world.World.late_project
  Lemma.eval.query.world.try_step_of
  Lemma.eval.query.world.try_insert_ids_loop.body
  Lemma.eval.query.world.try_insert_ids_loop
  Lemma.eval.query.world.try_insert_ids
  Lemma.eval.query.world.try_rule_inputs
  Lemma.eval.query.world.World.key_open
  Lemma.eval.query.world.World.try_supplies
  Lemma.eval.paths.Paths.know_value
  Lemma.eval.query.world.World.known_paths
  Lemma.eval.query.world.World.unsettled
  Lemma.eval.given.try_row
  Lemma.eval.query.astep.supplied_outcomes
  Lemma.eval.query.world.add_elements_loop.body
  Lemma.eval.query.world.add_elements_loop
  Lemma.eval.query.world.add_elements
  Lemma.eval.query.world.World.supplied_rules_loop.body
  Lemma.eval.query.world.World.supplied_rules_loop
  Lemma.eval.query.world.World.supplied_rules
  Lemma.eval.query.world.add_list_elements_loop.body
  Lemma.eval.query.world.add_list_elements_loop
  Lemma.eval.query.world.add_list_elements
  Lemma.eval.query.world.given_rows
  Lemma.eval.query.world.Elems.try_add
  Lemma.eval.query.world.World.fallback_elements
  Lemma.eval.query.world.World.given_rules
  Lemma.eval.query.world.World.late_rep
  Lemma.eval.query.world.World.late_outcomes_loop.body
  Lemma.eval.query.world.World.late_outcomes_loop
  Lemma.eval.query.world.World.late_outcomes
  Lemma.eval.query.world.World.elements_known_loop.body
  Lemma.eval.query.world.World.elements_known_loop
  Lemma.eval.query.world.World.elements_known
  Lemma.eval.query.world.World.force_rep
  Lemma.eval.query.world.World.by_elements_loop.body
  Lemma.eval.query.world.World.by_elements_loop
  Lemma.eval.query.world.World.by_elements
  Lemma.eval.query.world.World.element_rules
