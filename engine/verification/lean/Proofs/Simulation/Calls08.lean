module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls02
public import Proofs.Simulation.Calls03
public import Proofs.Simulation.Calls04
public import Proofs.Simulation.Calls05
public import Proofs.Simulation.Calls07

/-! The functions that both runs of the query and of the mandatory analysis call, part 8 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.world.World.try_top_record
simulate Lemma.eval.query.world.World.pick_rules
  Lemma.eval.query.world.World.body_rules
  Lemma.eval.query.world.World.pending_read
  Lemma.eval.query.world.World.key_places_loop.body
  Lemma.eval.query.world.World.key_places_loop
  Lemma.eval.query.world.World.key_places
  Lemma.eval.query.world.World.key_reads_loop.body
  Lemma.eval.query.world.World.key_reads_loop
  Lemma.eval.query.world.World.key_reads
  Lemma.eval.query.world.World.key_rules_loop0.body
  Lemma.eval.query.world.World.key_rules_loop0
  Lemma.eval.query.world.World.key_rules_loop1.body
  Lemma.eval.query.world.World.key_rules_loop1
  Lemma.eval.query.world.World.key_rules
  Lemma.eval.query.world.World.add_from
  Lemma.eval.query.world.World.pass_elements_loop.body
  Lemma.eval.query.world.World.pass_elements_loop
  Lemma.eval.query.world.World.pass_elements
  Lemma.eval.query.world.World.rep
  Lemma.eval.query.world.World.member_element
  Lemma.eval.query.world.World.member_elements_loop.body
  Lemma.eval.query.world.World.member_elements_loop
  Lemma.eval.query.world.World.member_elements
  Lemma.eval.query.world.World.picked_elements_loop.body
  Lemma.eval.query.world.World.picked_elements_loop
  Lemma.eval.query.world.World.picked_elements
  Lemma.eval.query.world.World.end_element
  Lemma.eval.query.world.World.end_elements_loop0.body
  Lemma.eval.query.world.World.end_elements_loop0
  Lemma.eval.query.world.World.end_elements_loop1.body
  Lemma.eval.query.world.World.end_elements_loop1
  Lemma.eval.query.world.World.end_elements
  Lemma.eval.query.world.World.condition
  Lemma.eval.query.world.World.conditions_loop.body
  Lemma.eval.query.world.World.conditions_loop
  Lemma.eval.query.world.World.conditions
  Lemma.eval.query.world.World.found_elements_loop.body
  Lemma.eval.query.world.World.found_elements_loop
  Lemma.eval.query.world.World.found_elements
  Lemma.eval.query.world.World.found_in_lists_loop.body
  Lemma.eval.query.world.World.found_in_lists_loop
  Lemma.eval.query.world.World.found_in_lists
  Lemma.eval.query.world.World.find_elements
  Lemma.eval.query.world.World.late_add
  Lemma.eval.query.world.World.late_pending_loop.body
  Lemma.eval.query.world.World.late_pending_loop
