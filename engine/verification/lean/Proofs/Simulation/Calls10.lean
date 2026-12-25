module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls01
public import Proofs.Simulation.Calls02
public import Proofs.Simulation.Calls09

/-! The functions that both runs of the query and of the mandatory analysis call, part 10 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.cells.try_positions_loop
  Lemma.eval.cells.try_positions
  Lemma.eval.query.machine.add_member
  Lemma.eval.query.machine.member_places_loop.body
  Lemma.eval.query.machine.member_places_loop
  Lemma.eval.query.machine.member_places
  Lemma.eval.query.machine.Requireds.try_lacking_loop.body
  Lemma.eval.query.machine.Requireds.try_lacking_loop
  Lemma.eval.query.machine.Requireds.try_lacking
  Lemma.eval.query.machine.try_meet_loop.body
  Lemma.eval.query.machine.try_meet_loop
  Lemma.eval.query.machine.try_meet
  Lemma.eval.query.machine.KeySet.try_inter
  Lemma.eval.query.machine.Requireds.try_inter_of_loop.body
  Lemma.eval.query.machine.Requireds.try_inter_of_loop
  Lemma.eval.query.machine.Requireds.try_inter_of
  Lemma.eval.query.machine.KeySet.try_union
  Lemma.eval.query.machine.Requireds.try_project_set
  Lemma.eval.query.machine.Requireds.try_branch_set
  Lemma.eval.query.machine.Requireds.try_choose_set_loop.body
  Lemma.eval.query.machine.Requireds.try_choose_set_loop
  Lemma.eval.query.machine.Requireds.try_choose_set
  Lemma.eval.query.machine.Requireds.try_form_set
  Lemma.eval.query.machine.try_strict_parts_loop.body
  Lemma.eval.query.machine.try_strict_parts_loop
  Lemma.eval.query.machine.append_parts_loop.body
  Lemma.eval.query.machine.append_parts_loop
  Lemma.eval.query.machine.append_parts
  Lemma.eval.query.machine.try_strict_parts
  Lemma.eval.query.machine.Requireds.try_union_of_loop.body
  Lemma.eval.query.machine.Requireds.try_union_of_loop
  Lemma.eval.query.machine.Requireds.try_union_of
  Lemma.eval.query.machine.Requireds.try_compute
  Lemma.eval.query.machine.try_possible
  Lemma.eval.query.machine.Requireds.try_advance
  Lemma.eval.query.machine.try_push_needs_loop.body
  Lemma.eval.query.machine.try_push_needs_loop
  Lemma.eval.query.machine.try_push_needs
  Lemma.eval.query.machine.try_required_step
  Lemma.eval.query.machine.try_required_round_loop.body
  Lemma.eval.query.machine.try_required_round_loop
  Lemma.eval.query.machine.try_required_round
  Lemma.eval.query.machine.try_solve_loop.body
  Lemma.eval.query.machine.try_solve_loop
  Lemma.eval.query.machine.try_solve
  Lemma.eval.query.world.World.try_reads_of
