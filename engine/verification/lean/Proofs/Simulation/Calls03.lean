module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls01
public import Proofs.Simulation.Calls02

/-! The functions that both runs of the query and of the mandatory analysis call, part 3 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.world.matching_applications_loop.body
  Lemma.eval.query.world.matching_applications_loop
  Lemma.eval.query.world.matching_applications
  Lemma.eval.query.world.try_app_children
  Lemma.eval.query.world.World.add_way
  Lemma.eval.query.world.World.state_of
  Lemma.eval.query.world.World.app_step
  Lemma.eval.query.world.World.try_rows_read
  Lemma.eval.query.world.World.try_rows_place
  Lemma.eval.query.world.World.try_insert_id
  Lemma.eval.query.world.World.try_forced_insts_loop.body
  Lemma.eval.query.world.World.try_forced_insts_loop
  Lemma.eval.query.world.World.try_forced_insts
  Lemma.eval.query.world.World.rows_of_element_loop.body
  Lemma.eval.query.world.World.rows_of_element_loop
  Lemma.eval.query.world.World.rows_of_element
  Lemma.eval.query.world.try_row_children_loop.body
  Lemma.eval.query.world.try_row_children_loop
  Lemma.eval.query.world.try_row_children
  Lemma.eval.query.world.World.row_step
  Lemma.eval.query.world.World.walk_step
  Lemma.eval.query.world.try_walk_loop0.body
  Lemma.eval.query.world.try_walk_loop0
  Lemma.eval.query.world.try_walk_loop1.body
  Lemma.eval.query.world.try_walk_loop1
  Lemma.eval.query.world.try_walk
  Lemma.eval.query.world.World.try_size_read
  Lemma.eval.query.world.World.try_unit_reads_of
  Lemma.eval.query.world.World.try_unit_ways_loop.body
  Lemma.eval.query.world.World.try_unit_ways_loop
  Lemma.eval.query.world.World.try_unit_ways
  Lemma.eval.query.world.World.try_named_by
  Lemma.eval.query.world.World.try_late_operand
  Lemma.eval.query.world.World.try_give_rep
  Lemma.eval.query.world.try_give_reps_loop.body
  Lemma.eval.query.world.try_give_reps_loop
  Lemma.eval.query.world.try_give_reps
  Lemma.eval.query.astep.Gathered.try_initial
  Lemma.eval.query.astep.Gathered.try_new
  Lemma.eval.query.astep.fold_places
  Lemma.eval.query.astep.try_fold_operands
  Lemma.eval.query.astep.search_memo_loop.body
  Lemma.eval.query.astep.search_memo_loop
