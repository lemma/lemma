module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls01
public import Proofs.Simulation.Calls03
public import Proofs.Simulation.Calls09
public import Proofs.Simulation.Calls11
public import Proofs.Simulation.Calls12

/-! The functions that both runs of the query and of the mandatory analysis call, part 13 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.world.World.lead_rows
  Lemma.eval.query.world.World.first_rows
  Lemma.eval.query.world.World.global_rows
  Lemma.eval.query.world.World.global_member_rows_loop.body
  Lemma.eval.query.world.World.global_member_rows_loop
  Lemma.eval.query.world.World.global_member_rows
  Lemma.eval.query.world.World.try_global_children
  Lemma.eval.query.world.World.global_step_loop.body
  Lemma.eval.query.world.World.global_step_loop
  Lemma.eval.query.world.World.global_step
  Lemma.eval.query.world.try_global_steps_loop.body
  Lemma.eval.query.world.try_global_steps_loop
  Lemma.eval.query.world.try_global_steps
  Lemma.eval.query.world.World.try_global_walk_loop.body
  Lemma.eval.query.world.World.try_global_walk_loop
  Lemma.eval.query.world.World.try_global_walk
  Lemma.eval.query.world.try_own_reads_loop.body
  Lemma.eval.query.world.try_own_reads_loop
  Lemma.eval.query.world.try_own_reads
  Lemma.eval.query.world.try_step_reads_loop.body
  Lemma.eval.query.world.try_step_reads_loop
  Lemma.eval.query.world.try_step_reads
  Lemma.eval.query.world.World.try_unit_places
  Lemma.eval.query.world.World.try_global_reads
  Lemma.eval.query.machine.Machine.visit
  Lemma.eval.query.machine.Machine.finish_loop.body
  Lemma.eval.query.machine.Machine.finish_loop
  Lemma.eval.query.machine.Machine.finish
  Lemma.eval.query.machine.try_viable_pending
  Lemma.eval.query.conditions.Answers.widening
  Lemma.eval.query.conditions.member
  Lemma.eval.query.conditions.forwarding
  Lemma.eval.query.conditions.anchors_loop.body
  Lemma.eval.query.conditions.anchors_loop
  Lemma.eval.query.conditions.anchors
  Lemma.eval.query.conditions.Occurrences.record
  Lemma.eval.query.conditions.Answers.guards_loop.body
  Lemma.eval.query.conditions.Answers.guards_loop
  Lemma.eval.query.conditions.Answers.guards
  Lemma.eval.query.conditions.free_at
  Lemma.eval.query.conditions.label_free_loop.body
  Lemma.eval.query.conditions.label_free_loop
  Lemma.eval.query.conditions.label_free
  Lemma.eval.query.conditions.flags_loop.body
  Lemma.eval.query.conditions.flags_loop
  Lemma.eval.query.conditions.flags
