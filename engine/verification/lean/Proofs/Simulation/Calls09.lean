module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls01
public import Proofs.Simulation.Calls02
public import Proofs.Simulation.Calls03
public import Proofs.Simulation.Calls07
public import Proofs.Simulation.Calls08

/-! The functions that both runs of the query and of the mandatory analysis call, part 9 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.world.World.late_pending
  Lemma.eval.query.world.World.late_of_element
  Lemma.eval.query.world.World.late_of_pick
  Lemma.eval.query.world.World.late_of_member
  Lemma.eval.query.world.World.late_of_members_loop.body
  Lemma.eval.query.world.World.late_of_members_loop
  Lemma.eval.query.world.World.late_of_members
  Lemma.eval.query.world.World.late_elements
  Lemma.eval.query.world.World.elements
  Lemma.eval.query.world.World.rows_given
  Lemma.eval.query.world.World.add_family
  Lemma.eval.query.world.World.try_compute
  Lemma.eval.query.ways.Ways.try_places_loop.body
  Lemma.eval.query.ways.Ways.try_places_loop
  Lemma.eval.query.ways.Ways.try_places
  Lemma.eval.query.world.World.compare
  Lemma.eval.query.world.World.advance
  Lemma.eval.query.world.World.push_need
  Lemma.eval.query.world.World.push_needs_loop.body
  Lemma.eval.query.world.World.push_needs_loop
  Lemma.eval.query.world.World.push_needs
  Lemma.eval.query.world.World.round_step
  Lemma.eval.query.world.World.round_loop.body
  Lemma.eval.query.world.World.round_loop
  Lemma.eval.query.world.World.round
  Lemma.eval.query.world.World.round_place
  Lemma.eval.query.world.World.round_places_loop.body
  Lemma.eval.query.world.World.round_places_loop
  Lemma.eval.query.world.World.round_places
  Lemma.eval.query.world.World.open_round_loop.body
  Lemma.eval.query.world.World.open_round_loop
  Lemma.eval.query.world.World.open_round
  Lemma.eval.query.world.World.ensure_round
  Lemma.eval.query.world.World.try_ensure_loop.body
  Lemma.eval.query.world.World.try_ensure_loop
  Lemma.eval.query.world.World.try_ensure
  Lemma.eval.query.world.World.try_record
  Lemma.eval.query.world.World.try_dependencies
  Lemma.eval.query.world.World.changes
  Lemma.eval.query.machine.Machine.try_follows
  Lemma.eval.query.machine.Requireds.try_hold_loop.body
  Lemma.eval.query.machine.Requireds.try_hold_loop
  Lemma.eval.query.machine.Requireds.try_hold
  Lemma.eval.query.machine.KeySet.try_none
  Lemma.eval.query.machine.KeySet.try_copy
  Lemma.eval.query.machine.Requireds.try_get
  Lemma.eval.cells.try_positions_loop.body
