module
public import Proofs.Simulation.Sites

/-! The functions that both runs of the query and of the mandatory analysis call, part 1 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.table.PlaceTable.try_new
  Lemma.eval.query.ways.Ways.try_add
  Lemma.eval.query.ways.Ways.try_new
  Lemma.eval.query.world.World.try_new
  Lemma.eval.query.machine.Machine.try_new
  Lemma.eval.query.world.World.try_id
  Lemma.eval.query.ways.NeedStack.pad_loop.body
  Lemma.eval.query.ways.NeedStack.pad_loop
  Lemma.eval.query.ways.NeedStack.pad
  Lemma.eval.query.ways.NeedStack.try_push
  Lemma.eval.request.push_items_loop.body
  Lemma.eval.request.push_items_loop
  Lemma.eval.request.push_items
  Lemma.eval.request.Request.walk_values_loop.body
  Lemma.eval.request.Request.walk_values_loop
  Lemma.eval.request.Request.walk_values
  Lemma.eval.request.Request.nested_room
  Lemma.eval.request.Request.try_tree_room
  Lemma.eval.request.Request.record_amount
  Lemma.eval.request.Request.amounts_of_item
  Lemma.eval.request.Request.scan_items_loop.body
  Lemma.eval.request.Request.scan_items_loop
  Lemma.eval.request.Request.scan_items
  Lemma.eval.request.Request.try_amounts
  Lemma.eval.paths.ascend_to_known_loop.body
  Lemma.eval.paths.ascend_to_known_loop
  Lemma.eval.paths.ascend_to_known
  Lemma.eval.paths.Paths.read_path_loop0.body
  Lemma.eval.paths.Paths.read_path_loop0
  Lemma.eval.paths.Paths.read_path_loop1.body
  Lemma.eval.paths.Paths.read_path_loop1
  Lemma.eval.paths.Paths.read_path
  Lemma.eval.paths.Paths.know
  Lemma.eval.paths.Paths.know_factors_loop.body
  Lemma.eval.paths.Paths.know_factors_loop
  Lemma.eval.paths.Paths.know_factors
  Lemma.eval.paths.Paths.know_amount
  Lemma.eval.paths.Paths.try_know_amounts_loop.body
  Lemma.eval.paths.Paths.try_know_amounts_loop
  Lemma.eval.paths.Paths.try_know_amounts
  Lemma.eval.given.try_measure_exponents
  Lemma.eval.context.Ctx.dimension_of_measure
  Lemma.eval.context.Ctx.try_factors_dimension_loop.body
