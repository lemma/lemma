module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls01

/-! The functions that both runs of the query and of the mandatory analysis call, part 2 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.context.Ctx.try_factors_dimension_loop
  Lemma.eval.context.Ctx.try_factors_dimension
  Lemma.eval.given.try_shape_leaf
  Lemma.eval.given.try_shape_elem
  Lemma.eval.given.try_shape_list_loop.body
  Lemma.eval.given.try_shape_list_loop
  Lemma.eval.given.try_shape_list
  Lemma.eval.given.try_shape_top
  Lemma.eval.given.application_at
  Lemma.eval.given.row_of
  Lemma.eval.paths.NamedPaths.follow
  Lemma.eval.paths.NamedPaths.find_loop0.body
  Lemma.eval.paths.NamedPaths.find_loop0
  Lemma.eval.paths.NamedPaths.find_loop1.body
  Lemma.eval.paths.NamedPaths.find_loop1
  Lemma.eval.paths.NamedPaths.find
  Lemma.eval.paths.NamedPaths.reads_to
  Lemma.eval.paths.NamedPaths.find_known_loop.body
  Lemma.eval.paths.NamedPaths.find_known_loop
  Lemma.eval.paths.NamedPaths.find_known
  Lemma.eval.paths.NamedPaths.try_known_value
  Lemma.eval.paths.NamedPaths.follow_round
  Lemma.eval.paths.follow_rounds_loop.body
  Lemma.eval.paths.follow_rounds_loop
  Lemma.eval.paths.follow_rounds
  Lemma.eval.paths.add_met_loop.body
  Lemma.eval.paths.add_met_loop
  Lemma.eval.paths.add_met
  Lemma.eval.paths.met_on_loop.body
  Lemma.eval.paths.met_on_loop
  Lemma.eval.paths.met_on
  Lemma.eval.paths.try_follow_alone
  Lemma.eval.query.world.append_named_loop.body
  Lemma.eval.query.world.append_named_loop
  Lemma.eval.query.world.append_named
  Lemma.eval.query.world.try_named_loop.body
  Lemma.eval.query.world.try_named_loop
  Lemma.eval.query.world.try_named
  Lemma.eval.query.world.World.try_rule_id
  Lemma.eval.query.world.World.copy_record
  Lemma.eval.query.world.World.try_recall
  Lemma.eval.query.world.try_insts_of_loop.body
  Lemma.eval.query.world.try_insts_of_loop
  Lemma.eval.query.world.try_insts_of
