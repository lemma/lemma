module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls03
public import Proofs.Simulation.Calls06
public import Proofs.Simulation.Calls11

/-! The functions that both runs of the query and of the mandatory analysis call, part 12 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.math.naturals.try_scale
  Lemma.math.naturals.try_divide_long
  Lemma.math.naturals.try_divide
  Lemma.eval.query.hnf.try_divide
  Lemma.eval.query.hnf.try_multiply
  Lemma.eval.query.hnf.try_negate
  Lemma.eval.query.hnf.try_add
  Lemma.eval.query.hnf.try_subtract
  Lemma.eval.query.hnf.difference_at
  Lemma.eval.query.hnf.minus_multiple_loop.body
  Lemma.eval.query.hnf.minus_multiple_loop
  Lemma.eval.query.hnf.minus_multiple
  Lemma.eval.query.hnf.euclid_loop.body
  Lemma.eval.query.hnf.euclid_loop
  Lemma.eval.query.hnf.euclid
  Lemma.eval.query.hnf.gather_row
  Lemma.eval.query.hnf.gather_loop.body
  Lemma.eval.query.hnf.gather_loop
  Lemma.eval.query.hnf.gather
  Lemma.eval.query.hnf.negated_loop.body
  Lemma.eval.query.hnf.negated_loop
  Lemma.eval.query.hnf.negated
  Lemma.eval.query.hnf.reduce_pivot
  Lemma.eval.query.hnf.reduced_above_loop.body
  Lemma.eval.query.hnf.reduced_above_loop
  Lemma.eval.query.hnf.reduced_above
  Lemma.eval.query.hnf.reduce_column
  Lemma.eval.query.hnf.try_hnf_loop.body
  Lemma.eval.query.hnf.try_hnf_loop
  Lemma.eval.query.hnf.try_hnf
  Lemma.eval.query.hnf.reduce_target
  Lemma.eval.query.hnf.try_reduces_loop.body
  Lemma.eval.query.hnf.try_reduces_loop
  Lemma.eval.query.hnf.try_reduces
  Lemma.eval.query.hnf.try_member
  Lemma.eval.query.graph.try_nameable_units
  Lemma.eval.query.world.World.try_keep_globals
  Lemma.eval.query.world.World.site_sizes_loop.body
  Lemma.eval.query.world.World.site_sizes_loop
  Lemma.eval.query.world.World.site_sizes
  Lemma.eval.query.world.try_push_reached_loop.body
  Lemma.eval.query.world.try_push_reached_loop
  Lemma.eval.query.world.try_push_reached
  Lemma.eval.query.world.World.global_apps_loop.body
  Lemma.eval.query.world.World.global_apps_loop
  Lemma.eval.query.world.World.global_apps
