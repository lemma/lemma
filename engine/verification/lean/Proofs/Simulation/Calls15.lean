module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls01
public import Proofs.Simulation.Calls02
public import Proofs.Simulation.Calls07
public import Proofs.Simulation.Calls11
public import Proofs.Simulation.Calls12
public import Proofs.Simulation.Calls13
public import Proofs.Simulation.Calls14

/-! The functions that both runs of the query and of the mandatory analysis call, part 15 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.graph.GraphBuilder.try_kept_ends
  Lemma.eval.query.graph.GraphBuilder.try_finish
  Lemma.eval.query.graph.try_needed_graph
  Lemma.eval.query.machine.try_close
  Lemma.eval.query.graph.Consulted.try_new
  Lemma.eval.query.graph.try_own_end
  Lemma.eval.query.world.World.try_shape
  Lemma.eval.query.graph.try_push_row_keys_loop.body
  Lemma.eval.query.graph.try_push_row_keys_loop
  Lemma.eval.query.graph.try_push_row_keys
  Lemma.eval.query.graph.try_factor_row_keys_loop.body
  Lemma.eval.query.graph.try_factor_row_keys_loop
  Lemma.eval.query.graph.try_factor_row_keys
  Lemma.eval.query.graph.try_push_items_back_loop.body
  Lemma.eval.query.graph.try_push_items_back_loop
  Lemma.eval.query.graph.try_push_items_back
  Lemma.eval.query.graph.try_row_value
  Lemma.eval.query.graph.try_row_keys_loop.body
  Lemma.eval.query.graph.try_row_keys_loop
  Lemma.eval.query.graph.try_row_keys
  Lemma.eval.query.graph.GraphBuilder.try_chain
  Lemma.eval.query.graph.try_key_of_fallback
  Lemma.eval.query.graph.try_chain_key
  Lemma.eval.query.graph.try_chain_keys_loop.body
  Lemma.eval.query.graph.try_chain_keys_loop
  Lemma.eval.query.graph.try_chain_keys
  Lemma.eval.query.graph.try_supplied_rows
  Lemma.eval.query.graph.try_open_units
  Lemma.eval.query.graph.try_consults_rows
  Lemma.eval.query.graph.try_given_rows
  Lemma.eval.query.graph.try_givens_rows_loop.body
  Lemma.eval.query.graph.try_givens_rows_loop
  Lemma.eval.query.graph.try_givens_rows
  Lemma.eval.query.graph.SiteWalk.try_site_end
  Lemma.eval.query.graph.SiteWalk.try_after_label
  Lemma.eval.query.graph.SiteWalk.try_node_of
  Lemma.eval.query.graph.SiteWalk.try_link
  Lemma.eval.query.graph.SiteWalk.try_walk_loop.body
  Lemma.eval.query.graph.SiteWalk.try_walk_loop
  Lemma.eval.query.graph.SiteWalk.try_walk
  Lemma.eval.query.graph.SiteWalk.try_run_loop.body
  Lemma.eval.query.graph.SiteWalk.try_run_loop
  Lemma.eval.query.graph.SiteWalk.try_run
  Lemma.eval.query.graph.try_site_walk
  Lemma.eval.query.graph.try_reach_graph
  Lemma.eval.query.graph.KeyGraph.try_start
