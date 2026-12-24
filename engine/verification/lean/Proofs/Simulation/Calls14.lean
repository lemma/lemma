module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls01
public import Proofs.Simulation.Calls10
public import Proofs.Simulation.Calls13

/-! The functions that both runs of the query and of the mandatory analysis call, part 14 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.conditions.Votes.new
  Lemma.eval.query.conditions.Votes.edge
  Lemma.eval.query.conditions.Votes.strict_loop.body
  Lemma.eval.query.conditions.Votes.strict_loop
  Lemma.eval.query.conditions.Votes.strict
  Lemma.eval.query.conditions.Votes.choice
  Lemma.eval.query.conditions.Votes.gate
  Lemma.eval.query.conditions.propagate
  Lemma.eval.query.conditions.Votes.finish
  Lemma.eval.query.conditions.restrict_loop.body
  Lemma.eval.query.conditions.restrict_loop
  Lemma.eval.query.conditions.restrict
  Lemma.eval.query.conditions.Votes.exclude_at
  Lemma.eval.query.conditions.exclude_loop.body
  Lemma.eval.query.conditions.exclude_loop
  Lemma.eval.query.conditions.exclude
  Lemma.eval.query.conditions.Candidate.survives
  Lemma.eval.query.conditions.Candidate.possible
  Lemma.eval.query.conditions.retain_label_loop.body
  Lemma.eval.query.conditions.retain_label_loop
  Lemma.eval.query.conditions.retain_label
  Lemma.eval.query.conditions.decide_label
  Lemma.eval.query.conditions.filter_loop.body
  Lemma.eval.query.conditions.filter_loop
  Lemma.eval.query.conditions.filter
  Lemma.eval.query.machine.refine
  Lemma.eval.query.graph.GraphBuilder.try_new
  Lemma.eval.query.graph.GraphBuilder.try_pat
  Lemma.eval.query.graph.GraphBuilder.try_edge
  Lemma.eval.query.graph.GraphBuilder.try_after_loop.body
  Lemma.eval.query.graph.GraphBuilder.try_after_loop
  Lemma.eval.query.graph.GraphBuilder.try_after
  Lemma.eval.query.graph.GraphBuilder.try_end
  Lemma.eval.query.graph.GraphBuilder.try_end_node
  Lemma.eval.query.graph.GraphBuilder.try_chain_part
  Lemma.eval.query.graph.try_needed_keys_loop.body
  Lemma.eval.query.graph.try_needed_keys_loop
  Lemma.eval.query.graph.try_needed_keys
  Lemma.eval.query.graph.GraphBuilder.try_neighbors_loop.body
  Lemma.eval.query.graph.GraphBuilder.try_neighbors_loop
  Lemma.eval.query.graph.GraphBuilder.try_neighbors
  Lemma.eval.query.graph.GraphBuilder.try_kept_edges_loop.body
  Lemma.eval.query.graph.GraphBuilder.try_kept_edges_loop
  Lemma.eval.query.graph.GraphBuilder.try_kept_edges
  Lemma.eval.query.graph.GraphBuilder.try_kept_ends_loop.body
  Lemma.eval.query.graph.GraphBuilder.try_kept_ends_loop
