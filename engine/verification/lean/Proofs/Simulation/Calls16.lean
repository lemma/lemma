module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls01
public import Proofs.Simulation.Calls10
public import Proofs.Simulation.Calls13
public import Proofs.Simulation.Calls14
public import Proofs.Simulation.Calls15

/-! The functions that both runs of the query and of the mandatory analysis call, part 16 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.graph.KeyGraph.try_out_edges_loop1.body
  Lemma.eval.query.graph.KeyGraph.try_out_edges_loop1
  Lemma.eval.query.graph.KeyGraph.try_out_edges
  Lemma.eval.query.graph.KeyGraph.position_row_loop0.body
  Lemma.eval.query.graph.KeyGraph.position_row_loop0
  Lemma.eval.query.graph.KeyGraph.position_row
  Lemma.eval.query.graph.KeyGraph.index_position_row
  Lemma.eval.query.graph.KeyGraph.index_positions_loop.body
  Lemma.eval.query.graph.KeyGraph.index_positions_loop
  Lemma.eval.query.graph.KeyGraph.index_positions
  Lemma.eval.query.graph.Spelling.try_new
  Lemma.eval.query.graph.KeyGraph.try_follow_row_loop.body
  Lemma.eval.query.graph.KeyGraph.try_follow_row_loop
  Lemma.eval.query.graph.KeyGraph.try_follow_row
  Lemma.eval.query.graph.KeyGraph.try_follow_loop.body
  Lemma.eval.query.graph.KeyGraph.try_follow_loop
  Lemma.eval.query.graph.KeyGraph.try_follow
  Lemma.eval.query.graph.Spelling.try_at_loop.body
  Lemma.eval.query.graph.Spelling.try_at_loop
  Lemma.eval.query.graph.Spelling.try_at
  Lemma.eval.query.graph.Spelling.try_spells
  Lemma.eval.query.graph.try_known_entry
  Lemma.eval.query.graph.try_known_entries_loop.body
  Lemma.eval.query.graph.try_known_entries_loop
  Lemma.eval.query.graph.try_known_entries
  Lemma.eval.query.graph.try_known_graph
  Lemma.eval.query.inspection.Scan.visit
  Lemma.eval.query.inspection.try_scan_loop.body
  Lemma.eval.query.inspection.try_scan_loop
  Lemma.eval.query.inspection.try_scan
  Lemma.eval.query.inspection.try_inspection
  Lemma.eval.query.conditions.Answers.bind
  Lemma.eval.query.conditions.Answers.columns_loop.body
  Lemma.eval.query.conditions.Answers.columns_loop
  Lemma.eval.query.conditions.Answers.columns
  Lemma.eval.query.conditions.Answers.column
  Lemma.eval.query.conditions.both
  Lemma.eval.query.conditions.mandatory_loop.body
  Lemma.eval.query.conditions.mandatory_loop
  Lemma.eval.query.conditions.mandatory
  Lemma.eval.query.conditions.Answers.extend
  Lemma.eval.query.conditions.Answers.candidates_loop.body
  Lemma.eval.query.conditions.Answers.candidates_loop
  Lemma.eval.query.conditions.Answers.candidates
  Lemma.eval.query.conditions.Answers.select
  Lemma.eval.query.conditions.Answers.finite_loop.body
  Lemma.eval.query.conditions.Answers.finite_loop
  Lemma.eval.query.conditions.Answers.finite
  Lemma.eval.query.conditions.Answers.collect
  Lemma.eval.query.machine.output
  Lemma.eval.query.machine.dependencies
