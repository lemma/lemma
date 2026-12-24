module
public import Proofs.Simulation.Sites
public import Proofs.Simulation.Calls06
public import Proofs.Simulation.Calls07
public import Proofs.Simulation.Calls09
public import Proofs.Simulation.Calls10

/-! The functions that both runs of the query and of the mandatory analysis call, part 11 of 16. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.machine.Machine.try_meet
  Lemma.eval.query.machine.Machine.try_select_loop.body
  Lemma.eval.query.machine.Machine.try_select_loop
  Lemma.eval.query.machine.Machine.try_select
  Lemma.eval.query.machine.Machine.try_visit_given
  Lemma.eval.query.machine.Machine.try_visit_reads_loop.body
  Lemma.eval.query.machine.Machine.try_visit_reads_loop
  Lemma.eval.query.machine.Machine.try_visit_reads
  Lemma.eval.query.machine.Machine.try_push_ways_loop.body
  Lemma.eval.query.machine.Machine.try_push_ways_loop
  Lemma.eval.query.machine.Machine.try_push_ways
  Lemma.eval.query.machine.Machine.way_step
  Lemma.eval.query.machine.Machine.try_visit_ways_loop.body
  Lemma.eval.query.machine.Machine.try_visit_ways_loop
  Lemma.eval.query.machine.Machine.try_visit_ways
  Lemma.eval.query.graph.unit_dimensions_loop.body
  Lemma.eval.query.graph.unit_dimensions_loop
  Lemma.eval.query.graph.unit_dimensions
  Lemma.eval.query.graph.unit_target_loop.body
  Lemma.eval.query.graph.unit_target_loop
  Lemma.eval.query.graph.unit_target
  Lemma.eval.query.graph.extend_columns_loop.body
  Lemma.eval.query.graph.extend_columns_loop
  Lemma.eval.query.graph.extend_columns
  Lemma.eval.query.graph.unit_columns_loop.body
  Lemma.eval.query.graph.unit_columns_loop
  Lemma.eval.query.graph.unit_columns
  Lemma.eval.query.graph.column_value_loop.body
  Lemma.eval.query.graph.column_value_loop
  Lemma.eval.query.graph.column_value
  Lemma.eval.query.graph.dense_loop.body
  Lemma.eval.query.graph.dense_loop
  Lemma.eval.query.graph.dense
  Lemma.eval.query.graph.dense_units_loop.body
  Lemma.eval.query.graph.dense_units_loop
  Lemma.eval.query.graph.dense_units
  Lemma.eval.query.graph.try_unit_vectors
  Lemma.eval.query.hnf.copied_loop.body
  Lemma.eval.query.hnf.copied_loop
  Lemma.eval.query.hnf.copied
  Lemma.eval.query.hnf.copy_matrix_loop.body
  Lemma.eval.query.hnf.copy_matrix_loop
  Lemma.eval.query.hnf.copy_matrix
  Lemma.eval.query.hnf.zeros
  Lemma.math.naturals.try_divide_small
  Lemma.math.naturals.try_small
