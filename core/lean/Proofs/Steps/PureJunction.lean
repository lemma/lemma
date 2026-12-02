module
public import Proofs.Steps.PureIntern

/-! Package S1: `junction` of `core/src/eval/outcomes.rs` against `Ir.junction`. The cells that it
adds need room in the heap (`S1Room`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The heap has room for the cells that one pure function or one rule adds (`2^40`). -/
abbrev S1Room (heap : eval.heap.Heap) : Prop := HeapRoom heap

theorem s1_is_bool_value {nodes : List ir.program.Node} (heap : eval.heap.Heap) {v : Usize}
    {x : Value} (h : ValueRep nodes heap.cells.val v.val x) (b : Bool) :
    eval.cells.is_bool_value heap v b = ok (match x with | .bool b' => decide (b' = b) | _ => false) := by
  unfold eval.cells.is_bool_value
  cases h <;> (rw [given_index_cell heap v _ ‹_›]; simp)

theorem s1_is_bool {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    {o : eval.outcome.Outcome} {x : Outcome} (h : OutcomeRep nodes heap.cells.val o x) (b : Bool) :
    eval.outcomes.is_bool heap b o = ok (x.IsBool b) := by
  cases h with
  | @val v xv hv =>
    unfold eval.outcomes.is_bool
    simp only
    rw [s1_is_bool_value heap hv]
    cases xv <;> simp [Outcome.IsBool]
    rename_i b'
    cases b' <;> cases b <;> rfl
  | violation hne hs => simp [eval.outcomes.is_bool, Outcome.IsBool]

end Lemma.Link
