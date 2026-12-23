module
public import Proofs.Steps.ListsBFold
public import Proofs.ExecutionFoldCost

/-! A sum or product applies its operator to the actual accumulated
value and the current row. A failed operation can only report the
exact arithmetic limit. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Link.Lists

open Ir Ir.Execution F1

variable {h : eval.heap.Heap} {nodes : List ir.program.Node} {op : ir.syntax.Op}
    {acc : Usize} {vs : Slice Usize} {made : Option primitives.Operand} {i : Usize}

def FoldOperator (op : ir.syntax.Op) : Prop := op = .Add ∨ op = .Mul

theorem FoldState.published {m : primitives.Operand}
    (state : FoldState nodes h op acc vs (some m) i) (kind : FoldOperator op) :
    m.Valid ∧ (∀ p ∈ m.dimension.val, p.1.val < measureLimit) ∧ NonText m.toValue := by
  obtain ⟨_,_,_,T,_,_,_,side,⟨good,keys,rfl⟩,typed⟩ := state
  obtain ⟨_,_,_,_,_,_,bound⟩ := operandOf_toValue good keys
  refine ⟨⟨good,bound (side.2.1 _ typed)⟩,keys,?_⟩
  intro words eq
  rw [eq] at typed
  have shape := side.1
  cases T <;> try exact typed.elim
  rcases kind with rfl | rfl <;> cases shape

private theorem fold_error {values : List Value} {reason : Cause} (kind : FoldOperator op)
    (computed : Op.apply δRust op.toIr values = some (.error reason)) : reason = .beyondExact := by
  rcases kind with rfl | rfl
  all_goals
    simp only [ir.syntax.Op.toIr,Op.apply] at computed
    split at computed <;> first | contradiction | simp [Ir.exact] at computed
    all_goals split_ifs at computed <;> simp_all

def FoldCompute (h : eval.heap.Heap) (op : ir.syntax.Op) (acc : Usize)
    (made : Option primitives.Operand) (id : Usize) : PrimitiveRun :=
  fun limbs dims => match made with
    | none => eval.outcomes.try_applied_to limbs dims h op (Array.to_slice (Array.make 2#usize [acc,id]))
    | some m => eval.lists.try_fold_step limbs dims h op m id

def FoldRun (h : eval.heap.Heap) (op : ir.syntax.Op) (acc : Usize)
    (made : Option primitives.Operand) (id : Usize) (ap : primitives.Applied) : Prop :=
  (ap ≠ .Undefined) ∧ (∀ c, ap = .Fault c → c = .BeyondExact) ∧
  ∃ events, (∀ stride, FoldApplication stride (2 * measureLimit) (events stride)) ∧
    PrimitiveResult (FoldCompute h op acc made id) ap events

private theorem fold_defined {values : List Value} {ap : primitives.Applied} {res : Res}
    (kind : FoldOperator op) (applied : Op.apply δRust op.toIr values = some res)
    (result : AppliedOk ap (Op.apply δRust op.toIr values)) :
    ap ≠ .Undefined ∧ (∀ c, ap = .Fault c → c = .BeyondExact) := by
  have valid := result.1
  rw [applied] at valid
  refine ⟨?_,?_⟩
  · rintro rfl
    cases res <;> exact valid.elim
  · rintro c rfl
    cases res with
    | ok => exact valid.elim
    | error reason =>
      cases fold_error kind applied
      cases c <;> first | rfl | exact valid.elim

theorem FoldState.ready (state : FoldState nodes h op acc vs made i) (kind : FoldOperator op)
    (more : i.val < vs.val.length) :
    ∃ ap, FoldRun h op acc made vs.val[i.val] ap := by
  obtain ⟨_,a,x,T,xs,left,rows,side,prior,typed⟩ := state
  have length : xs.length = vs.val.length := by simpa using rows.length_eq.symm
  have atRow : i.val < xs.length := by omega
  have right := lb_elem_rep rows atRow more
  have elem := side.2.2 _ (List.getElem_mem atRow)
  have both := fold_operands typed elem
  have operation := side.1
  rw [opIr_eq] at operation
  obtain ⟨res,eq,meaning⟩ := primitiveSound δRust _ _ _ _ _ both operation
  have bounded : ∀ z ∈ [x,xs[i.val]], z.DimBounded := by
    intro z member
    rcases List.mem_cons.mp member with rfl | next
    · exact side.2.1 _ typed
    · obtain rfl := List.mem_singleton.mp next
      exact side.2.1 _ elem
  have result : ∀ v, Op.apply δRust op.toIr [x,xs[i.val]] = some (.ok v) → v.DimBounded := by
    rw [eq]
    exact fun v ok => side.2.1 v (meaning v (Option.some.inj ok))
  cases made with
  | none =>
    have same : x = a := prior
    subst x
    let pair := Array.to_slice (Array.make 2#usize [acc,vs.val[i.val]])
    have rep : ValuesRep nodes h pair [a,xs[i.val]] := by
      simp only [ValuesRep,pair,Array.to_slice,Array.make]
      exact .cons left (.cons right .nil)
    obtain ⟨ap,ordinary,post⟩ := spec_imp_exists (applied_to_spec op pair _ (fun x _ => dimensionRoom x)
      rep bounded result)
    obtain ⟨known,cause⟩ := fold_defined kind eq post
    have exactOp : eval.steps.arithmetic_step op pair.len = ok true := by
      rw [arithmetic_step_arity]
      have size : pair.len.val = 2 := by simp [pair,Array.to_slice,Array.make]
      rw [size]
      rcases kind with rfl | rfl <;> rfl
    obtain ⟨events,bill,call⟩ := checked_application exactOp rep bounded result ordinary known
    rcases kind with rfl | rfl <;>
      exact ⟨ap,known,cause,events,fun stride => .start (bill stride),call⟩
  | some m =>
    obtain ⟨good,keys,rfl⟩ := prior
    obtain ⟨ap,ordinary,post⟩ := spec_imp_exists (lb_fold_step_spec op m good keys _ _ right
      (fun z _ => dimensionRoom z) bounded result)
    obtain ⟨known,cause⟩ := fold_defined kind eq post
    obtain ⟨events,bill,call⟩ := fold_read (op := op)
      (by rcases kind with rfl | rfl <;> simp) (by rcases kind with rfl | rfl <;> simp)
      (operandOf_toValue good keys) right bounded result ordinary known
    exact ⟨ap,known,cause,events,bill,call⟩

end Lemma.Link.Lists
