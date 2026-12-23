module
public import Proofs.F1.PrimOut

/-! Arithmetic uses the operand dimensions of the actual pair. A fold
can supply its running value directly in the left position. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir Ir.Execution

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap} {op : ir.syntax.Op}
    {x y : Value} {i j : Usize} {a b : primitives.Operand} {out : primitives.Applied}

theorem checked_operand {v : Usize} (val : ValueRep nodes heap v.val x)
    (used : eval.cells.operand_of heap v = ok (some a)) :
    OperandRead heap v (some a) ∧ OperandOf x a := by
  obtain ⟨r,trace,meaning⟩ := operand_of_checked (v := v) val
  have eq := ok_injective (trace.direct.symm.trans used)
  subst r
  refine ⟨trace,?_⟩
  split at meaning
  · cases meaning
  obtain ⟨_,eq,rep⟩ := meaning
  cases eq
  exact rep

def copiedWords (o : primitives.Operand) : Nat :=
  match o.sc with | .Text t => t.val.length | _ => 0

theorem operation_pair (noText : op ≠ .Is)
    (left : OperandOf x a) (right : OperandOf y b)
    (bounded : ∀ z ∈ [x,y], z.DimBounded)
    (result : ∀ z, Op.apply δRust op.toIr [x,y] = some (.ok z) → z.DimBounded)
    (compute : primitives.binary op a b = ok out) (defined : out ≠ .Undefined) :
    copiedWords a = 0 ∧ copiedWords b = 0 ∧
    ∃ events, (∀ stride, OperationWrites (op ≠ .Pow) stride (a.dimension.val.length + b.dimension.val.length)
      (events stride)) ∧ PrimitiveResult (fun limbs dims state =>
        primitives.try_binary limbs dims state op a b) out events := by
  have ordinary : copiedWords a = 0 ∧ copiedWords b = 0 := by
    cases ha : a.sc <;> cases hb : b.sc <;> first
      | simp [copiedWords,ha,hb]
        done
      | simp [primitives.binary,primitives.try_binary,ha,hb,primitives.texts,plan.types.copied,
          uncurry] at compute
        first
        | exact (defined compute.symm).elim
        | cases op <;> first | exact (noText rfl).elim | exact (defined (ok_injective compute).symm).elim
  have hv := mapM_view_of_forall₂ (xs := [x,y]) (ops := [a,b]) (.cons left (.cons right .nil))
  obtain ⟨_,_,oa,_,la,_,ba⟩ := left
  obtain ⟨_,_,ob,_,lb,_,bb⟩ := right
  have same := mapM_view_toValue (ops := [a,b]) (by simp [oa,ob])
  have eq : Op.apply δRust op.toIr [a.toValue,b.toValue] = Op.apply δRust op.toIr [x,y] :=
    apply_congr (same.trans hv.symm)
  obtain ⟨actual,_,call,checked⟩ := binary_checked op a b
    ⟨oa,ba (bounded x (by simp))⟩ ⟨ob,bb (bounded y (by simp))⟩
    (by have := measureLimit_twice; omega) (by
      intro z hz
      exact (valueBounded_iff _).mpr (result z (by rwa [← eq])))
  unfold directPrimitive at call
  simp only [primitives.binary,call,uncurry,bind_ok,plan.types.copied] at compute
  cases ok_injective compute
  exact ⟨ordinary.1,ordinary.2,checked⟩

theorem arithmetic_pair (noPower : op ≠ .Pow) (noText : op ≠ .Is)
    (left : OperandOf x a) (right : OperandOf y b)
    (bounded : ∀ z ∈ [x,y], z.DimBounded)
    (result : ∀ z, Op.apply δRust op.toIr [x,y] = some (.ok z) → z.DimBounded)
    (compute : primitives.binary op a b = ok out) (defined : out ≠ .Undefined) :
    copiedWords a = 0 ∧ copiedWords b = 0 ∧
    ∃ events, (∀ stride, PrimitiveWrites stride (a.dimension.val.length + b.dimension.val.length)
      (events stride)) ∧ PrimitiveResult (fun limbs dims state =>
        primitives.try_binary limbs dims state op a b) out events := by
  obtain ⟨ta,tb,writes,cost,execute⟩ := operation_pair noText left right bounded result compute defined
  exact ⟨ta,tb,writes,fun stride => (cost stride).ordinary noPower,execute⟩

end Lemma.Link.F1
