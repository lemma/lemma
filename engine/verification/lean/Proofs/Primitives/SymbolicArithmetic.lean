module
public import Proofs.Primitives.SymbolicScalars
public import Proofs.Primitives.Dimensions

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Quadratic

variable {op : ir.syntax.Op} {x y : primitives.Operand}

private theorem zero_divisor (vy : y.sc.Valid) (h : ZeroDivisor op x.sc y.sc) :
    primitives.symbolic_binary op x y = ok (.Fault .DivisionByZero) ∧
    ∀ d e, Ir.algebraic op.toIr x.sc.toIr y.sc.toIr d e = .error .divisionByZero := by
  cases hx : x.sc <;> cases hy : y.sc <;> simp [hx,hy,ZeroDivisor] at h
  obtain ⟨rfl,z⟩ := h
  rw [hy] at vy
  obtain ⟨b,hb,eb⟩ := rationals_is_zero_ok (show Rational.Valid _ from vy).wf
  have eq := eb.mpr z
  simp [primitives.symbolic_binary,hx,hy,primitives.symbolic_scalars,hb,eq,
    Ir.algebraic,ir.syntax.Op.toIr,primitives.Sc.toIr,z]

private theorem nonzero {s t : primitives.Sc} (hop : ArithmeticOp op)
    (nz : ¬ ZeroDivisor op s t) (d e : Ir.Dimension) :
    Ir.algebraic op.toIr s.toIr t.toIr d e =
      Ir.reducedResult (Ir.resultDim op.toIr d e) (Ir.reduction op.toIr s.toIr t.toIr) := by
  cases s <;> cases t <;> simp [ZeroDivisor,Ir.algebraic,primitives.Sc.toIr] at nz ⊢
  rcases hop with rfl | rfl | rfl | rfl <;> simp [ir.syntax.Op.toIr] at nz ⊢
  simp [nz]

theorem arithmetic_spec (hop : ArithmeticOp op) (vx : x.Valid) (vy : y.Valid)
    (mix : Mixed x.sc y.sc)
    (len : x.dimension.val.length + y.dimension.val.length < Usize.max) :
    primitives.symbolic_binary op x y ⦃ r => r.Rep (some
      (Ir.algebraic op.toIr x.sc.toIr y.sc.toIr (dimOf x.dimension.val) (dimOf y.dimension.val))) ⦄ := by
  by_cases z : ZeroDivisor op x.sc y.sc
  · obtain ⟨call,eq⟩ := zero_divisor vy.1.1 z
    rw [call,eq]
    simp [primitives.Applied.Rep,primitives.Cause.Rep]
  rw [nonzero hop z]
  have result := symbolic_scalars hop vx.1.1 vy.1.1 mix z
  cases red : Ir.reduction op.toIr x.sc.toIr y.sc.toIr with
  | none =>
    rw [red] at result
    unfold ReductionResult at result
    rcases hop with rfl | rfl | rfl | rfl <;>
      simp [primitives.symbolic_binary,result,Ir.reducedResult,primitives.Applied.Rep,primitives.Cause.Rep]
  | some a =>
    rw [red] at result
    obtain ⟨within,s,call,valid,num,eq⟩ := result
    simp only [Ir.reducedResult,within,ite_true]
    have done (out : alloc.vec.Vec (Usize × I64)) (hs : DimShape out.val)
        (hd : dimOf out.val = Ir.resultDim op.toIr (dimOf x.dimension.val) (dimOf y.dimension.val)) :
        (primitives.Applied.Done ⟨s,out⟩).Rep (some (.ok
          (Ir.make a.simplify (Ir.resultDim op.toIr (dimOf x.dimension.val) (dimOf y.dimension.val))))) :=
      ⟨⟨valid,hs,fun h => (h num).elim⟩,by simp [primitives.Operand.toValue,hd,eq]⟩
    have d := vx.1.2.1
    have e := vy.1.2.1
    have dx : DimShape (alloc.vec.Vec.deref x.dimension).val := by simpa using d
    have dy : DimShape (alloc.vec.Vec.deref y.dimension).val := by simpa using e
    have bx : DimBound (alloc.vec.Vec.deref x.dimension).val := by simpa using vx.2
    have bydim : DimBound (alloc.vec.Vec.deref y.dimension).val := by simpa using vy.2
    rcases hop with rfl | rfl | rfl | rfl <;>
      simp only [primitives.symbolic_binary,call,bind_ok,Bool.false_eq_true,ite_false,scalar]
    · step with copied_spec (alloc.vec.Vec.deref x.dimension) as ⟨v,hv⟩
      exact done v (by simpa [hv] using d) (by simp [hv,Ir.resultDim,ir.syntax.Op.toIr])
    · step with copied_spec (alloc.vec.Vec.deref x.dimension) as ⟨v,hv⟩
      exact done v (by simpa [hv] using d) (by simp [hv,Ir.resultDim,ir.syntax.Op.toIr])
    · step with dimension_sum_spec dx dy bx bydim (by simpa using len) as ⟨o,out,ho,hs,hd⟩
      subst o
      simp only [spec_ok]
      exact done out hs (by simpa [Ir.resultDim,ir.syntax.Op.toIr] using hd)
    · step with dimension_difference_spec dx dy bx bydim (by simpa using len) as ⟨o,out,ho,hs,hd⟩
      subst o
      simp only [spec_ok]
      exact done out hs (by simpa [Ir.resultDim,ir.syntax.Op.toIr] using hd)

end Lemma.Link.Quadratic
