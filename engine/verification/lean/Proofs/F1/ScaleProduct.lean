module
public import Proofs.Math.UnitProduct
public import Proofs.Primitives.Apply

@[expose] public section

namespace Lemma.Ir

noncomputable def ScaleResult.result (d : Dimension) : ScaleResult → Res
  | .ok s => .ok (make s d)
  | .error e => .error e.2

theorem scaleOp_apply {x y : Sc} {a b : ℝ} {v w : Value} {d e : Dimension}
    (δ : Precision) (hx : ScaleRep x a) (hy : ScaleRep y b)
    (hv : view v = some (x, d)) (hw : view w = some (y, e)) :
    Op.apply δ .mul [v,w] = some (ScaleResult.result (d + e) (scaleOp .mul x y)) := by
  cases hx <;> cases hy <;>
    simp [Op.apply, hv, hw, algebraic, resultDim, reducedResult, exact, scaleOp, ScaleResult.result]
  all_goals repeat' (split <;> (try rfl) <;> simp_all)

theorem scaleOp_reciprocal {y : Sc} {b : ℝ} {v w : Value} {d e : Dimension}
    (δ : Precision) (hy : ScaleRep y b)
    (hv : view v = some (.num 1, d)) (hw : view w = some (y, e)) :
    Op.apply δ .div [v,w] = some (ScaleResult.result (d - e) (scaleOp .div (.num 1) y)) := by
  cases hy <;>
    simp [Op.apply, hv, hw, algebraic, resultDim, reducedResult, divided, exact, scaleOp, ScaleResult.result]
  all_goals repeat' (split <;> (try rfl) <;> (try simp_all))

end Lemma.Ir

open Aeneas Aeneas.Std Result WP

namespace Lemma.Proofs

def ScaleOutcome (op : ir.syntax.Op) (d : Ir.Dimension) (r : Ir.ScaleResult) :
    eval.units.Scale → Prop
  | .Value v => (primitives.Applied.Done v).RepValid (some (Ir.ScaleResult.result d r))
  | .Failed o c => o = op ∧
      (primitives.Applied.Fault c).RepValid (some (Ir.ScaleResult.result d r))

theorem scale_op_spec (op : ir.syntax.Op) (x y : primitives.Operand) (hx : x.Valid)
    (hy : y.Valid) (hlen : x.dimension.val.length + y.dimension.val.length < Usize.max)
    {a b : ℝ} (rx : Ir.ScaleRep x.sc.toIr a) (ry : Ir.ScaleRep y.sc.toIr b)
    (hop : op = .Mul ∨ op = .Div ∧ x.sc.toIr = .num 1)
    (hv : ∀ v, Ir.Op.apply δRust op.toIr [x.toValue, y.toValue] = some (.ok v) →
      ValueBounded v) :
    eval.units.scale_op op x y ⦃ r => ScaleOutcome op
      (Ir.resultDim op.toIr (dimOf x.dimension.val) (dimOf y.dimension.val))
      (Ir.scaleOp op.toIr x.sc.toIr y.sc.toIr) r ⦄ := by
  have he : Ir.Op.apply δRust op.toIr [x.toValue, y.toValue] =
      some (Ir.ScaleResult.result
        (Ir.resultDim op.toIr (dimOf x.dimension.val) (dimOf y.dimension.val))
        (Ir.scaleOp op.toIr x.sc.toIr y.sc.toIr)) := by
    have ox := primitives.Operand.view_toValue hx.1
    have oy := primitives.Operand.view_toValue hy.1
    rcases hop with rfl | ⟨rfl, h⟩
    · exact Ir.scaleOp_apply _ rx ry ox oy
    · unfold primitives.Operand.view at ox
      rw [h] at ox ⊢
      exact Ir.scaleOp_reciprocal _ ry ox oy
  unfold eval.units.scale_op
  step with binary_spec op x y hx hy hlen hv as ⟨r, hr⟩
  have hr' := rep_valid hr hv
  rw [he] at hr'
  cases r with
  | Done => simp only [spec_ok]; exact hr'
  | Fault => simp only [spec_ok]; exact ⟨rfl, hr'⟩
  | Undefined => exact False.elim hr'

end Lemma.Proofs
