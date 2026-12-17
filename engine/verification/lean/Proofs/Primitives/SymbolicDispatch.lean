module
public import Proofs.Primitives.SymbolicArithmetic
public import Proofs.Primitives.ExactComparison
public import Proofs.Primitives.RadicalRound

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Quadratic

variable {op : ir.syntax.Op} {x y : primitives.Operand}

/-- Only a single-root value with a rational step admits stepped rounding. -/
noncomputable def stepResult (op : Ir.Op) (x y : Ir.Sc) (d : Ir.Dimension) : Ir.Res :=
  match x, y with
  | .radical a, .num b => Ir.radicalStep op a d b
  | _, _ => .error .precisionNotEnough

private theorem mixed_apply (δ : Ir.Precision) (vx : x.Ok) (vy : y.Ok)
    (mix : Mixed x.sc y.sc) (op : Ir.Op) {a b : ℝ}
    (ea : scalarKey x.sc.toIr = .number a) (eb : scalarKey y.sc.toIr = .number b) :
    Ir.Op.apply δ op [x.toValue,y.toValue] =
      Ir.symbolicPair op x.sc.toIr y.sc.toIr (dimOf x.dimension.val) (dimOf y.dimension.val)
        a b (stepResult op x.sc.toIr y.sc.toIr (dimOf x.dimension.val)) := by
  simp only [Ir.Op.apply,List.mapM_cons,primitives.Operand.view_toValue vx,
    primitives.Operand.view_toValue vy,primitives.Operand.view]
  cases hx : x.sc <;> cases hy : y.sc <;>
    simp [Mixed,hx,hy,primitives.Sc.IsNum] at mix
  all_goals
    simp [hx,hy,primitives.Sc.toIr,scalarKey] at ea eb
    subst a b
    simp [primitives.Sc.toIr,stepResult]

private theorem mixed_call (mix : Mixed x.sc y.sc) (op : ir.syntax.Op) :
    primitives.binary op x y = primitives.checked_symbolic op x y := by
  unfold primitives.binary
  cases hx : x.sc <;> cases hy : y.sc <;> simp [hx,hy,Mixed,primitives.Sc.IsNum] at mix ⊢

private theorem checked_same (vx : x.Ok) (vy : y.Ok)
    (eq : dimOf x.dimension.val = dimOf y.dimension.val)
    (hop : ArithmeticOp op ∨ RadicalOrder.Comparison op ∨
      op = .Round ∨ op = .Floor ∨ op = .Ceil) :
    primitives.checked_symbolic op x y = primitives.symbolic_binary op x y := by
  rcases hop with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl <;>
    simp only [primitives.checked_symbolic,same_dimension_true vx.2.1 vy.2.1 eq,bind_ok,ite_true]

private theorem checked_different (vx : x.Ok) (vy : y.Ok)
    (ne : dimOf x.dimension.val ≠ dimOf y.dimension.val)
    (hop : op = .Add ∨ op = .Sub ∨ RadicalOrder.Comparison op ∨
      op = .Round ∨ op = .Floor ∨ op = .Ceil) :
    primitives.checked_symbolic op x y = ok .Undefined := by
  obtain ⟨b,hb,h⟩ := spec_imp_exists (same_dimension_spec
    (a := alloc.vec.Vec.deref x.dimension) (b := alloc.vec.Vec.deref y.dimension)
    (by simpa using vx.2.1) (by simpa using vy.2.1))
  have no : b ≠ true := fun e => ne (by simpa using h.mp e)
  rcases hop with rfl|rfl|(rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl <;>
    simp only [primitives.checked_symbolic,hb,bind_ok,ite_eq_right no]

private theorem unavailable (hop : op = .Mod ∨ op = .Pow ∨ op = .Round ∨ op = .Floor ∨ op = .Ceil)
    (vx : x.sc.Valid) (vy : y.sc.Valid) (mix : Mixed x.sc y.sc) :
    primitives.symbolic_scalars op x.sc y.sc = ok (.Fault .PrecisionNotEnough) := by
  cases hx : x.sc <;> cases hy : y.sc <;> simp [hx,hy,Mixed,primitives.Sc.IsNum] at mix
  case Num.Radical =>
    rw [hx] at vx
    rw [hy] at vy
    obtain ⟨r,hr,_⟩ := rational_ok vx (decoded vy)
    rcases hop with rfl|rfl|rfl|rfl|rfl <;>
      simp only [primitives.symbolic_scalars,rational_clone_eq,hr,bind_ok,primitives.quadratic_binary]
  case Radical.Num =>
    rw [hx] at vx
    rw [hy] at vy
    obtain ⟨r,hr,_⟩ := rational_ok vy (decoded vx)
    rcases hop with rfl|rfl|rfl|rfl|rfl <;>
      simp only [primitives.symbolic_scalars,rational_clone_eq,hr,bind_ok,primitives.quadratic_binary,
        Bool.false_eq_true,ite_false]
  all_goals rcases hop with rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem round_result {mode : math.rationals.Rounding} (hm : RoundMode op mode)
    (vx : x.Valid) (vy : y.Valid) (mix : Mixed x.sc y.sc) :
    primitives.symbolic_binary op x y ⦃ r => r.Rep (some
      (stepResult op.toIr x.sc.toIr y.sc.toIr (dimOf x.dimension.val))) ⦄ := by
  have fail := unavailable (op := op) (by cases hm <;> simp) vx.1.1 vy.1.1 mix
  cases hx : x.sc <;> cases hy : y.sc <;> simp [hx,hy,Mixed,primitives.Sc.IsNum] at mix
  case Radical.Num =>
    have v := vx.1.1
    have w := vy.1.1
    rw [hx] at v
    rw [hy] at w
    have call := radical_round_spec hm v w vx.1.2.1 vx.2
    cases hm <;> simp only [primitives.symbolic_binary,bind_ok,Bool.false_eq_true,ite_false,ite_true,hx,hy]
      <;> exact call
  all_goals
    rw [hx,hy] at fail
    cases hm <;> simp [primitives.symbolic_binary,hx,hy,fail,stepResult,primitives.Sc.toIr,
      Ir.radicalStep,primitives.Applied.Rep,primitives.Cause.Rep]

theorem mixed_binary (δ : Ir.Precision) (op : ir.syntax.Op)
    (vx : x.Valid) (vy : y.Valid) (mix : Mixed x.sc y.sc)
    (len : x.dimension.val.length + y.dimension.val.length < Usize.max) :
    primitives.binary op x y ⦃ r => r.Rep (Ir.Op.apply δ op.toIr [x.toValue,y.toValue]) ⦄ := by
  obtain ⟨_,_,a,_,_,_,ea⟩ := RadicalOrder.as_pair_value vx.1.1 mix.1
  obtain ⟨_,_,b,_,_,_,eb⟩ := RadicalOrder.as_pair_value vy.1.1 mix.2.1
  rw [mixed_call mix,mixed_apply δ vx.1 vy.1 mix _ ea eb]
  by_cases ar : op = .Mul ∨ op = .Div
  · have h := arithmetic_spec (op := op) (by unfold ArithmeticOp; tauto) vx vy mix len
    rcases ar with rfl|rfl <;> simpa [primitives.checked_symbolic,ir.syntax.Op.toIr] using h
  by_cases rest : op = .Mod ∨ op = .Pow
  · have h := unavailable (op := op) (by tauto) vx.1.1 vy.1.1 mix
    rcases rest with rfl|rfl <;> simp [primitives.checked_symbolic,primitives.symbolic_binary,
      h,ir.syntax.Op.toIr,primitives.Applied.Rep,primitives.Cause.Rep]
  by_cases paired : op = .Add ∨ op = .Sub ∨ RadicalOrder.Comparison op ∨
      op = .Round ∨ op = .Floor ∨ op = .Ceil
  · by_cases eq : dimOf x.dimension.val = dimOf y.dimension.val
    · rw [checked_same vx.1 vy.1 eq (by unfold ArithmeticOp; tauto)]
      rcases paired with h|h|cmp|rounding
      · subst op
        simpa [ir.syntax.Op.toIr,eq] using arithmetic_spec (op := .Add) (.inl rfl) vx vy mix len
      · subst op
        simpa [ir.syntax.Op.toIr,eq] using arithmetic_spec (op := .Sub) (.inr (.inl rfl)) vx vy mix len
      · obtain ⟨m,n,em,en,h⟩ := RadicalOrder.symbolic_comparison cmp vx.1.1 mix.1 vy.1.1 mix.2.1
        rw [ea] at em
        rw [eb] at en
        cases em
        cases en
        rcases cmp with rfl|rfl|rfl|rfl|rfl <;> simpa [ir.syntax.Op.toIr,eq] using h
      · obtain ⟨mode,hm⟩ : ∃ mode, RoundMode op mode := by
          rcases rounding with rfl|rfl|rfl
          · exact ⟨_,.nearest⟩
          · exact ⟨_,.down⟩
          · exact ⟨_,.up⟩
        have h := round_result hm vx vy mix
        cases hm <;> simpa [ir.syntax.Op.toIr,eq] using h
    · rw [checked_different vx.1 vy.1 eq paired]
      rcases paired with rfl|rfl|(rfl|rfl|rfl|rfl|rfl)|rfl|rfl|rfl <;>
        simp [ir.syntax.Op.toIr,eq,primitives.Applied.Rep]
  cases op <;> simp [RadicalOrder.Comparison] at ar rest paired
  all_goals simp [primitives.checked_symbolic,ir.syntax.Op.toIr,Ir.compareReal,primitives.Applied.Rep]

end Lemma.Link.Quadratic
