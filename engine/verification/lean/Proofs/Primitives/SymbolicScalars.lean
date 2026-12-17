module
public import Proofs.Primitives.SymbolicResult

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Quadratic

def Mixed (x y : primitives.Sc) : Prop :=
  x.IsNum ∧ y.IsNum ∧ ¬ ∃ p q, x = .Num p ∧ y = .Num q

def ZeroDivisor (op : ir.syntax.Op) (x y : primitives.Sc) : Prop :=
  match x, y with
  | .Radical _, .Num q => op = .Div ∧ Rational.toQ q = 0
  | _, _ => False

theorem decoded {x : math.quadratic.Quadratic} (h : x.Valid) :
    Rep x (x.decode (Rational.toQ x.radicand)) :=
  ⟨h.2.2.1,h.2.2.2,rfl,h.1,rfl,h.2.1,rfl⟩

theorem decoded_pair {x : math.biquadratic.Biquadratic} (h : x.Valid) :
    Biquadratic.Rep x (⟨x.constant.decode _,x.coefficient.decode _⟩ :
      Ir.Biquadratic (Rational.toQ x.constant.radicand) (Rational.toQ x.radicand)) := by
  obtain ⟨c,k,eq,e,he⟩ := h
  exact ⟨e,he,rfl,decoded c,⟨k.2.2.1,by rw [eq]; exact k.2.2.2,by rw [eq],k.1,rfl,k.2.1,rfl⟩⟩

private theorem combine_same {d : ℚ} (op : Ir.Op) (a b : Ir.Quadratic d) :
    a.arithmetic op b = a.combine op b := by
  simp [Ir.Quadratic.arithmetic,Ir.Quadratic.inBasis]

theorem symbolic_scalars {x y : primitives.Sc} {op : ir.syntax.Op}
    (hop : ArithmeticOp op) (vx : x.Valid) (vy : y.Valid) (mix : Mixed x y)
    (nz : ¬ ZeroDivisor op x y) :
    ReductionResult (primitives.symbolic_scalars op x y) (Ir.reduction op.toIr x.toIr y.toIr) := by
  cases x <;> cases y <;> simp [Mixed,primitives.Sc.IsNum] at mix
  case Num.Radical u v =>
    obtain ⟨r,hr,vr⟩ := rational_ok vx (decoded vy)
    have h := quadratic_binary hop vr (decoded vy)
    rw [combine_same] at h
    simpa only [primitives.symbolic_scalars,rational_clone_eq,hr,bind_ok,primitives.Sc.toIr,
      Ir.reduction] using h
  case Radical.Num u v =>
    obtain ⟨r,hr,vr⟩ := rational_ok vy (decoded vx)
    obtain ⟨b,hb,eb⟩ := rationals_is_zero_ok (show Rational.Valid v from vy).wf
    have h := quadratic_binary hop (decoded vx) vr
    rw [combine_same] at h
    rcases hop with rfl | rfl | rfl | rfl
    all_goals
      simp only [primitives.symbolic_scalars,rational_clone_eq,hr,bind_ok,primitives.Sc.toIr,
          Ir.reduction,ite_true,Bool.false_eq_true,ite_false,hb,eb]
    all_goals first | exact h | rw [ite_eq_right (fun z => nz ⟨rfl,z⟩)]; exact h
  case Radical.Radical => exact quadratic_binary hop (decoded vx) (decoded vy)
  case Pair.Pair =>
    have h := pair_product (decoded_pair vx) (decoded_pair vy)
    rcases hop with rfl | rfl | rfl | rfl
    all_goals first | exact h | simp [primitives.symbolic_scalars,primitives.Sc.toIr,
      Ir.reduction,ir.syntax.Op.toIr,ReductionResult]
  all_goals rfl

end Lemma.Link.Quadratic
