module
public import Proofs.Math.RoundArithmetic
public import Proofs.Primitives.Families

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Quadratic

inductive RoundMode : ir.syntax.Op → math.rationals.Rounding → Prop where
  | nearest : RoundMode .Round .Nearest
  | down : RoundMode .Floor .Down
  | up : RoundMode .Ceil .Up

variable {op : ir.syntax.Op} {mode : math.rationals.Rounding}
  {x : math.quadratic.Quadratic} {s : math.rationals.Rational}
  {dim : alloc.vec.Vec (Usize × I64)}

theorem positive_round (hm : RoundMode op mode) (hs : Rational.Valid s)
    (pos : 0 < Rational.toQ s) :
    primitives.radical_round op x s (alloc.vec.Vec.deref dim) = (do
      let r ← math.quadratic.rounded x s mode
      match r with
      | none => ok (.Fault .PrecisionNotEnough)
      | some q => ok (.Done ⟨.Num q, dim⟩)) := by
  obtain ⟨b,hb,eb⟩ := rationals_is_negative_ok hs.wf
  obtain ⟨z,hz,ez⟩ := rationals_is_zero_ok hs.wf
  have bn : b ≠ true := fun h => (not_lt.mpr pos.le) (eb.mp h)
  have zn : z ≠ true := fun h => pos.ne' (ez.mp h)
  obtain ⟨v,hv,eq⟩ := spec_imp_exists (copied_spec (alloc.vec.Vec.deref dim))
  have ev : v = dim := (alloc.vec.Vec.eq_iff ..).mpr (by simpa using eq)
  subst v
  cases hm <;> simp only [primitives.radical_round, hb, hz, bind_ok, bn, zn, Bool.false_eq_true, ite_false,
    hv, primitives.made]
  all_goals rfl

theorem nonpositive_round (hs : Rational.Valid s) (bad : Rational.toQ s ≤ 0) :
    primitives.radical_round op x s (alloc.vec.Vec.deref dim) =
      ok (.Fault (.StepNotPositive ⟨.Num s, dim⟩)) := by
  obtain ⟨b,hb,eb⟩ := rationals_is_negative_ok hs.wf
  obtain ⟨z,hz,ez⟩ := rationals_is_zero_ok hs.wf
  obtain ⟨v,hv,eq⟩ := spec_imp_exists (copied_spec (alloc.vec.Vec.deref dim))
  have ev : v = dim := (alloc.vec.Vec.eq_iff ..).mpr (by simpa using eq)
  subst v
  by_cases hn : b = true
  · simp only [primitives.radical_round, hb, hn, bind_ok, ite_true, rational_clone_eq, hv]
  have zero := ez.mpr (le_antisymm bad (not_lt.mp (mt eb.mpr hn)))
  simp only [primitives.radical_round, hb, hz, hn, zero, bind_ok, Bool.false_eq_true, ite_false, ite_true,
    rational_clone_eq, hv]

theorem unary_round (hm : RoundMode op mode) (x : math.quadratic.Quadratic)
    (dim : alloc.vec.Vec (Usize × I64)) :
    ∃ one, Rational.Valid one ∧ Rational.toQ one = 1 ∧
      primitives.unary op ⟨.Radical x, dim⟩ = (do
        let r ← math.quadratic.rounded x one mode
        match r with
        | none => ok (.Fault .PrecisionNotEnough)
        | some q => ok (.Done ⟨.Num q, dim⟩)) := by
  obtain ⟨one, ho, vo, eo⟩ := rationals_one_ok
  refine ⟨one, vo, eo, ?_⟩
  rw [← positive_round hm vo (by rw [eo]; decide)]
  cases hm <;> simp only [primitives.unary, ho, bind_ok]

theorem binary_round (hm : RoundMode op mode) (x : math.quadratic.Quadratic)
    (s : math.rationals.Rational) (dim stepDim : alloc.vec.Vec (Usize × I64))
    (hd : DimShape dim.val) (he : DimShape stepDim.val) (eq : dimOf dim.val = dimOf stepDim.val) :
    primitives.binary op ⟨.Radical x, dim⟩ ⟨.Num s, stepDim⟩ =
      primitives.radical_round op x s (alloc.vec.Vec.deref dim) := by
  cases hm <;> simp only [primitives.binary, primitives.checked_symbolic,
    same_dimension_true hd he eq, primitives.symbolic_binary, bind_ok, Bool.false_eq_true, ite_false, ite_true]

theorem radical_round_spec (hm : RoundMode op mode) (vx : x.Valid)
    (vs : Rational.Valid s) (hd : DimShape dim.val) (bd : DimBound dim.val) :
    primitives.radical_round op x s (alloc.vec.Vec.deref dim) ⦃ r =>
      r.Rep (some (Ir.radicalStep op.toIr
        (.single (Rational.toQ x.radicand) (x.decode _)) (dimOf dim.val) (Rational.toQ s))) ⦄ := by
  have ha : Rep x (x.decode (Rational.toQ x.radicand)) :=
    ⟨vx.2.2.1, vx.2.2.2, rfl, vx.1, rfl, vx.2.1, rfl⟩
  have hop : op.toIr = .round ∨ op.toIr = .floor ∨ op.toIr = .ceil := by
    cases hm <;> simp [ir.syntax.Op.toIr]
  have eq : roundingOp mode = op.toIr := by cases hm <;> rfl
  simp only [Ir.radicalStep,hop,ite_true]
  by_cases pos : 0 < Rational.toQ s
  · rw [positive_round hm vs pos, ite_eq_left pos]
    have call := rounded_spec mode ha vs pos
    rw [eq] at call
    split
    next room =>
      obtain ⟨z,hz,vz,ez⟩ := call.1 room
      simp only [hz,bind_ok,← ez]
      exact made_spec .Num dim vz hd
    next room =>
      simp [call.2 room,primitives.Applied.Rep,primitives.Cause.Rep]
  · rw [nonpositive_round (dim := dim) vs (le_of_not_gt pos),ite_eq_right pos]
    simp [primitives.Applied.Rep,primitives.Cause.Rep,primitives.Operand.Valid,
      primitives.Operand.Ok,primitives.Sc.Valid,primitives.Sc.IsNum,vs,hd,bd,
      primitives.Operand.toValue,primitives.Sc.toIr]

theorem unary_radical (op : ir.syntax.Op) (vx : x.Valid) (hd : DimShape dim.val)
    (bd : DimBound dim.val) :
    primitives.unary op ⟨.Radical x, dim⟩ ⦃ r =>
      r.Rep (some (Ir.radicalStep op.toIr
        (.single (Rational.toQ x.radicand) (x.decode _)) (dimOf dim.val) 1)) ⦄ := by
  have round {op : ir.syntax.Op} {mode} (hm : RoundMode op mode) :
      primitives.unary op ⟨.Radical x, dim⟩ ⦃ r =>
        r.Rep (some (Ir.radicalStep op.toIr
          (.single (Rational.toQ x.radicand) (x.decode _)) (dimOf dim.val) 1)) ⦄ := by
    obtain ⟨one,vo,eo,h⟩ := unary_round hm x dim
    rw [← positive_round hm vo (by rw [eo]; decide)] at h
    rw [h,← eo]
    exact radical_round_spec hm vx vo hd bd
  cases op
  case Round => exact round .nearest
  case Floor => exact round .down
  case Ceil => exact round .up
  all_goals simp [primitives.unary,ir.syntax.Op.toIr,Ir.radicalStep,
    primitives.Applied.Rep,primitives.Cause.Rep]

theorem binary_round_spec (δ : Ir.Precision) (hm : RoundMode op mode)
    (vx : x.Valid) (vs : Rational.Valid s) (hd : DimShape dim.val) (bd : DimBound dim.val)
    {stepDim : alloc.vec.Vec (Usize × I64)} (he : DimShape stepDim.val)
    (eq : dimOf dim.val = dimOf stepDim.val) :
    primitives.binary op ⟨.Radical x,dim⟩ ⟨.Num s,stepDim⟩ ⦃ r =>
      r.Rep (Ir.Op.apply δ op.toIr [(⟨.Radical x,dim⟩ : primitives.Operand).toValue,
        (⟨.Num s,stepDim⟩ : primitives.Operand).toValue]) ⦄ := by
  have hy : primitives.Operand.Ok ⟨.Num s,stepDim⟩ :=
    ⟨vs,he,fun h => (h trivial).elim⟩
  have H := radical_round_spec hm vx vs hd bd
  rw [binary_round hm _ _ _ _ hd he eq]
  cases hm <;> simpa [Ir.Op.apply,ir.syntax.Op.toIr,primitives.Operand.view_toValue hy,
    primitives.Operand.view,primitives.Sc.toIr,← eq,
    show Ir.view (⟨.Radical x,dim⟩ : primitives.Operand).toValue =
      some ((primitives.Sc.Radical x).toIr, dimOf dim.val) from rfl] using H

end Lemma.Link.Quadratic
