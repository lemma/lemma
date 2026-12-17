module
public import Proofs.Math.Biquadratic
public import Proofs.Math.QuadraticBasis
public import Proofs.Primitives.RootArithmetic

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link

variable {d e : ℚ}

theorem Quadratic.Rep.valid {x : math.quadratic.Quadratic} {a : Ir.Quadratic d}
    (h : Quadratic.Rep x a) : x.Valid :=
  ⟨h.c,h.k,h.basis,by rw [h.basis_eq]; exact h.nonneg⟩

theorem Quadratic.Rep.decode {x : math.quadratic.Quadratic} {a : Ir.Quadratic d}
    (h : Quadratic.Rep x a) : (primitives.Sc.Radical x).toIr = .radical (.single d a) := by
  have := h.basis_eq
  subst d
  simp [primitives.Sc.toIr,math.quadratic.Quadratic.decode,h.c_eq,h.k_eq]

theorem Biquadratic.Rep.valid {x : math.biquadratic.Biquadratic} {a : Ir.Biquadratic d e}
    (h : Biquadratic.Rep x a) : x.Valid :=
  ⟨h.c.valid,h.k.valid,Rational.Valid.unique h.c.basis h.k.basis
    (h.c.basis_eq.trans h.k.basis_eq.symm),h.basis,by rw [h.basis_eq]; exact h.nonneg⟩

theorem Biquadratic.Rep.decode {x : math.biquadratic.Biquadratic} {a : Ir.Biquadratic d e}
    (h : Biquadratic.Rep x a) : (primitives.Sc.Pair x).toIr = .radical (.pair d e a) := by
  have := h.basis_eq
  have := h.c.basis_eq
  subst d e
  simp [primitives.Sc.toIr,math.quadratic.Quadratic.decode,
    h.c.c_eq,h.c.k_eq,h.k.c_eq,h.k.k_eq]

namespace Quadratic

/-- Scalar reduction precedes attaching the dimension of a binary result. -/
def ScalarResult (call : Result primitives.Applied) (a : Ir.Radical) : Prop :=
  a.within ∧ ∃ s : primitives.Sc, call = ok (.Done (scalar s)) ∧ s.Valid ∧
    s.IsNum ∧ s.toIr = a.simplify

theorem radical_result {x : math.quadratic.Quadratic} {a : Ir.Quadratic d}
    (h : Rep x a) : ScalarResult (primitives.radical x) (.single d a) := by
  refine ⟨h.within,?_⟩
  by_cases zero : a.coefficient = 0 ∨ d = 0
  · obtain ⟨b,hb,eb⟩ := rationals_is_zero_ok h.k.wf
    obtain ⟨c,hc,ec⟩ := rationals_is_zero_ok h.basis.wf
    rw [h.k_eq] at eb
    rw [h.basis_eq] at ec
    refine ⟨.Num x.constant,?_,h.c,trivial,?_⟩
    · simp only [primitives.radical,hb,math.quadratic.radicand,hc,bind_ok,eb,ec]
      split
      · rfl
      · rw [ite_eq_left (zero.resolve_left ‹_›)]; rfl
    · simp [Ir.Radical.simplify,Ir.Quadratic.simplify,zero,primitives.Sc.toIr,h.c_eq]
  · obtain ⟨k,r⟩ := not_or.mp zero
    exact ⟨.Radical x,radical_done h k r,h.valid,trivial,by
      simp [Ir.Radical.simplify,Ir.Quadratic.simplify,zero,h.decode]⟩

theorem pair_result {x : math.biquadratic.Biquadratic} {a : Ir.Biquadratic d e}
    (h : Biquadratic.Rep x a) :
    ScalarResult (primitives.pair_result (some x)) (.pair d e a) := by
  have within : (Ir.Radical.pair d e a).within :=
    ⟨h.c.within,h.k.within,h.nonneg,h.basis_eq ▸ h.basis.fits⟩
  have reduce := Biquadratic.reduce_ok h
  by_cases drops : a.dropsSecond
  · obtain ⟨q,hq,vq⟩ := reduce.1 drops
    obtain ⟨_,s,call,valid,num,eq⟩ := radical_result vq
    refine ⟨within,s,?_,valid,num,?_⟩
    · simp only [primitives.pair_result,hq,copy_ok,bind_ok,call]
    · simpa only [Ir.Radical.simplify,drops,ite_true] using eq
  · refine ⟨within,.Pair x,?_,h.valid,trivial,?_⟩
    · simp only [primitives.pair_result,reduce.2 drops,bind_ok,scalar]
    · simp [Ir.Radical.simplify,drops,h.decode]

def ReductionResult (call : Result primitives.Applied) : Option Ir.Radical → Prop
  | none => call = ok (.Fault .PrecisionNotEnough)
  | some a => ScalarResult call a

open Classical in
theorem single_reduction {call : Result (Option math.quadratic.Quadratic)}
    {v : Ir.Quadratic d} {p : Prop} (h : Reduced call v p) :
    ReductionResult (do
      let r ← call
      match r with
      | none => ok (.Fault .PrecisionNotEnough)
      | some q => primitives.radical q)
      (if p then some (.single d v) else none) := by
  by_cases hp : p
  · obtain ⟨z,hz,hv⟩ := h.1 hp
    simp only [hp,ite_true,hz,bind_ok,ReductionResult]
    exact radical_result hv
  · simp only [h.2 hp,ite_eq_right hp,bind_ok,ReductionResult]

open Classical in
theorem pair_reduction {call : Result (Option math.biquadratic.Biquadratic)}
    {v : Ir.Biquadratic d e} {p : Prop} (h : Biquadratic.Reduced call v p) :
    ReductionResult (do let r ← call; primitives.pair_result r)
      (if p then some (.pair d e v) else none) := by
  by_cases hp : p
  · obtain ⟨z,hz,hv⟩ := h.1 hp
    simp only [hp,ite_true,hz,bind_ok,ReductionResult]
    exact pair_result hv
  · simp only [h.2 hp,ite_eq_right hp,bind_ok,ReductionResult,primitives.pair_result]

def ArithmeticOp (op : ir.syntax.Op) : Prop :=
  op = .Add ∨ op = .Sub ∨ op = .Mul ∨ op = .Div

theorem quadratic_binary {x y : math.quadratic.Quadratic}
    {a : Ir.Quadratic d} {b : Ir.Quadratic e} {op : ir.syntax.Op}
    (hop : ArithmeticOp op) (vx : Rep x a) (vy : Rep y b) :
    ReductionResult (primitives.quadratic_binary op x y) (a.arithmetic op.toIr b) := by
  have re := rebase_ok vy vx
  by_cases h : canRebase b d
  · obtain ⟨z,hz,t,vt,_,_,ht⟩ := re.1 h
    rcases hop with rfl | rfl | rfl | rfl <;>
      simp only [primitives.quadratic_binary,copy_ok,bind_ok,hz,Ir.Quadratic.arithmetic,
        ht,ir.syntax.Op.toIr,Ir.Quadratic.combine]
    · exact single_reduction (add_ok vx vt)
    · exact single_reduction (subtract_ok vx vt)
    · exact single_reduction (multiply_ok vx vt)
    · exact single_reduction (divide_ok vx vt)
  · have hn : b.inBasis d = none := by
      unfold canRebase Ir.Quadratic.rebaseFits at h
      push Not at h
      simpa [Ir.Quadratic.inBasis,h.1,h.2.1,h.2.2.1] using h.2.2.2
    rcases hop with rfl | rfl | rfl | rfl <;>
      simp [primitives.quadratic_binary,copy_ok,re.2 h,Ir.Quadratic.arithmetic,
        hn,ir.syntax.Op.toIr,ReductionResult]
    · exact pair_reduction (Biquadratic.pair_ok vx vy false)
    · exact pair_reduction (Biquadratic.pair_ok vx vy true)

private theorem multiply_distinct {x y : math.quadratic.Quadratic}
    {a : Ir.Quadratic d} {b : Ir.Quadratic e} (vx : Rep x a) (vy : Rep y b)
    (ne : e ≠ d) : math.quadratic.multiply x y = ok none := by
  obtain ⟨s,hs,h⟩ := spec_imp_exists (rationals_same_spec vx.basis.wf vy.basis.wf)
  rw [Rational.eq_iff vx.basis.wf vy.basis.wf] at h
  have diff : s ≠ true := fun eq =>
    ne (vy.basis_eq.symm.trans ((h.mp eq).symm.trans vx.basis_eq))
  simp only [math.quadratic.multiply,hs,bind_ok,ite_eq_right diff]

theorem pair_product {r s : ℚ} {x y : math.biquadratic.Biquadratic}
    {a : Ir.Biquadratic d e} {b : Ir.Biquadratic r s}
    (vx : Biquadratic.Rep x a) (vy : Biquadratic.Rep y b) :
    ReductionResult (do
      let z ← math.biquadratic.multiply x y
      primitives.pair_result z) (a.product b) := by
  by_cases eq : r = d ∧ s = e
  · obtain ⟨rfl,rfl⟩ := eq
    unfold Ir.Biquadratic.product
    rw [dite_eq_left ⟨rfl,rfl⟩]
    exact pair_reduction (Biquadratic.multiply_ok vx vy)
  unfold Ir.Biquadratic.product
  rw [dite_eq_right eq]
  obtain ⟨u,hu,h⟩ := spec_imp_exists (rationals_same_spec vx.basis.wf vy.basis.wf)
  rw [Rational.eq_iff vx.basis.wf vy.basis.wf] at h
  simp only [math.biquadratic.multiply,hu,bind_ok,h]
  split
  · rename_i same
    have ne : r ≠ d := fun he => eq ⟨he,vy.basis_eq.symm.trans (same.symm.trans vx.basis_eq)⟩
    simp only [copy_ok,multiply_distinct vx.c vy.c ne,multiply_distinct vx.c vy.k ne,
      multiply_distinct vx.k vy.c ne,multiply_distinct vx.k vy.k ne,math.biquadratic.sum,
      math.biquadratic.scale,bind_ok,ReductionResult,primitives.pair_result]
  · simp only [bind_ok,ReductionResult,primitives.pair_result]

end Quadratic
end Lemma.Link
