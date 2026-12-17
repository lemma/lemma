module
public import Proofs.Primitives.SquareRoot

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs
open Lemma.math.quadratic
namespace Lemma.Link.Quadratic

variable {d : ℚ} {x y : math.quadratic.Quadratic} {a b : Ir.Quadratic d}

theorem Rep.unique (hx : Rep x a) (hy : Rep y a) : x = y := by
  have c := Rational.Valid.unique hx.c hy.c (hx.c_eq.trans hy.c_eq.symm)
  have k := Rational.Valid.unique hx.k hy.k (hx.k_eq.trans hy.k_eq.symm)
  have r := Rational.Valid.unique hx.basis hy.basis (hx.basis_eq.trans hy.basis_eq.symm)
  cases x
  cases y
  congr

theorem rebase_self_field (hx : Rep x a) (hy : Rep y b) :
    rebase x y = ok (some x) := by
  obtain ⟨s,hs,eq⟩ := spec_imp_exists (rationals_same_spec hx.basis.wf hy.basis.wf)
  have same := Rational.Valid.unique hx.basis hy.basis (hx.basis_eq.trans hy.basis_eq.symm)
  simp [rebase,hs,eq.mpr same]

def scalar (s : primitives.Sc) : primitives.Operand := ⟨s,alloc.vec.Vec.new _⟩

theorem radical_done (h : Rep x a) (hk : a.coefficient ≠ 0) (hd : d ≠ 0) :
    primitives.radical x = ok (.Done (scalar (.Radical x))) := by
  obtain ⟨b,hb,eb⟩ := rationals_is_zero_ok h.k.wf
  obtain ⟨c,hc,ec⟩ := rationals_is_zero_ok h.basis.wf
  have bk := mt eb.mp (by rwa [h.k_eq])
  have ck := mt ec.mp (by rwa [h.basis_eq])
  simp only [primitives.radical, hb, ite_eq_right bk, math.quadratic.radicand,
    hc, ite_eq_right ck, bind_ok, scalar]

private theorem copied_empty :
    primitives.copied (alloc.vec.Vec.deref (alloc.vec.Vec.new (Usize × I64))) =
      ok (alloc.vec.Vec.new _) := by
  obtain ⟨v,hv,eq⟩ := spec_imp_exists (copied_spec
    (alloc.vec.Vec.deref (alloc.vec.Vec.new (Usize × I64))))
  rw [hv,ok.injEq]
  exact (alloc.vec.Vec.eq_iff ..).mpr eq

private theorem sum_empty :
    primitives.dimension_sum (alloc.vec.Vec.deref (alloc.vec.Vec.new (Usize × I64)))
      (alloc.vec.Vec.deref (alloc.vec.Vec.new (Usize × I64))) =
        ok (some (alloc.vec.Vec.new _)) := by
  let z := alloc.vec.Vec.deref (alloc.vec.Vec.new (Usize × I64))
  have hs : DimShape z.val := by simpa [z] using DimShape.nil
  have hb : DimBound z.val := by simp [z,DimBound]
  obtain ⟨_,eq,w,rfl,hw,ew⟩ := spec_imp_exists (dimension_sum_spec hs hs hb hb
    (by simp [z]; have := usize_large; omega))
  have empty : w.val = [] := (dimOf_eq_zero_iff hw).mp (by simpa [z,dimOf] using ew)
  have he : w = alloc.vec.Vec.new _ := (alloc.vec.Vec.eq_iff ..).mpr (by simp [empty])
  rwa [he] at eq

/-- For every positive irrational root and representable rational shift,
the primitive dispatcher keeps the intermediate sums symbolic and returns
the original rational exactly after multiplication. -/
theorem binary_reconstruction {r offset : math.rationals.Rational} (hr : Rational.Valid r)
    (ho : Rational.Valid offset) (irr : Irrational √(Rational.toQ r : ℝ)) :
    ∃ x y, primitives.square_root r = ok (.Done (scalar (.Radical y))) ∧
      primitives.binary .Add (scalar (.Radical y)) (scalar (.Num offset)) =
        ok (.Done (scalar (.Radical x))) ∧
      primitives.binary .Sub (scalar (.Radical x)) (scalar (.Num offset)) =
        ok (.Done (scalar (.Radical y))) ∧
      primitives.binary .Mul (scalar (.Radical y)) (scalar (.Radical y)) =
        ok (.Done (scalar (.Num r))) ∧
      Rep x ((Ir.Quadratic.root (Rational.toQ r)).add (.rational (Rational.toQ offset))) ∧
      Rep y (Ir.Quadratic.root (Rational.toQ r)) := by
  have pos : 0 < Rational.toQ r := by
    by_contra! h
    have hz := Real.sqrt_eq_zero_of_nonpos (show (Rational.toQ r : ℝ) ≤ 0 by exact_mod_cast h)
    simp [hz] at irr
  obtain ⟨first,shift,x,y,diff,res,hf,hs,hx,hy,hsub,hmul,ec,_,vx,vy,vr⟩ :=
    reconstruction hr ho pos.le
  rw [hy,ok.injEq,Option.some.injEq] at hf
  subst first
  obtain ⟨arg,harg,varg⟩ := rational_ok ho vy
  rw [hs,ok.injEq] at harg
  subst arg
  have zero := vy.within.2.2.1
  have one := vy.within.2.2.2
  change Ir.Fits 0 at zero
  change Ir.Fits 1 at one
  obtain ⟨z,hz,vz⟩ := (subtract_ok vx varg).1 (by
    simp [budget,Ir.Quadratic.coefficientsFit,Ir.Quadratic.sub,Ir.Quadratic.add,Ir.Quadratic.rational,
      Ir.Quadratic.root,zero,one])
  rw [hsub,ok.injEq,Option.some.injEq] at hz
  subst z
  have red : Rep diff (Ir.Quadratic.root (Rational.toQ r)) := by
    simpa [Ir.Quadratic.sub,Ir.Quadratic.add,Ir.Quadratic.rational,Ir.Quadratic.root] using vz
  have same := red.unique vy
  subst diff
  have reuse : rational offset x = ok shift := by
    have eq := Rational.Valid.unique vx.basis vy.basis (vx.basis_eq.trans vy.basis_eq.symm)
    simpa only [rational,eq] using hs
  have empty : DimShape (alloc.vec.Vec.new (Usize × I64)).val := by simp [DimShape]
  have sameEmpty := same_dimension_true empty empty rfl
  have doneX := radical_done vx (by simp [Ir.Quadratic.add,Ir.Quadratic.rational,Ir.Quadratic.root]) pos.ne'
  have doneY := radical_done vy (by simp [Ir.Quadratic.root]) pos.ne'
  refine ⟨x,y,?_,?_,?_,?_,vx,vy⟩
  · obtain ⟨k,hk,h⟩ := spec_imp_exists (Approximate.square_root_classification hr)
    cases k with
    | OutsideDomain => exact absurd h (not_lt.mpr pos.le)
    | Rational q => exact (irr ⟨Rational.toQ q,h.2.2⟩).elim
    | Radical p => simp only [primitives.square_root,hk,rational_clone_eq,hy,bind_ok,doneY]
  · simp only [primitives.binary,scalar,primitives.checked_symbolic,primitives.symbolic_binary,primitives.symbolic_scalars,
      primitives.quadratic_binary,rational_clone_eq,copy_ok,hs,
      rebase_self_field varg vy,hx,doneX,bind_ok,copied_empty,sameEmpty,ite_true,Bool.false_eq_true,ite_false]
  · simp only [primitives.binary,scalar,primitives.checked_symbolic,primitives.symbolic_binary,primitives.symbolic_scalars,
      primitives.quadratic_binary,rational_clone_eq,copy_ok,reuse,
      rebase_self_field varg vx,hsub,doneY,bind_ok,copied_empty,sameEmpty,ite_true,Bool.false_eq_true,ite_false]
  · obtain ⟨b,hb,eb⟩ := rationals_is_zero_ok vr.k.wf
    have bz := eb.mpr vr.k_eq
    simp only [primitives.binary,scalar,primitives.checked_symbolic,primitives.symbolic_binary,primitives.symbolic_scalars,
      primitives.quadratic_binary,copy_ok,rebase_self_field vy vy,hmul,bind_ok,sum_empty,
      Bool.false_eq_true,ite_false,primitives.radical,hb,bz,ite_true,ec,primitives.plain,primitives.made]

end Lemma.Link.Quadratic
