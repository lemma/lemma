module
public import Proofs.Machine.BytesNaturalDivision
public import Proofs.Room.U2HnfRoom

/-! Connect signed operations to their actual magnitude buffers, including
the additional sum and difference for a negative nonmultiple. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QueryHnf Lemma.Link.HeapSpec Lemma.Ir.Hnf Lemma.math.naturals

namespace Lemma.Machine.LimbBytes

theorem hnfLimit {n : Nat} (h : n ≤ 2 * roomLimbs + 2) : n ≤ graphLimit := by
  have bound : n ≤ 2 * 2 ^ 30 + 2 := by
    have := roomLimbs_le
    omega
  exact bound.trans (by decide)

theorem signedMagnitude {s m r} (eq : eval.query.hnf.signed s m = ok r) : r.magnitude = m := by
  unfold eval.query.hnf.signed at eq
  obtain ⟨b,-,h⟩ := (bind_eq_ok _ _ _).mp eq
  split_ifs at h <;> rw [Result.ok.injEq] at h <;> subst r <;> rfl

theorem signedProduct {x y r : eval.query.hnf.Integer}
    (bound : x.magnitude.limbs.val.length + y.magnitude.limbs.val.length ≤ 2 * roomLimbs)
    (call : eval.query.hnf.multiply x y = ok r) : ProductSpace x.magnitude y.magnitude r.magnitude := by
  unfold eval.query.hnf.multiply at call
  obtain ⟨s,-,eq⟩ := (bind_eq_ok _ _ _).mp call
  obtain ⟨m,mul,sign⟩ := (bind_eq_ok _ _ _).mp eq
  rw [signedMagnitude sign]
  have := roomLimbs_lt
  exact productSpace (hnfLimit (by omega)) (by omega) mul

theorem signedSum {x y r : eval.query.hnf.Integer}
    (lx : x.magnitude.limbs.val.length ≤ roomLimbs)
    (ly : y.magnitude.limbs.val.length ≤ 2 * roomLimbs)
    (call : eval.query.hnf.add x y = ok r) : SumSpace x.negative y.negative x.magnitude y.magnitude r.magnitude := by
  have := roomLimbs_lt
  unfold eval.query.hnf.add at call
  unfold SumSpace
  split_ifs at call ⊢
  · obtain ⟨m,sum,sign⟩ := (bind_eq_ok _ _ _).mp call
    rw [signedMagnitude sign]
    exact (addSpace (hnfLimit (by omega)) (hnfLimit (by omega)) (by omega) (by omega) sum)
  obtain ⟨o,cmp,branch⟩ := (bind_eq_ok _ _ _).mp call
  cases o with
  | Less =>
    obtain ⟨m,sub,sign⟩ := (bind_eq_ok _ _ _).mp branch
    rw [signedMagnitude sign]
    exact .inr (.inl ⟨cmp,subSpace (hnfLimit (by omega)) sub⟩)
  | Greater =>
    obtain ⟨m,sub,sign⟩ := (bind_eq_ok _ _ _).mp branch
    rw [signedMagnitude sign]
    exact .inl ⟨cmp,subSpace (hnfLimit (by omega)) sub⟩
  | Equal =>
    change eval.query.hnf.zero = ok r at branch
    unfold eval.query.hnf.zero at branch
    obtain ⟨m,cz,sign⟩ := (bind_eq_ok _ _ _).mp branch
    rw [signedMagnitude sign]
    exact .inr (.inr ⟨cmp,cz,zeroSpace cz⟩)

def Correction (x y : eval.query.hnf.Integer) (u : Division) (d : eval.query.hnf.Division) : Prop :=
  x.negative = true → Natural.value u.remainder ≠ 0 →
    ∃ unit raw, one = ok unit ∧ raw.val.length = 1 ∧ NormalSpace raw unit ∧
      AddSpace u.quotient unit d.quotient.magnitude ∧ SubSpace y.magnitude u.remainder d.remainder.magnitude

theorem correction {x y : eval.query.hnf.Integer} {u : Division} {d}
    (call : eval.query.hnf.divide x y = ok d)
    (div : divide x.magnitude y.magnitude = ok u) (wr : Natural.Wf u.remainder)
    (lq : u.quotient.limbs.val.length ≤ roomLimbs) (ly : y.magnitude.limbs.val.length ≤ roomLimbs) :
    Correction x y u d := by
  intro neg nz
  obtain ⟨b,z,hz⟩ := spec_imp_exists (Lemma.Proofs.is_zero_spec wr)
  have no : b = false := by cases b <;> simp_all
  unfold eval.query.hnf.divide at call
  obtain ⟨t,-,h⟩ := (bind_eq_ok _ _ _).mp call
  obtain ⟨v,-,next⟩ := (bind_eq_ok _ _ _).mp h
  simp only [div,bind_ok,neg,z,no,Bool.false_eq_true,↓reduceIte] at next
  obtain ⟨unit,raw,co,-,len,ns⟩ := smallSpace 1#u32
  have get : one = ok unit := co
  rw [get,bind_ok] at next
  obtain ⟨q,add,tail⟩ := (bind_eq_ok _ _ _).mp next
  obtain ⟨i,sign,tail⟩ := (bind_eq_ok _ _ _).mp tail
  obtain ⟨r,sub,tail⟩ := (bind_eq_ok _ _ _).mp tail
  obtain ⟨j,sign',eq⟩ := (bind_eq_ok _ _ _).mp tail
  rw [Result.ok.injEq] at eq
  subst d
  have lu := (normalBound ns).trans len.le
  have := roomLimbs_lt
  refine ⟨unit,raw,get,len,ns,?_,?_⟩
  · dsimp only; rw [signedMagnitude sign]
    exact addSpace (hnfLimit (by omega)) (hnfLimit (by omega)) (by omega) (by omega) add
  · dsimp only; rw [signedMagnitude sign']
    exact subSpace (hnfLimit (by omega)) sub

end Lemma.Machine.LimbBytes
