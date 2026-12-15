module
public import Proofs.Plan.TypesDim6

/-! Package PT-T: the step of the loop of `dim_combine` keeps the invariant. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- What a step leaves. -/
def Tt_DPost (A B : List (Usize × I64)) (s : Bool) (i j : Nat)
    (r : ControlFlow (alloc.vec.Vec (Usize × I64) × Bool × Usize × Usize)
      (alloc.vec.Vec (Usize × I64) × Bool)) : Prop :=
  match r with
  | done _ => False
  | cont (out', fits', i', j') =>
    Tt_DInv A B s out'.val fits' i'.val j'.val ∧
      (A.length - i'.val) + (B.length - j'.val) < (A.length - i) + (B.length - j)

/-- The tail of the step. -/
theorem Tt_dtail_spec (out : alloc.vec.Vec (Usize × I64)) (m i4 j1 : Usize) (sum1 : I128)
    (hcap : out.val.length < Usize.max) :
    (if sum1 != 0#i128 then do
        let b1 ← plan.types.fits_i64 sum1
        if b1 = true then do
          let i5 ← lift (IScalar.cast .I64 sum1)
          let out1 ← alloc.vec.Vec.push out (m, i5)
          ok (cont (out1, true, i4, j1))
        else ok (cont (out, false, i4, j1))
      else
        (ok (cont (out, true, i4, j1)) :
          Result (ControlFlow (alloc.vec.Vec (Usize × I64) × Bool × Usize × Usize)
            (alloc.vec.Vec (Usize × I64) × Bool)))) ⦃ r =>
      (sum1.val = 0 ∧ r = cont (out, true, i4, j1)) ∨
      (sum1.val ≠ 0 ∧ -(2 : Int) ^ 63 ≤ sum1.val ∧ sum1.val < 2 ^ 63 ∧
        ∃ (out1 : alloc.vec.Vec (Usize × I64)) (e : I64), e.val = sum1.val ∧
          out1.val = out.val ++ [(m, e)] ∧ r = cont (out1, true, i4, j1)) ∨
      (sum1.val ≠ 0 ∧ ¬ (-(2 : Int) ^ 63 ≤ sum1.val ∧ sum1.val < 2 ^ 63) ∧
        r = cont (out, false, i4, j1)) ⦄ := by
  by_cases h0 : sum1.val = 0
  · have : (sum1 != 0#i128) = false := by simp; scalar_tac
    simp only [this, Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact Or.inl ⟨h0, trivial⟩
  · have : (sum1 != 0#i128) = true := by simp; scalar_tac
    simp only [this, ↓reduceIte]
    refine spec_mono (Tt_emit out true m sum1 i4 j1 hcap) ?_
    intro r hr
    rcases hr with ⟨h1, h2, out1, e, h3, h4, h5⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h0, h1, h2, out1, e, h3, h4, h5⟩)
    · exact Or.inr (Or.inr ⟨h0, h1, h2⟩)

theorem Tt_dstep2_spec (a b : Slice (Usize × I64)) (sign : I128) (s : Bool)
    (hsign : sign.val = sgn s) (ha : DimShape a.val) (hb : DimShape b.val)
    (hlen : a.val.length + b.val.length < Usize.max)
    (out : alloc.vec.Vec (Usize × I64)) (i j : Usize)
    (hI : Tt_DInv a.val b.val s out.val true i.val j.val)
    (hc : i.val < a.val.length ∨ j.val < b.val.length) :
    Tt_dstep2 a b sign out true i j ⦃ r => Tt_DPost a.val b.val s i.val j.val r ⦄ := by
  have hsg : sign.val = 1 ∨ sign.val = -1 := by rw [hsign]; unfold sgn; split_ifs <;> simp
  have hI2 : MergeInv s a.val b.val out.val i.val j.val := by
    rcases hI.2.2.2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (by simp)
  have hi := hI.1
  have hj := hI.2.1
  have hcap : out.val.length < Usize.max := by have := hI2.2.2.2.2.2.2; omega
  unfold Tt_dstep2
  by_cases hia : i.val < a.val.length <;> by_cases hjb : j.val < b.val.length
  · obtain ⟨u, e, hx⟩ : ∃ u e, a.val[i.val] = (u, e) := ⟨_, _, rfl⟩
    obtain ⟨v, f, hy⟩ : ∃ v f, b.val[j.val] = (v, f) := ⟨_, _, rfl⟩
    have hxe : e.val ≠ 0 := ha.2 (u, e) (by rw [← hx]; exact List.getElem_mem hia)
    have hyf : f.val ≠ 0 := hb.2 (v, f) (by rw [← hy]; exact List.getElem_mem hjb)
    have hA1 : a.val[i.val].1 = u := by rw [hx]
    have hA2 : a.val[i.val].2 = e := by rw [hx]
    have hB1 : b.val[j.val].1 = v := by rw [hy]
    have hB2 : b.val[j.val].2 = f := by rw [hy]
    have hsf : sign.val * f.val = sgn s * f.val := by rw [hsign]
    rcases lt_trichotomy u.val v.val with huv | huv | huv
    · step with Tt_dfront_both a b sign hsg i j hia hjb u e v f hx hy huv as ⟨m, i4, j1, sum1, hm, hi4, hj1, hs⟩
      refine spec_mono (Tt_dtail_spec out m i4 j1 sum1 hcap) ?_
      intro r hr'
      rcases hr' with ⟨h0, rfl⟩ | ⟨h0, hr1, hr2, out1, e', he', ho', rfl⟩ | ⟨h0, hn, rfl⟩
      · exact (hxe (by omega)).elim
      · have hcA : b.val.length ≤ j.val ∨ ∃ hj' : j.val < b.val.length,
            a.val[i.val].1.val < b.val[j.val].1.val :=
          Or.inr ⟨hjb, by rw [hA1, hB1]; exact huv⟩
        have := Tt_inv_A ha hb hI hia hcA (u := m) (e := e') (by rw [hA1, hm])
          (by rw [hA2]; omega)
        simp only [Tt_DPost]
        have hj1' : j1.val = j.val := by rw [hj1]
        refine ⟨?_, by omega⟩
        rw [ho', hi4, hj1]; exact this
      · exfalso; apply hn; have := e.hmin; have := e.hmax; constructor <;> scalar_tac
    · have hkey : a.val[i.val].1.val = b.val[j.val].1.val := by rw [hA1, hB1]; exact huv
      step with Tt_dfront_both_eq a b sign hsg i j hia hjb u e v f hx hy huv as ⟨m, i4, j1, sum1, hm, hi4, hj1, hs⟩
      have hsum : sum1.val = a.val[i.val].2.val + sgn s * b.val[j.val].2.val := by
        rw [hs, hA2, hB2, hsign]
      refine spec_mono (Tt_dtail_spec out m i4 j1 sum1 hcap) ?_
      intro r hr'
      rcases hr' with ⟨h0, rfl⟩ | ⟨h0, hr1, hr2, out1, e', he', ho', rfl⟩ | ⟨h0, hn, rfl⟩
      · have := Tt_inv_AB ha hb hI hia hjb hkey 0 (by omega) (out' := out.val) (Or.inl ⟨rfl, rfl⟩)
        simp only [Tt_DPost]
        refine ⟨?_, by omega⟩
        rw [hi4, hj1]; exact this
      · have := Tt_inv_AB ha hb hI hia hjb hkey sum1.val hsum
          (out' := out1.val) (Or.inr ⟨e', he', h0, by rw [ho', hm, hA1]⟩)
        simp only [Tt_DPost]
        refine ⟨?_, by omega⟩
        rw [hi4, hj1]; exact this
      · have := Tt_inv_fail_AB ha hb hI hia hjb hkey (out := out.val) (by rw [← hsum]; exact hn)
        simp only [Tt_DPost]
        refine ⟨?_, by omega⟩
        rw [hi4, hj1]; exact this
    · step with Tt_dfront_both_gt a b sign hsg i j hia hjb u e v f hx hy huv as ⟨m, i4, j1, sum1, hm, hi4, hj1, hs⟩
      have hi4' : i4.val = i.val := by rw [hi4]
      have hsum : sum1.val = sgn s * b.val[j.val].2.val := by rw [hs, hB2, hsign]
      refine spec_mono (Tt_dtail_spec out m i4 j1 sum1 hcap) ?_
      intro r hr'
      rcases hr' with ⟨h0, rfl⟩ | ⟨h0, hr1, hr2, out1, e', he', ho', rfl⟩ | ⟨h0, hn, rfl⟩
      · exfalso; apply hyf
        rw [hsum, hB2] at h0
        have hs1 : sgn s = 1 ∨ sgn s = -1 := by unfold sgn; split_ifs <;> simp
        rcases hs1 with h | h <;> rw [h] at h0 <;> omega
      · have hcB : a.val.length ≤ i.val ∨ ∃ hi' : i.val < a.val.length,
            b.val[j.val].1.val < a.val[i.val].1.val :=
          Or.inr ⟨hia, by rw [hA1, hB1]; exact huv⟩
        have := Tt_inv_B ha hb hI hjb hcB (e := e') (u := m) (by rw [hm, hB1])
          (by rw [← hsum]; exact he')
        simp only [Tt_DPost]
        refine ⟨?_, by omega⟩
        rw [ho', hi4', hj1]; exact this
      · have hcB : a.val.length ≤ i.val ∨ ∃ hi' : i.val < a.val.length,
            b.val[j.val].1.val < a.val[i.val].1.val :=
          Or.inr ⟨hia, by rw [hA1, hB1]; exact huv⟩
        have := Tt_inv_fail_B ha hb hI hjb hcB (out := out.val) (by rw [← hsum]; exact hn)
        simp only [Tt_DPost]
        refine ⟨?_, by omega⟩
        rw [hi4', hj1]; exact this
  · -- only the first dimension has measures left
    have hjb' : b.val.length ≤ j.val := by omega
    obtain ⟨u, e, hx⟩ : ∃ u e, a.val[i.val] = (u, e) := ⟨_, _, rfl⟩
    have hxe : e.val ≠ 0 := ha.2 (u, e) (by rw [← hx]; exact List.getElem_mem hia)
    have hA1 : a.val[i.val].1 = u := by rw [hx]
    have hA2 : a.val[i.val].2 = e := by rw [hx]
    step with Tt_dfront_onlyA a b sign i j hia hjb' u e hx as ⟨m, i4, j1, sum1, hm, hi4, hj1, hs⟩
    refine spec_mono (Tt_dtail_spec out m i4 j1 sum1 hcap) ?_
    intro r hr'
    rcases hr' with ⟨h0, rfl⟩ | ⟨h0, hr1, hr2, out1, e', he', ho', rfl⟩ | ⟨h0, hn, rfl⟩
    · exact (hxe (by omega)).elim
    · have hcA : b.val.length ≤ j.val ∨ ∃ hj' : j.val < b.val.length,
          a.val[i.val].1.val < b.val[j.val].1.val := Or.inl hjb'
      have := Tt_inv_A ha hb hI hia hcA (u := m) (e := e') (by rw [hA1, hm])
        (by rw [hA2]; omega)
      simp only [Tt_DPost]
      have hj1' : j1.val = j.val := by rw [hj1]
      refine ⟨?_, by omega⟩
      rw [ho', hi4, hj1]; exact this
    · exfalso; apply hn; have := e.hmin; have := e.hmax; constructor <;> scalar_tac
  · -- only the second dimension has measures left
    have hia' : a.val.length ≤ i.val := by omega
    obtain ⟨v, f, hy⟩ : ∃ v f, b.val[j.val] = (v, f) := ⟨_, _, rfl⟩
    have hyf : f.val ≠ 0 := hb.2 (v, f) (by rw [← hy]; exact List.getElem_mem hjb)
    have hB1 : b.val[j.val].1 = v := by rw [hy]
    have hB2 : b.val[j.val].2 = f := by rw [hy]
    step with Tt_dfront_onlyB a b sign hsg i j hia' hjb v f hy as ⟨m, i4, j1, sum1, hm, hi4, hj1, hs⟩
    have hi4' : i4.val = i.val := by rw [hi4]
    have hsum : sum1.val = sgn s * b.val[j.val].2.val := by rw [hs, hB2, hsign]
    refine spec_mono (Tt_dtail_spec out m i4 j1 sum1 hcap) ?_
    intro r hr'
    rcases hr' with ⟨h0, rfl⟩ | ⟨h0, hr1, hr2, out1, e', he', ho', rfl⟩ | ⟨h0, hn, rfl⟩
    · exfalso; apply hyf
      rw [hsum, hB2] at h0
      have hs1 : sgn s = 1 ∨ sgn s = -1 := by unfold sgn; split_ifs <;> simp
      rcases hs1 with h | h <;> rw [h] at h0 <;> omega
    · have hcB : a.val.length ≤ i.val ∨ ∃ hi' : i.val < a.val.length,
          b.val[j.val].1.val < a.val[i.val].1.val := Or.inl hia'
      have := Tt_inv_B ha hb hI hjb hcB (e := e') (u := m) (by rw [hm, hB1])
        (by rw [← hsum]; exact he')
      simp only [Tt_DPost]
      refine ⟨?_, by omega⟩
      rw [ho', hi4', hj1]; exact this
    · have hcB : a.val.length ≤ i.val ∨ ∃ hi' : i.val < a.val.length,
          b.val[j.val].1.val < a.val[i.val].1.val := Or.inl hia'
      have := Tt_inv_fail_B ha hb hI hjb hcB (out := out.val) (by rw [← hsum]; exact hn)
      simp only [Tt_DPost]
      refine ⟨?_, by omega⟩
      rw [hi4', hj1]; exact this
  · exfalso; omega

end Lemma.Link
