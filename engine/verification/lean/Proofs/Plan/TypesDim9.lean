module
public import Proofs.Plan.TypesDim8

/-! `dim_scale` scales a dimension, or gives none when an exponent is beyond an
`i64`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- What the loop of `dim_scale` keeps true. -/
def Tt_DSInv (d : List (Usize × I64)) (k : Int) (out : List (Usize × I64)) (fits : Bool)
    (i : Nat) : Prop :=
  i ≤ d.length ∧
    ((fits = true ∧ DimShape out ∧ dimOf out = k • dimOf (d.take i) ∧
        (∀ p ∈ out, ∀ q ∈ d.drop i, p.1.val < q.1.val) ∧ out.length ≤ i) ∨
      (fits = false ∧ ¬ (k • dimOf d).Fits64))

theorem Tt_DSInv.start (d : List (Usize × I64)) (k : Int) :
    Tt_DSInv d k [] true 0 :=
  ⟨by simp, Or.inl ⟨rfl, DimShape.nil, by simp [dimOf], by simp, by simp⟩⟩

theorem Tt_dsinv_take {d : List (Usize × I64)} {k : Int} {i : Nat} (hi : i < d.length) :
    k • dimOf (d.take (i + 1)) = k • dimOf (d.take i) +
      Finsupp.single d[i].1.val (k * d[i].2.val) := by
  rw [List.take_succ_eq_append_getElem hi, dimOf_append, dimOf_singleton, smul_add]
  simp [Finsupp.smul_single]

theorem Tt_dsinv_ok {d out : List (Usize × I64)} {k : Int} {i : Nat} (hd : DimShape d)
    (h : Tt_DSInv d k out true i) (hi : i < d.length) {e' : I64}
    (he : e'.val = k * d[i].2.val) (hne : e'.val ≠ 0) :
    Tt_DSInv d k (out ++ [(d[i].1, e')]) true (i + 1) := by
  obtain ⟨h1, ⟨-, hs, hdim, hlt, hl⟩ | ⟨h, _⟩⟩ := h
  swap
  · exact absurd h (by simp)
  have hmem : d[i] ∈ d.drop i := by rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self
  refine ⟨hi, Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩⟩
  · exact hs.snoc (fun q hq => hlt q hq d[i] hmem) hne
  · rw [dimOf_append, hdim, dimOf_singleton, Tt_dsinv_take hi, he]
  · intro p hp q hq
    rcases List.mem_append.mp hp with hp | hp
    · exact hlt p hp q (mem_drop_succ hi hq)
    · rw [List.mem_singleton.mp hp]; exact hd.lt_drop hi hq
  · simp only [List.length_append, List.length_singleton]; omega

theorem Tt_dsinv_zero {d out : List (Usize × I64)} {k : Int} {i : Nat}
    (h : Tt_DSInv d k out true i) (hi : i < d.length) (he : k * d[i].2.val = 0) :
    Tt_DSInv d k out true (i + 1) := by
  obtain ⟨h1, ⟨-, hs, hdim, hlt, hl⟩ | ⟨h, _⟩⟩ := h
  swap
  · exact absurd h (by simp)
  refine ⟨hi, Or.inl ⟨rfl, hs, ?_, ?_, by omega⟩⟩
  · rw [hdim, Tt_dsinv_take hi, he]; simp
  · intro p hp q hq
    exact hlt p hp q (mem_drop_succ hi hq)

theorem Tt_dsinv_fail {d out : List (Usize × I64)} {k : Int} {i : Nat} (hd : DimShape d)
    (hi : i < d.length)
    (hn : ¬ (-(2 : Int) ^ 63 ≤ k * d[i].2.val ∧ k * d[i].2.val < 2 ^ 63)) :
    Tt_DSInv d k out false (i + 1) := by
  refine ⟨hi, Or.inr ⟨rfl, ?_⟩⟩
  apply Tt_notFits (m := d[i].1.val)
  simp only [Finsupp.smul_apply, smul_eq_mul]
  rw [Lemma.Proofs.dimOf_mem hd (List.getElem_mem hi)]
  exact hn

theorem Tt_scale_bounds (k c : I128) (f : I64) (hk : k.val.natAbs < 2 ^ 64) (hcv : c.val = f.val) :
    I128.min ≤ k.val * c.val ∧ k.val * c.val ≤ I128.max := by
  have h1 := f.hmin
  have h2 := f.hmax
  have hk1 : -(2 ^ 64 : Int) < k.val ∧ k.val < 2 ^ 64 := by omega
  rw [hcv]
  simp only [I128.min, I128.max, I128.numBits, IScalarTy.numBits] at *
  norm_num at *
  constructor <;> nlinarith [hk1.1, hk1.2]

/-- The step of `dim_scale` after the exponent was multiplied. -/
theorem Tt_dscale_tail (out : alloc.vec.Vec (Usize × I64)) (fits : Bool) (u : Usize) (x : I128)
    (i : Usize) (hcap : out.val.length < Usize.max) (hi : i.val < Usize.max) :
    (do
      let (out1, fits1) ←
        if x != 0#i128 then do
          let b ← plan.types.fits_i64 x
          if b = true then do
            let i5 ← lift (IScalar.cast .I64 x)
            let out2 ← alloc.vec.Vec.push out (u, i5)
            ok (out2, fits)
          else ok (out, false)
        else ok (out, fits)
      let i5 ← i + 1#usize
      ok (cont (out1, fits1, i5)) : Result (ControlFlow (alloc.vec.Vec (Usize × I64) × Bool × Usize)
        (alloc.vec.Vec (Usize × I64) × Bool))) ⦃ r =>
      (x.val = 0 ∧ ∃ i5 : Usize, i5.val = i.val + 1 ∧ r = cont (out, fits, i5)) ∨
      (x.val ≠ 0 ∧ -(2 : Int) ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 ∧
        ∃ (out2 : alloc.vec.Vec (Usize × I64)) (e : I64) (i5 : Usize), e.val = x.val ∧
          out2.val = out.val ++ [(u, e)] ∧ i5.val = i.val + 1 ∧ r = cont (out2, fits, i5)) ∨
      (x.val ≠ 0 ∧ ¬ (-(2 : Int) ^ 63 ≤ x.val ∧ x.val < 2 ^ 63) ∧
        ∃ i5 : Usize, i5.val = i.val + 1 ∧ r = cont (out, false, i5)) ⦄ := by
  by_cases h0 : x.val = 0
  · have : ¬ (x != 0#i128) = true := by simp; scalar_tac
    simp only [this, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    step as ⟨i5, hi5⟩
    exact Or.inl ⟨h0, i5, hi5, rfl⟩
  · have : (x != 0#i128) = true := by simp; scalar_tac
    simp only [this, ↓reduceIte]
    step with Tt_fits_i64 x as ⟨b1, hb1⟩
    by_cases hb : b1 = true
    · have hr := hb1.mp hb
      simp only [hb, ↓reduceIte]
      step as ⟨e, he⟩
      step as ⟨out2, ho2⟩
      step as ⟨i5, hi5⟩
      refine Or.inr (Or.inl ⟨h0, hr.1, hr.2, out2, e, i5, ?_, ?_, hi5, rfl⟩)
      · rw [he, IScalar.cast_val_eq]
        simp only [IScalarTy.numBits]
        have : min 64 128 = 64 := by norm_num
        rw [this]
        apply Int.bmod_eq_of_le <;> omega
      · rw [ho2]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      step as ⟨i5, hi5⟩
      exact Or.inr (Or.inr ⟨h0, fun h => hb (hb1.mpr h), i5, hi5, rfl⟩)

theorem Tt_dim_scale_loop (d : Slice (Usize × I64)) (k : I128) (hk : k.val.natAbs < 2 ^ 64)
    (hd : DimShape d.val) :
    plan.types.dim_scale_loop d k (alloc.vec.Vec.new (Usize × I64)) true 0#usize ⦃ r =>
      (r.2 = true ∧ DimShape r.1.val ∧ dimOf r.1.val = k.val • dimOf d.val) ∨
      (r.2 = false ∧ ¬ (k.val • dimOf d.val).Fits64) ⦄ := by
  unfold plan.types.dim_scale_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I64) × Bool × Usize) =>
      d.val.length - q.2.2.val)
    (inv := fun q => Tt_DSInv d.val k.val q.1.val q.2.1 q.2.2.val)
  · rintro ⟨out, fits, i⟩ hinv
    simp only at hinv ⊢
    unfold plan.types.dim_scale_loop.body
    have hla := Slice.len_val d
    by_cases hf : fits = true
    · subst hf
      by_cases hlt : i < d.len
      · have hi : i.val < d.val.length := by scalar_tac
        have hcap : out.val.length < Usize.max := by
          rcases hinv.2 with ⟨_, _, _, _, hl⟩ | ⟨h, _⟩
          · have := d.property; omega
          · exact absurd h (by simp)
        have hiM : i.val < Usize.max := by scalar_tac
        simp only [hlt, ↓reduceIte]
        obtain ⟨u, e, hx⟩ : ∃ u e, d.val[i.val] = (u, e) := ⟨_, _, rfl⟩
        have eA : d.index_usize i = ok (u, e) := by rw [Tt_idx d i hi, hx]
        simp only [eA, Std.bind_ok]
        step as ⟨c, hc⟩
        have hcv := Tt_cast_i128 _ c hc
        have hmb := Tt_scale_bounds k c e hk hcv
        step as ⟨x, hx2⟩
        refine spec_mono (Tt_dscale_tail out true u x i hcap hiM) ?_
        intro r hr
        have hxe : x.val = k.val * d.val[i.val].2.val := by rw [hx2, hcv, hx]
        have hd1 : d.val[i.val].1 = u := by rw [hx]
        rcases hr with ⟨h0, i5, hi5, rfl⟩ | ⟨h0, hr1, hr2, out2, e', i5, he', ho', hi5', rfl⟩ |
            ⟨h0, hn, i5, hi5, rfl⟩
        · have := Tt_dsinv_zero hinv hi (by rw [← hxe]; exact h0)
          dsimp only
          rw [hi5]
          exact ⟨this, by omega⟩
        · have hne : e'.val ≠ 0 := by rw [he']; exact h0
          have := Tt_dsinv_ok hd hinv hi (e' := e') (by rw [he', hxe]) hne
          rw [hd1] at this
          dsimp only
          rw [ho', hi5']
          exact ⟨this, by omega⟩
        · have := Tt_dsinv_fail (out := out.val) hd hi (by rw [← hxe]; exact hn)
          dsimp only
          rw [hi5]
          exact ⟨this, by omega⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hi : i.val = d.val.length := by
          have := hinv.1; scalar_tac
        rcases hinv.2 with ⟨_, hs, hdim, _, _⟩ | ⟨h, _⟩
        · refine Or.inl ⟨trivial, hs, ?_⟩
          rw [hdim, hi, List.take_length]
        · exact absurd h (by simp)
    · have hf' : fits = false := by simpa using hf
      subst hf'
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      rcases hinv.2 with ⟨h, _⟩ | ⟨_, hn⟩
      · exact absurd h (by simp)
      · exact Or.inr ⟨trivial, hn⟩
  · exact Tt_DSInv.start _ _

theorem Tt_dim_scale (d : Slice (Usize × I64)) (k : I128) (hk : k.val.natAbs < 2 ^ 64)
    (hd : DimShape d.val) :
    plan.types.dim_scale d k (alloc.vec.Vec.new (Usize × I64)) ⦃ r =>
      match r with
      | some v => DimShape v.val ∧ dimOf v.val = k.val • dimOf d.val
      | none => ¬ (k.val • dimOf d.val).Fits64 ⦄ := by
  unfold plan.types.dim_scale
  step with Tt_dim_scale_loop d k hk hd as ⟨out, fits, hr⟩
  rcases hr with ⟨hf, h1, h2⟩ | ⟨hf, h1⟩
  · subst hf
    simp only [↓reduceIte, spec_ok]
    exact ⟨h1, h2⟩
  · subst hf
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact h1

end Lemma.Link
