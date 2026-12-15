module
public import Proofs.Plan.TypesDim3

/-! Package PT-T: the front of the step of `dim_combine` merges the next measure. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_idx {α : Type} (v : Slice α) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i = ok v.val[i.val] :=
  Tt_eq_of_spec (Slice.index_usize_spec v i h)

theorem Tt_cast_i128 (f : I64) (c : I128) (hc : c = IScalar.cast .I128 f) : c.val = f.val := by
  rw [hc, IScalar.cast_val_eq]
  simp only [IScalarTy.numBits]
  have : min 128 64 = 64 := by norm_num
  rw [this]
  have := f.hmin
  have := f.hmax
  apply Int.bmod_eq_of_le <;> scalar_tac

theorem Tt_mul_bounds (sign c : I128) (f : I64) (hsg : sign.val = 1 ∨ sign.val = -1)
    (hcv : c.val = f.val) :
    -(2 : Int) ^ 63 ≤ sign.val * c.val ∧ sign.val * c.val ≤ 2 ^ 63 := by
  have := f.hmin
  have := f.hmax
  rcases hsg with h | h <;> rw [h, hcv] <;> constructor <;> scalar_tac

theorem Tt_dfront_both (a b : Slice (Usize × I64)) (sign : I128) (hsg : sign.val = 1 ∨ sign.val = -1)
    (i j : Usize) (hia : i.val < a.val.length) (hjb : j.val < b.val.length)
    (u : Usize) (e : I64) (v : Usize) (f : I64) (hx : a.val[i.val] = (u, e))
    (hy : b.val[j.val] = (v, f)) (huv : u.val < v.val) :
    Tt_dfront a b sign i j ⦃ r => r.1 = u ∧ r.2.1.val = i.val + 1 ∧ r.2.2.1 = j ∧
      r.2.2.2.val = e.val ⦄ := by
  have hla := Slice.len_val a
  have hlb := Slice.len_val b
  have h1 : ¬ j ≥ b.len := by scalar_tac
  have h2 : i < a.len := by scalar_tac
  have h3 : ¬ i ≥ a.len := by scalar_tac
  have h4 : j < b.len := by scalar_tac
  have eA : a.index_usize i = ok (u, e) := by rw [Tt_idx a i hia, hx]
  have eB : b.index_usize j = ok (v, f) := by rw [Tt_idx b j hjb, hy]
  have hle : u.val ≤ v.val := huv.le
  have hnle : ¬ v.val ≤ u.val := by omega
  unfold Tt_dfront
  simp [h1, h2, h3, h4, eA, eB, hle, hnle]
  clear hle hnle
  step as ⟨c, hc⟩
  have hcv := Tt_cast_i128 _ c hc
  have hmb := Tt_mul_bounds sign c _ hsg hcv
  step as ⟨x, hx2⟩
  step as ⟨x1, hx1⟩
  repeat' apply And.intro
  all_goals scalar_tac

theorem Tt_dfront_both_gt (a b : Slice (Usize × I64)) (sign : I128)
    (hsg : sign.val = 1 ∨ sign.val = -1)
    (i j : Usize) (hia : i.val < a.val.length) (hjb : j.val < b.val.length)
    (u : Usize) (e : I64) (v : Usize) (f : I64) (hx : a.val[i.val] = (u, e))
    (hy : b.val[j.val] = (v, f)) (huv : v.val < u.val) :
    Tt_dfront a b sign i j ⦃ r => r.1 = v ∧ r.2.1 = i ∧ r.2.2.1.val = j.val + 1 ∧
      r.2.2.2.val = sign.val * f.val ⦄ := by
  have hla := Slice.len_val a
  have hlb := Slice.len_val b
  have h1 : ¬ j ≥ b.len := by scalar_tac
  have h2 : i < a.len := by scalar_tac
  have h3 : ¬ i ≥ a.len := by scalar_tac
  have h4 : j < b.len := by scalar_tac
  have eA : a.index_usize i = ok (u, e) := by rw [Tt_idx a i hia, hx]
  have eB : b.index_usize j = ok (v, f) := by rw [Tt_idx b j hjb, hy]
  have hle : ¬ u.val ≤ v.val := by omega
  have hnle : v.val ≤ u.val := huv.le
  unfold Tt_dfront
  simp [h1, h2, h3, h4, eA, eB, hle, hnle]
  clear hle hnle
  step as ⟨c, hc⟩
  have hcv := Tt_cast_i128 _ c hc
  have hmb := Tt_mul_bounds sign c _ hsg hcv
  step as ⟨x, hx2⟩
  step as ⟨x2, hx3⟩
  step as ⟨x1, hx1⟩
  repeat' apply And.intro
  all_goals scalar_tac

theorem Tt_dfront_both_eq (a b : Slice (Usize × I64)) (sign : I128)
    (hsg : sign.val = 1 ∨ sign.val = -1)
    (i j : Usize) (hia : i.val < a.val.length) (hjb : j.val < b.val.length)
    (u : Usize) (e : I64) (v : Usize) (f : I64) (hx : a.val[i.val] = (u, e))
    (hy : b.val[j.val] = (v, f)) (huv : u.val = v.val) :
    Tt_dfront a b sign i j ⦃ r => r.1 = u ∧ r.2.1.val = i.val + 1 ∧ r.2.2.1.val = j.val + 1 ∧
      r.2.2.2.val = e.val + sign.val * f.val ⦄ := by
  have hla := Slice.len_val a
  have hlb := Slice.len_val b
  have h1 : ¬ j ≥ b.len := by scalar_tac
  have h2 : i < a.len := by scalar_tac
  have h3 : ¬ i ≥ a.len := by scalar_tac
  have h4 : j < b.len := by scalar_tac
  have eA : a.index_usize i = ok (u, e) := by rw [Tt_idx a i hia, hx]
  have eB : b.index_usize j = ok (v, f) := by rw [Tt_idx b j hjb, hy]
  have hle : u.val ≤ v.val := huv.le
  have hnle : v.val ≤ u.val := huv.ge
  unfold Tt_dfront
  simp [h1, h2, h3, h4, eA, eB, hle, hnle]
  clear hle hnle
  step as ⟨c, hc⟩
  have hcv := Tt_cast_i128 _ c hc
  have hmb := Tt_mul_bounds sign c _ hsg hcv
  step as ⟨x, hx2⟩
  step as ⟨x1, hx1⟩
  step as ⟨c', hc'⟩
  have hcv' := Tt_cast_i128 _ c' hc'
  have hmb' := Tt_mul_bounds sign c' _ hsg hcv'
  step as ⟨x', hx2'⟩
  step as ⟨x'', hx3'⟩
  step as ⟨x1', hx1'⟩
  repeat' apply And.intro
  all_goals scalar_tac

theorem Tt_dfront_onlyA (a b : Slice (Usize × I64)) (sign : I128) (i j : Usize)
    (hia : i.val < a.val.length) (hjb : b.val.length ≤ j.val)
    (u : Usize) (e : I64) (hx : a.val[i.val] = (u, e)) :
    Tt_dfront a b sign i j ⦃ r => r.1 = u ∧ r.2.1.val = i.val + 1 ∧ r.2.2.1 = j ∧
      r.2.2.2.val = e.val ⦄ := by
  have hla := Slice.len_val a
  have hlb := Slice.len_val b
  have h1 : j ≥ b.len := by scalar_tac
  have h2 : i < a.len := by scalar_tac
  have h3 : ¬ i ≥ a.len := by scalar_tac
  have h4 : ¬ j < b.len := by scalar_tac
  have eA : a.index_usize i = ok (u, e) := by rw [Tt_idx a i hia, hx]
  unfold Tt_dfront
  simp [h1, h3, h4, eA]
  step as ⟨c, hc⟩
  have hcv := Tt_cast_i128 _ c hc
  step as ⟨x, hx2⟩
  step as ⟨x1, hx1⟩
  repeat' apply And.intro
  all_goals scalar_tac

theorem Tt_dfront_onlyB (a b : Slice (Usize × I64)) (sign : I128)
    (hsg : sign.val = 1 ∨ sign.val = -1) (i j : Usize)
    (hia : a.val.length ≤ i.val) (hjb : j.val < b.val.length)
    (v : Usize) (f : I64) (hy : b.val[j.val] = (v, f)) :
    Tt_dfront a b sign i j ⦃ r => r.1 = v ∧ r.2.1 = i ∧ r.2.2.1.val = j.val + 1 ∧
      r.2.2.2.val = sign.val * f.val ⦄ := by
  have hla := Slice.len_val a
  have hlb := Slice.len_val b
  have h1 : ¬ j ≥ b.len := by scalar_tac
  have h2 : ¬ i < a.len := by scalar_tac
  have h3 : i ≥ a.len := by scalar_tac
  have h4 : j < b.len := by scalar_tac
  have eB : b.index_usize j = ok (v, f) := by rw [Tt_idx b j hjb, hy]
  unfold Tt_dfront
  simp [h1, h2, h3, eB]
  step as ⟨c, hc⟩
  have hcv := Tt_cast_i128 _ c hc
  have hmb := Tt_mul_bounds sign c _ hsg hcv
  step as ⟨x, hx2⟩
  step as ⟨x2, hx3⟩
  step as ⟨x1, hx1⟩
  repeat' apply And.intro
  all_goals scalar_tac

end Lemma.Link
