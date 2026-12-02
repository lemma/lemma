module
public import Proofs.Steps.GivenReadsSpecs
public import Proofs.Math.LinkExact

/-! Package F2-B: the loop that tests a text (`valid_text`), and the bound on the length of a text. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- A code point is a scalar value. -/
def ScalarOk (x : Nat) : Prop := x < 0xD800 ∨ (0xDFFF < x ∧ x < 0x110000)

theorem gs_valid_text_loop (s : Slice U32) (ok1 : Bool) (i : Usize) (hi : i.val ≤ s.val.length)
    (hok : ok1 = true ↔ ∀ j x, j < i.val → s.val[j]? = some x → ScalarOk x.val) :
    eval.given.valid_text_loop s ok1 i
      ⦃ b => b = true ↔ ∀ x ∈ s.val, ScalarOk x.val ⦄ := by
  unfold eval.given.valid_text_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => s.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.val.length ∧
      (q.1 = true ↔ ∀ j x, j < q.2.val → s.val[j]? = some x → ScalarOk x.val))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    simp only at hj ho ⊢
    unfold eval.given.valid_text_loop.body
    by_cases h1 : o = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : j.val < s.val.length
      · have h3 : j < Slice.len s := by simp [Slice.len]; scalar_tac
        simp only [h3, ↓reduceIte]
        step as ⟨x, hx⟩
        have hxj : s.val[j.val]? = some x := by simp [hx]
        obtain ⟨i3, hi3, hi3v⟩ : ∃ i3, j + 1#usize = ok i3 ∧ i3.val = j.val + 1 := by
          obtain ⟨i3, hi3, hv⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize)
            (by scalar_tac))
          exact ⟨i3, hi3, by simpa using hv⟩
        have hall := ho.mp h1
        have fin : ∀ ok2 : Bool, (ok2 = true ↔ ScalarOk x.val) →
            i3.val ≤ s.val.length ∧
              (ok2 = true ↔ ∀ (k : ℕ) (y : U32), k < i3.val → s.val[k]? = some y →
                ScalarOk y.val) ∧ s.val.length - i3.val < s.val.length - j.val := by
          intro ok2 hok2
          refine ⟨by omega, ?_, by omega⟩
          rw [hok2]
          constructor
          · intro h k y hk hky
            by_cases hkj : k = j.val
            · subst hkj
              rw [hxj] at hky
              cases hky
              exact h
            · exact hall k y (by omega) hky
          · intro h
            exact h j.val x (by omega) hxj
        by_cases a : x < 55296#u32
        · simp only [a, ↓reduceIte, bind_ok]
          rw [hi3]
          simp only [bind_ok, spec_ok]
          simpa using fin true (by simp [ScalarOk]; left; scalar_tac)
        · by_cases b : 57343#u32 < x
          · simp only [a, b, ↓reduceIte, bind_ok]
            rw [hi3]
            simp only [bind_ok, spec_ok]
            refine fin _ ?_
            simp only [decide_eq_true_eq, ScalarOk]
            constructor
            · intro h; right; exact ⟨by scalar_tac, by scalar_tac⟩
            · rintro (h | ⟨h1', h2'⟩)
              · exfalso; apply a; scalar_tac
              · scalar_tac
          · simp only [a, b, ↓reduceIte, bind_ok]
            rw [hi3]
            simp only [bind_ok, spec_ok]
            refine fin false ?_
            simp only [Bool.false_eq_true, false_iff, ScalarOk]
            rintro (h | ⟨h1', h2'⟩)
            · apply a; scalar_tac
            · apply b; scalar_tac
      · have hjl : j.val = s.val.length := by omega
        have hall := ho.mp h1
        have h3 : ¬ j < Slice.len s := by simp [Slice.len]; omega
        simp only [h3, ↓reduceIte]
        simp only [spec_ok, true_iff]
        intro x hx
        obtain ⟨k, hkx⟩ := List.mem_iff_getElem?.mp hx
        exact hall k x (by have := (List.getElem?_eq_some_iff.mp hkx).1; omega) hkx
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, spec_ok]
      rw [ho] at h1
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; exfalso; apply h1
        intro k x hk hkx
        exact h x (List.mem_iff_getElem?.mpr ⟨k, hkx⟩)
  · exact ⟨hi, hok⟩

theorem gs_valid_text (s : Slice U32) :
    eval.given.valid_text s ⦃ b => b = true ↔ ∀ x ∈ s.val, ScalarOk x.val ⦄ := by
  unfold eval.given.valid_text
  exact gs_valid_text_loop s true 0#usize (by simp) (by simp)

/-- The length of a `Vec` is below the bound of the length of a text. -/
theorem gs_vec_len_lt_bits {α : Type} (v : alloc.vec.Vec α) : v.val.length < 2 ^ bits := by
  have h := v.property
  have h2 : v.val.length ≤ Usize.max := h
  have h3 : v.val.length < 2 ^ 64 := by
    have hu : Usize.max < 2 ^ 64 := by
      rw [Usize.max]
      have : (0:Nat) < 2 ^ Usize.numBits := by positivity
      have : 2 ^ Usize.numBits ≤ 2 ^ 64 := by
        rw [Usize.numBits, UScalarTy.Usize_numBits_eq]
        rcases System.Platform.numBits_eq with h | h
        · rw [h]; norm_num
        · rw [h]
      omega
    omega
  calc v.val.length < 2 ^ 64 := h3
    _ ≤ 2 ^ bits := Nat.pow_le_pow_right (by norm_num) (by unfold bits; norm_num)

end Lemma.Link
