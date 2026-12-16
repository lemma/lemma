module
public import Proofs.Math.LinkExact
public import Specification.Link.Functions

/-! The numbers of the Rust data that stand for the numbers of the Lean data: every number that
fits has a valid representation, every `Vec` of a list that is short enough exists, and the
representations of a number that names something. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-! ## Natural numbers and rationals -/

theorem exists_limbs : ∀ n : ℕ, ∃ l : List U32, NoZero l ∧ nat l = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · exact ⟨[], fun h => absurd rfl h, by simp [nat, h0]⟩
    · have hb : 0 < base := by unfold base; norm_num
      have hlt : n / base < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by unfold base; norm_num)
      obtain ⟨l, hl, hn⟩ := ih (n / base) hlt
      have hmod : n % base < 2 ^ 32 := by
        have := Nat.mod_lt n hb
        simpa [base] using this
      refine ⟨(UScalar.ofNatCore (n % base) (by scalar_tac) : U32) :: l, ?_, ?_⟩
      · intro hne
        by_cases hl0 : l = []
        · subst hl0
          simp only [List.getLast_singleton, UScalar.ofNatCore_val_eq]
          have : n / base = 0 := by simpa [nat] using hn.symm
          have hn' : n % base = n := Nat.mod_eq_of_lt (Nat.div_eq_zero_iff.mp this |>.resolve_left
            (by unfold base; norm_num))
          intro hz
          apply h0
          rw [← hn']
          exact hz
        · rw [List.getLast_cons hl0]
          exact hl hl0
      · show (UScalar.ofNatCore (n % base) _ : U32).val + base * nat l = n
        rw [UScalar.ofNatCore_val_eq, hn]
        exact Nat.mod_add_div n base

/-- A well formed representation of a number is the only one. -/
theorem Rational.Wf.unique {a b : math.rationals.Rational} (ha : Rational.Wf a)
    (hb : Rational.Wf b) (h : Rational.toQ a = Rational.toQ b) : a = b :=
  (Rational.eq_iff ha hb).mpr h

/-- A `Vec` of a list that is short enough. -/
def mkVec {α : Type} (l : List α) (h : l.length ≤ Usize.max) : alloc.vec.Vec α :=
  alloc.vec.Vec.from l h

@[simp] theorem mkVec_val {α : Type} (l : List α) (h : l.length ≤ Usize.max) :
    (mkVec l h).val = l := alloc.vec.Vec.from_val l h

/-- A list of fewer than `2^32` items is the list of a `Vec`. -/
theorem length_le_max {α : Type} {l : List α} (h : l.length < nameLimit) : l.length ≤ Usize.max := by
  simp only [nameLimit] at h
  scalar_tac

theorem exists_vec {α : Type} (l : List α) (h : l.length < nameLimit) :
    ∃ v : alloc.vec.Vec α, v.val = l :=
  ⟨mkVec l (length_le_max h), mkVec_val _ _⟩

theorem lt_base_pow {n k : ℕ} (hn : Nat.size n ≤ 32 * k) : n < base ^ k := by
  have h1 : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have h2 : 2 ^ Nat.size n ≤ 2 ^ (32 * k) := Nat.pow_le_pow_right (by norm_num) hn
  have h3 : base ^ k = 2 ^ (32 * k) := by
    unfold base
    rw [show (4294967296 : ℕ) = 2 ^ 32 by norm_num, ← pow_mul]
  omega

/-- A natural number of at most `32 * k` bits, for a `k` below `nameLimit`, has limbs without a
zero at their end. -/
theorem exists_natural_limbs (n k : ℕ) (hk : k ≤ Usize.max) (hn : Nat.size n ≤ 32 * k) :
    ∃ a : math.naturals.Natural, Natural.Wf a ∧ Natural.value a = n := by
  obtain ⟨l, hl, hnl⟩ := exists_limbs n
  have hlt : n < base ^ k := lt_base_pow hn
  have hlen : l.length ≤ Usize.max := by
    have := hl.length_le (k := k) (hnl ▸ hlt)
    omega
  exact ⟨⟨mkVec l hlen⟩, by simpa [Natural.Wf] using hl, by simpa [Natural.value] using hnl⟩

/-- A natural number of at most 32768 bits has limbs without a zero at their end. -/
theorem exists_natural (n : ℕ) (hn : Nat.size n ≤ 32768) :
    ∃ a : math.naturals.Natural, Natural.Wf a ∧ Natural.value a = n :=
  exists_natural_limbs n 1024 (by scalar_tac) hn

/-- A number whose numerator and denominator have at most `32 * k` bits, for a `k` below
`nameLimit`, has a well formed representation. -/
theorem exists_rational_wf {q : ℚ} {k : ℕ} (hk : k ≤ Usize.max) (hn : Nat.size q.num.natAbs ≤ 32 * k)
    (hd : Nat.size q.den ≤ 32 * k) :
    ∃ r : math.rationals.Rational, Rational.Wf r ∧ Rational.toQ r = q := by
  by_cases hs : q.num.natAbs < smallBound ∧ q.den < smallBound
  · obtain ⟨hsn, hsd⟩ := hs
    rw [smallBound_eq] at hsn hsd
    have hbn : -2 ^ (IScalarTy.I128.numBits - 1) ≤ q.num ∧
        q.num < 2 ^ (IScalarTy.I128.numBits - 1) := by
      simp only [IScalarTy.numBits]
      omega
    have hbd : -2 ^ (IScalarTy.I128.numBits - 1) ≤ (q.den : ℤ) ∧
        (q.den : ℤ) < 2 ^ (IScalarTy.I128.numBits - 1) := by
      simp only [IScalarTy.numBits]
      omega
    refine ⟨.Small (math.rationals.Small.mk (IScalar.ofIntCore q.num hbn)
      (IScalar.ofIntCore (q.den : ℤ) hbd)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [IScalar.ofInt_val_eq]
      exact_mod_cast q.den_pos
    · simp only [IScalar.ofInt_val_eq, smallBound_eq]
      exact hsn
    · simp only [IScalar.ofInt_val_eq, smallBound_eq, Int.natAbs_natCast]
      exact hsd
    · simp only [IScalar.ofInt_val_eq, Int.natAbs_natCast]
      exact q.reduced
    · unfold Rational.toQ Rational.value Small.value
      simp only [IScalar.ofInt_val_eq, Int.cast_natCast]
      exact Rat.num_div_den q
  obtain ⟨a, haw, hav⟩ := exists_natural_limbs q.num.natAbs k hk hn
  obtain ⟨b, hbw, hbv⟩ := exists_natural_limbs q.den k hk hd
  have hval : Rational.toQ (.Large ⟨decide (q < 0), a, b⟩) = q := by
    unfold Rational.toQ Rational.value Parts.value
    simp only [hav, hbv]
    by_cases h : q < 0
    · simp only [h, decide_true, signed_true]
      have : (q.num.natAbs : ℚ) = -(q.num : ℚ) := by
        have hn : q.num < 0 := Rat.num_neg.mpr h
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hn)]
      rw [this]
      have : (q.num : ℚ) / q.den = q := Rat.num_div_den q
      linarith [this, show -(-(q.num : ℚ) / q.den) = (q.num : ℚ) / q.den by ring]
    · simp only [h, decide_false, signed_false]
      have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (not_lt.mp h)
      have : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hn)]
      rw [this]
      exact Rat.num_div_den q
  refine ⟨.Large ⟨decide (q < 0), a, b⟩, ⟨⟨haw, hbw, ?_, ?_, ?_⟩, ?_⟩, hval⟩
  · simp only [hbv]; exact q.den_pos
  · simp only [hav, hbv]; exact q.reduced
  · intro hneg
    simp only [hav]
    have : q < 0 := by simpa using hneg
    exact Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr this.ne)
  · simp only [hav, hbv]
    exact hs

theorem usize_max_of_platform (h : Platform64) : 2 ^ 33 ≤ Usize.max := by
  have : System.Platform.numBits = 64 := h
  rw [Usize.max_def]
  have hn : Usize.numBits = 64 := by simp [Usize.numBits, UScalarTy.numBits, this]
  rw [hn]
  norm_num

theorem usize_max_word : Usize.max = wordLimit - 1 := by
  rw [Usize.max_def]
  simp [Usize.numBits, UScalarTy.numBits, wordLimit]

theorem usize_max_64 (hp : Platform64) : Usize.max = 2 ^ 64 - 1 := by
  rw [usize_max_word, wordLimit, (hp : System.Platform.numBits = 64)]

theorem numBitLimit_native (hp : Platform64) : numBitLimit = 32 * nameLimit := by
  rw [numBitLimit, wordLimit, (hp : System.Platform.numBits = 64)]
  norm_num [nameLimit]

/-- The largest possible numerator and denominator each fit their target vector. -/
theorem exists_rational_sized {q : ℚ} (h : NumSized q) :
    ∃ r : math.rationals.Rational, Rational.Wf r ∧ Rational.toQ r = q := by
  obtain ⟨hn, hd⟩ := h
  have bound : numBitLimit ≤ 32 * Usize.max + 1 := by
    rw [usize_max_word]
    exact min_le_right _ _
  exact exists_rational_wf (k := Usize.max) le_rfl (by omega) (by omega)

open Classical in
/-- A number of the program or of a request, as a number of the Rust: well formed, when it is data. -/
noncomputable def ratOf (q : ℚ) : math.rationals.Rational :=
  if h : ∃ r : math.rationals.Rational, Rational.Wf r ∧ Rational.toQ r = q then h.choose
  else .Large ⟨false, ⟨alloc.vec.Vec.from [] (by simp)⟩, ⟨alloc.vec.Vec.from [] (by simp)⟩⟩

theorem ratOf_spec {q : ℚ} (h : NumSized q) :
    Rational.Wf (ratOf q) ∧ Rational.toQ (ratOf q) = q := by
  unfold ratOf
  simp only [exists_rational_sized h, _root_.dite_true]
  exact (exists_rational_sized h).choose_spec

/-- Every number that fits has a valid representation. -/
theorem exists_rational {q : ℚ} (hq : Fits q) :
    ∃ r : math.rationals.Rational, Rational.Valid r ∧ Rational.toQ r = q := by
  obtain ⟨hn, hd⟩ := (inLimit_iff_fits q).mpr hq
  obtain ⟨r, hr, hv⟩ := exists_rational_wf (q := q) (k := 1024) (by scalar_tac) hn hd
  exact ⟨r, Rational.valid_iff.mpr ⟨hr, by rw [hv]; exact hq⟩, hv⟩

theorem exists_natRep {n : ℕ} (h : n < nameLimit) : ∃ u : Usize, NatRep u n :=
  ⟨UScalar.ofNatCore n (by simp only [nameLimit] at h; scalar_tac), by simp [NatRep]; exact h⟩

theorem exists_intRep {z : ℤ} (h : Exponent z) : ∃ i : I64, IntRep i z := by
  have h1 : -2147483648 < z := by simpa [Exponent, exponentLimit] using h.1
  have h2 : z < 2147483648 := by simpa [Exponent, exponentLimit] using h.2
  exact ⟨IScalar.ofInt z (by scalar_tac), by simp [IntRep]; exact h⟩

end Lemma.Link.Encode
