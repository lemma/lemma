module
public import Specification.Ir.Primitives

@[expose] public section

namespace Lemma.Ir.FUnit

theorem fits_one : Fits 1 := by
  have h : 1 < 2 ^ bits := Nat.one_lt_two_pow (by unfold bits; norm_num)
  exact ⟨by simpa using h, by simpa using h⟩

end Lemma.Ir.FUnit
