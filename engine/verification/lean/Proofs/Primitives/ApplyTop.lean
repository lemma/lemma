module
public import Proofs.Primitives.ApplyUnary
public import Proofs.Primitives.RadicalRound

/-! `primitives::unary`, `binary` and `apply`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-- The length of a text as a number. -/
theorem text_length_spec (s : alloc.vec.Vec U32) :
    (do
      let i1 ← lift (UScalar.cast .U64 (alloc.vec.Vec.len s))
      let n ← math.naturals.from_u64 i1
      let r ← math.rationals.whole false n
      primitives.plain r) ⦃ r => r.Rep (some (.ok (.num (s.val.length : ℚ)))) ⦄ := by
  simp only [lift, bind_ok]
  have hb : s.val.length < 2 ^ 64 := by
    have h2 : s.val.length ≤ Usize.max := s.property
    rcases Usize.bounds_eq with h | h <;> rw [h] at h2 <;> simp [U32.max_eq, U64.max_eq] at h2 <;>
      omega
  have hc : (UScalar.cast .U64 (alloc.vec.Vec.len s)).val = s.val.length := by
    have : (alloc.vec.Vec.len s).val = s.val.length := rfl
    rw [UScalar.cast_val_eq, this]
    exact Nat.mod_eq_of_lt (by simpa using hb)
  step as ⟨n, hnw, hnv⟩
  have hlt : Natural.value n < limit := by
    rw [hnv, hc]
    exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 64 ≤ limitBits by unfold limitBits; norm_num))
  step with whole_operand false hnw hlt as ⟨r, hr, hrv⟩
  have hq : Rational.toQ r = (s.val.length : ℚ) := by
    show Rational.value r = _
    rw [hrv, hnv, hc]
    simp [signed]
  have := plain_spec hr
  rwa [hq] at this

theorem unary_prim_spec (op : ir.syntax.Op) (x : primitives.Operand) (hx : x.Valid) :
    primitives.unary op x ⦃ r => r.Rep (Ir.Op.apply δRust op.toIr [x.toValue]) ⦄ := by
  obtain ⟨⟨hsc, hsh, hne⟩, hbd⟩ := hx
  obtain ⟨sc, dim⟩ := x
  simp only at hsc hsh hne hbd
  unfold primitives.unary
  cases sc with
  | Bool a =>
    have h0 := hne (by simp [primitives.Sc.IsNum])
    by_cases hop : op = .Not
    · subst hop
      have hL : Ir.Op.apply δRust (ir.syntax.Op.Not).toIr
          [(⟨.Bool a, dim⟩ : primitives.Operand).toValue] = some (.ok (.bool (!a))) := by
        simp [ir.syntax.Op.toIr, Ir.Op.apply, primitives.Operand.toValue, primitives.Sc.toIr,
          Ir.make, Ir.view, h0, dimOf]
      rw [hL]
      simpa using holds_spec (!a)
    · cases op <;> first
        | exact absurd rfl hop
        | simp [ir.syntax.Op.toIr, Ir.Op.apply, primitives.Operand.toValue, primitives.Sc.toIr,
            Ir.make, Ir.view, h0, dimOf, primitives.Applied.Rep]
  | Num a =>
    simp only
    have := number_prim_spec op (a := a) (alloc.vec.Vec.deref dim) hsc (by simpa using hsh)
      (by simpa using hbd)
    simpa [primitives.Operand.toValue, primitives.Sc.toIr] using this
  | Radical x =>
    have h := Link.Quadratic.unary_radical op (x := x) (dim := dim) hsc hsh hbd
    have eq : Ir.Op.apply δRust op.toIr [(⟨.Radical x, dim⟩ : primitives.Operand).toValue] =
        some (Ir.radicalStep op.toIr (.single (Rational.toQ x.radicand) (x.decode _))
          (dimOf dim.val) 1) := by
      cases op <;> simp [Ir.Op.apply, ir.syntax.Op.toIr, primitives.Operand.toValue,
        primitives.Sc.toIr, Ir.make, Ir.view]
    rw [eq]
    exact h
  | Pair x =>
    cases op <;> simp [Ir.Op.apply, ir.syntax.Op.toIr, primitives.Operand.toValue,
      primitives.Sc.toIr, Ir.make, Ir.view, Ir.radicalStep, primitives.Applied.Rep,
      primitives.Cause.Rep]
  | Ratio a =>
    simp only
    have := ratio_prim_spec op hsc
    have h0 := hne (by simp [primitives.Sc.IsNum])
    simpa [primitives.Operand.toValue, primitives.Sc.toIr, Ir.make, h0, dimOf] using this
  | Text s =>
    have h0 := hne (by simp [primitives.Sc.IsNum])
    by_cases hop : op = .TextLength
    · subst hop
      have hL : Ir.Op.apply δRust (ir.syntax.Op.TextLength).toIr
          [(⟨.Text s, dim⟩ : primitives.Operand).toValue] =
          some (.ok (.num (s.val.length : ℚ))) := by
        simp [ir.syntax.Op.toIr, Ir.Op.apply, primitives.Operand.toValue, primitives.Sc.toIr,
          Ir.make, Ir.view, h0, dimOf]
      rw [hL]
      exact text_length_spec s
    · cases op <;> first
        | exact absurd rfl hop
        | simp [ir.syntax.Op.toIr, Ir.Op.apply, primitives.Operand.toValue, primitives.Sc.toIr,
            Ir.make, Ir.view, h0, dimOf, primitives.Applied.Rep]

end Lemma.Proofs
