module
public import Proofs.Primitives.ApplyUnary

/-! `primitives::unary`, `binary` and `apply`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

/-- Text length fits a compact rational even on a 64-bit machine. -/
theorem text_length_spec (s : alloc.vec.Vec U32) :
    ∃ r : math.rationals.Rational,
      math.rationals.small_of false (UScalar.cast .U128 (alloc.vec.Vec.len s)) 1#u128 = ok r ∧
      Rational.Valid r ∧ Rational.toQ r = s.val.length := by
  let n := UScalar.cast .U128 s.len
  have hb : s.val.length < 2 ^ 64 := by
    have h2 : s.val.length ≤ Usize.max := s.property
    rcases Usize.bounds_eq with h | h <;> rw [h] at h2 <;> simp [U32.max_eq, U64.max_eq] at h2 <;>
      omega
  have hc : n.val = s.val.length := by
    unfold n
    rw [UScalar.cast_val_eq]
    change s.val.length % 2 ^ 128 = _
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨r,call,valid,number⟩ := spec_imp_exists (small_of_operand false n 1#u128
    (by rw [hc,smallBound_eq]; omega) (by rw [smallBound_eq]; decide) (by decide)
    (by change Nat.Coprime _ 1; simp))
  refine ⟨r,call,valid,?_⟩
  show Rational.value r = _
  rw [number,hc,signed_false]
  simp

theorem unary_checked (op : ir.syntax.Op) (x : primitives.Operand) (hx : x.Valid) :
    PrimitiveSpec (exactUnary op) x.dimension.val.length
      (fun limbs dims state => primitives.try_unary limbs dims state op x)
      (Ir.Op.apply δRust op.toIr [x.toValue]) := by
  obtain ⟨⟨hsc, hsh, hne⟩, hbd⟩ := hx
  obtain ⟨sc, dim⟩ := x
  simp only at hsc hsh hne hbd
  unfold primitives.try_unary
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
      obtain ⟨out,finish,rep⟩ := spec_imp_exists (holds_spec (!a))
      exact PrimitiveSpec.immediate rep fun _ _ _ => by simp [finish]
    · cases op <;> first
        | exact absurd rfl hop
        | simp [ir.syntax.Op.toIr, Ir.Op.apply, primitives.Operand.toValue, primitives.Sc.toIr,
            Ir.make, Ir.view, h0, dimOf]
          exact PrimitiveSpec.undefined
  | Num a =>
    simp only
    have := number_prim_spec op (a := a) (alloc.vec.Vec.deref dim) hsc (by simpa using hsh)
      (by simpa using hbd)
    simpa [primitives.Operand.toValue, primitives.Sc.toIr] using this
  | Ratio a =>
    simp only
    have := ratio_prim_spec op (width := dim.val.length) hsc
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
      obtain ⟨r,call,valid,number⟩ := text_length_spec s
      obtain ⟨out,finish,rep⟩ := spec_imp_exists (plain_spec valid)
      rw [number] at rep
      have len : s.deref.len = s.len := by apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.deref]
      exact PrimitiveSpec.immediate rep fun _ _ _ => by simp [len,primitives.text,lift,call,finish]
    · cases op <;> first
        | exact absurd rfl hop
        | simp [ir.syntax.Op.toIr, Ir.Op.apply, primitives.Operand.toValue, primitives.Sc.toIr,
            Ir.make, Ir.view, h0, dimOf, primitives.text]
          exact PrimitiveSpec.undefined

theorem unary_prim_spec (op : ir.syntax.Op) (x : primitives.Operand) (hx : x.Valid) :
    primitives.unary op x ⦃ r => r.Rep (Ir.Op.apply δRust op.toIr [x.toValue]) ⦄ := by
  obtain ⟨out,rep,call,_⟩ := unary_checked op x hx
  unfold directPrimitive at call
  simp only [primitives.unary,call,bind_ok,uncurry,plan.types.copied,spec_ok]
  exact rep

end Lemma.Proofs
