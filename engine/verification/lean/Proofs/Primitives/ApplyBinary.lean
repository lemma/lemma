module
public import Proofs.Primitives.ApplyTop
public import Proofs.Primitives.ApplyRatios
public import Proofs.Primitives.ApplyNumbers

/-! `primitives::binary` and `primitives::apply`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs


/-- The kinds of scalar that some primitive reads together. -/
def Ir.Sc.Pair : Ir.Sc → Ir.Sc → Bool
  | .num _, .num _ => true
  | .num _, .ratio _ => true
  | .ratio _, .num _ => true
  | .ratio _, .ratio _ => true
  | .bool _, .bool _ => true
  | .text _, .text _ => true
  | _, _ => false

/-- Operands of kinds that no primitive reads together have no result. -/
theorem apply_mismatch (op : Ir.Op) {v w : Ir.Value} {s t : Ir.Sc} {d e : Ir.Dimension}
    (h1 : Ir.view v = some (s, d)) (h2 : Ir.view w = some (t, e)) (hm : Ir.Sc.Pair s t = false) :
    Ir.Op.apply δRust op [v, w] = none := by
  cases s <;> cases t <;> simp [Ir.Sc.Pair] at hm <;> cases op <;> simp [Ir.Op.apply, h1, h2]

theorem binary_checked (op : ir.syntax.Op) (x y : primitives.Operand) (hx : x.Valid)
    (hy : y.Valid)
    (hlen : x.dimension.val.length + y.dimension.val.length < Usize.max)
    (hv : ∀ v, Ir.Op.apply δRust op.toIr [x.toValue, y.toValue] = some (.ok v) →
      ValueBounded v) :
    PrimitiveSpec (op ≠ .Pow) (x.dimension.val.length + y.dimension.val.length)
      (fun limbs dims state => primitives.try_binary limbs dims state op x y)
      (Ir.Op.apply δRust op.toIr [x.toValue, y.toValue]) := by
  have hvx := primitives.Operand.view_toValue hx.1
  have hvy := primitives.Operand.view_toValue hy.1
  obtain ⟨⟨hsc, hsh, hne⟩, hbd⟩ := hx
  obtain ⟨⟨hsc', hsh', hne'⟩, hbd'⟩ := hy
  obtain ⟨sc, dim⟩ := x
  obtain ⟨sc', dim'⟩ := y
  simp only at hsc hsh hne hbd hsc' hsh' hne' hbd' hlen hv hvx hvy
  have hder : ∀ v : alloc.vec.Vec (Usize × I64), dimOf (alloc.vec.Vec.deref v).val = dimOf v.val :=
    fun v => by rw [deref_val]
  unfold primitives.try_binary
  cases sc with
  | Bool a => cases sc' with
    | Bool b =>
      have h0 := hne (by simp [primitives.Sc.IsNum])
      have h0' := hne' (by simp [primitives.Sc.IsNum])
      by_cases hop : op = .Is
      · subst hop
        have hL : Ir.Op.apply δRust (ir.syntax.Op.Is).toIr [(⟨.Bool a, dim⟩ : primitives.Operand).toValue,
            (⟨.Bool b, dim'⟩ : primitives.Operand).toValue] = some (Ir.holds (a = b)) := by
          simp [ir.syntax.Op.toIr, Ir.Op.apply, hvx, hvy, primitives.Operand.view,
            primitives.Sc.toIr]
        rw [hL]
        obtain ⟨out,finish,rep⟩ := spec_imp_exists (holds_spec (decide (a = b)))
        exact PrimitiveSpec.immediate rep fun _ _ _ => by simp [finish]
      · cases op <;> first
          | exact absurd rfl hop
          | simp [ir.syntax.Op.toIr, Ir.Op.apply, hvx, hvy, primitives.Operand.view, primitives.Sc.toIr]
            exact PrimitiveSpec.undefined
    | Num b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      exact PrimitiveSpec.undefined
    | Ratio b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      exact PrimitiveSpec.undefined
    | Text b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      exact PrimitiveSpec.undefined
  | Num a => cases sc' with
    | Bool b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      exact PrimitiveSpec.undefined
    | Num b =>
      simp only
      have := numbers_spec op (a := a) (b := b) (alloc.vec.Vec.deref dim)
        (alloc.vec.Vec.deref dim') hsc hsc' (by simpa using hsh) (by simpa using hsh')
        (by simpa using hbd) (by simpa using hbd') (by simpa using hlen)
        (fun v h => hv v (by rw [hder, hder] at h; exact h))
      rw [hder,hder,deref_val,deref_val] at this
      exact this
    | Ratio b =>
      simp only
      have := number_and_ratio_spec op (alloc.vec.Vec.deref dim) hsc hsc' (by simpa using hsh)
        (width := dim.val.length + dim'.val.length) (by rw [deref_val]; omega)
      rw [hder] at this
      exact this
    | Text b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      exact PrimitiveSpec.undefined
  | Ratio a => cases sc' with
    | Bool b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      exact PrimitiveSpec.undefined
    | Num b =>
      simp only
      have := ratio_and_number_spec op (alloc.vec.Vec.deref dim') hsc hsc' (by simpa using hsh')
        (width := dim.val.length + dim'.val.length) (by rw [deref_val]; omega)
      rw [hder] at this
      exact this
    | Ratio b =>
      simp only
      exact ratios_spec op hsc hsc'
    | Text b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      exact PrimitiveSpec.undefined
  | Text a => cases sc' with
    | Bool b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      exact PrimitiveSpec.undefined
    | Num b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      exact PrimitiveSpec.undefined
    | Ratio b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      exact PrimitiveSpec.undefined
    | Text b =>
      by_cases hop : op = .Is
      · subst hop
        have hL : Ir.Op.apply δRust (ir.syntax.Op.Is).toIr [(⟨.Text a, dim⟩ : primitives.Operand).toValue,
            (⟨.Text b, dim'⟩ : primitives.Operand).toValue] = some (Ir.holds
              (a.val.map (fun x => x.val) = b.val.map (fun x => x.val))) := by
          simp [ir.syntax.Op.toIr, Ir.Op.apply, hvx, hvy, primitives.Operand.view,
            primitives.Sc.toIr]
        rw [hL]
        unfold primitives.texts
        obtain ⟨b1,same,hb1⟩ := spec_imp_exists (same_text_spec a.deref b.deref)
        have hd : decide (a.val.map (fun x => x.val) = b.val.map (fun x => x.val)) = b1 := by
          rw [Bool.eq_iff_iff]
          simpa using hb1.symm
        simp only [Ir.holds, hd]
        obtain ⟨out,finish,rep⟩ := spec_imp_exists (holds_spec b1)
        exact PrimitiveSpec.immediate rep fun _ _ _ => by simp [same,finish]
      · cases op <;> first
          | exact absurd rfl hop
          | simp [primitives.texts, ir.syntax.Op.toIr, Ir.Op.apply, hvx, hvy, primitives.Operand.view, primitives.Sc.toIr]
            exact PrimitiveSpec.undefined

theorem binary_spec (op : ir.syntax.Op) (x y : primitives.Operand) (hx : x.Valid)
    (hy : y.Valid)
    (hlen : x.dimension.val.length + y.dimension.val.length < Usize.max)
    (hv : ∀ v, Ir.Op.apply δRust op.toIr [x.toValue, y.toValue] = some (.ok v) →
      ValueBounded v) :
    primitives.binary op x y ⦃ r => r.Rep (Ir.Op.apply δRust op.toIr [x.toValue, y.toValue]) ⦄ := by
  obtain ⟨out,rep,call,_⟩ := binary_checked op x y hx hy hlen hv
  unfold directPrimitive at call
  simp only [primitives.binary,call,bind_ok,uncurry,plan.types.copied,spec_ok]
  exact rep

end Lemma.Proofs
