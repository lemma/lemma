module
public import Proofs.Primitives.ApplyTop
public import Proofs.Primitives.SymbolicDispatch

/-! `primitives::binary` and `primitives::apply`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs


/-- The kinds of scalar that some primitive reads together. -/
def Ir.Sc.Pair : Ir.Sc → Ir.Sc → Bool
  | .num _, .num _ => true
  | .radical _, .num _ | .num _, .radical _ | .radical _, .radical _ => true
  | .radical _, .ratio _ | .ratio _, .radical _ => true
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

theorem binary_spec (op : ir.syntax.Op) (x y : primitives.Operand) (hx : x.Valid)
    (hy : y.Valid)
    (hlen : x.dimension.val.length + y.dimension.val.length < Usize.max)
    (hv : ∀ v, Ir.Op.apply δRust op.toIr [x.toValue, y.toValue] = some (.ok v) →
      ValueBounded v) :
    primitives.binary op x y ⦃ r => r.Rep (Ir.Op.apply δRust op.toIr [x.toValue, y.toValue]) ⦄ := by
  by_cases mixed : Link.Quadratic.Mixed x.sc y.sc
  · exact Link.Quadratic.mixed_binary δRust op hx hy mixed hlen
  have hvx := primitives.Operand.view_toValue hx.1
  have hvy := primitives.Operand.view_toValue hy.1
  obtain ⟨⟨hsc, hsh, hne⟩, hbd⟩ := hx
  obtain ⟨⟨hsc', hsh', hne'⟩, hbd'⟩ := hy
  obtain ⟨sc, dim⟩ := x
  obtain ⟨sc', dim'⟩ := y
  simp only at hsc hsh hne hbd hsc' hsh' hne' hbd' hlen hv hvx hvy mixed
  have hder : ∀ v : alloc.vec.Vec (Usize × I64), dimOf (alloc.vec.Vec.deref v).val = dimOf v.val :=
    fun v => by rw [deref_val]
  unfold primitives.binary
  cases sc with
  | Radical _ | Pair _ =>
    cases sc' with
    | Num _ | Radical _ | Pair _ =>
      simp [Link.Quadratic.Mixed,primitives.Sc.IsNum] at mixed
    | Ratio _ =>
      simp [Ir.Op.apply,hvx,hvy,primitives.Operand.view,primitives.Sc.toIr,
        primitives.Applied.Rep,primitives.Cause.Rep]
    | Bool _ | Text _ =>
      rw [apply_mismatch _ hvx hvy rfl]
      simp [primitives.Applied.Rep]
  | Bool a => cases sc' with
    | Radical _ | Pair _ =>
      rw [apply_mismatch _ hvx hvy rfl]
      simp [primitives.Applied.Rep]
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
        simpa [Ir.holds] using holds_spec (decide (a = b))
      · cases op <;> first
          | exact absurd rfl hop
          | simp [ir.syntax.Op.toIr, Ir.Op.apply, hvx, hvy, primitives.Operand.view, primitives.Sc.toIr, primitives.Applied.Rep]
    | Num b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      simp [primitives.Applied.Rep]
    | Ratio b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      simp [primitives.Applied.Rep]
    | Text b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      simp [primitives.Applied.Rep]
  | Num a => cases sc' with
    | Radical _ | Pair _ =>
      simp [Link.Quadratic.Mixed,primitives.Sc.IsNum] at mixed
    | Bool b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      simp [primitives.Applied.Rep]
    | Num b =>
      simp only
      have := numbers_spec op (a := a) (b := b) (alloc.vec.Vec.deref dim)
        (alloc.vec.Vec.deref dim') hsc hsc' (by simpa using hsh) (by simpa using hsh')
        (by simpa using hbd) (by simpa using hbd') (by simpa using hlen)
        (fun v h => hv v (by rw [hder, hder] at h; exact h))
      rw [hder, hder] at this
      exact this
    | Ratio b =>
      simp only
      have := number_and_ratio_spec op (alloc.vec.Vec.deref dim) hsc hsc' (by simpa using hsh)
      rw [hder] at this
      exact this
    | Text b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      simp [primitives.Applied.Rep]
  | Ratio a => cases sc' with
    | Radical _ | Pair _ =>
      simp [Ir.Op.apply,hvx,hvy,primitives.Operand.view,primitives.Sc.toIr,
        primitives.Applied.Rep,primitives.Cause.Rep]
    | Bool b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      simp [primitives.Applied.Rep]
    | Num b =>
      simp only
      have := ratio_and_number_spec op (alloc.vec.Vec.deref dim') hsc hsc' (by simpa using hsh')
      rw [hder] at this
      exact this
    | Ratio b =>
      simp only
      exact ratios_spec op hsc hsc'
    | Text b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      simp [primitives.Applied.Rep]
  | Text a => cases sc' with
    | Radical _ | Pair _ =>
      rw [apply_mismatch _ hvx hvy rfl]
      simp [primitives.Applied.Rep]
    | Bool b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      simp [primitives.Applied.Rep]
    | Num b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      simp [primitives.Applied.Rep]
    | Ratio b =>
      simp only
      rw [apply_mismatch _ hvx hvy rfl]
      simp [primitives.Applied.Rep]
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
        step with same_text_spec (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b) as ⟨b1, hb1⟩
        have hd : decide (a.val.map (fun x => x.val) = b.val.map (fun x => x.val)) = b1 := by
          rw [Bool.eq_iff_iff]
          simpa using hb1.symm
        simp only [Ir.holds, hd]
        exact holds_spec b1
      · cases op <;> first
          | exact absurd rfl hop
          | simp [primitives.texts, ir.syntax.Op.toIr, Ir.Op.apply, hvx, hvy, primitives.Operand.view, primitives.Sc.toIr, primitives.Applied.Rep]

end Lemma.Proofs
