module
public import Proofs.Plan.TypingFormsKit

/-! `comb` is the least head: the leaves and the forms without a body (1). -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir
open Classical

variable {P : Program} {Γ : Scope}

theorem formOk_boolean (b : Bool) (kids : List Ty) : FormOk P Γ (.boolean b) kids := by
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · simp only [Hd] at h; subst h; simp [comb]
  · simp only [comb, Option.some.injEq] at h; subst h; rfl

theorem formOk_number (q : ℚ) (kids : List Ty) : FormOk P Γ (.number q) kids := by
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨h1, rfl⟩ := h; simp [comb, h1]
  · simp only [comb] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨by assumption, rfl⟩
    · simp at h

theorem formOk_text (s : List Nat) (kids : List Ty) : FormOk P Γ (.text s) kids := by
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨h1, h2, rfl⟩ := h; simp only [comb]; rw [ite_of ⟨h1, h2⟩]
  · simp only [comb] at h; split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h; exact ⟨hc.1, hc.2, rfl⟩
    · simp at h

theorem formOk_name (l : Nat) (kids : List Ty) : FormOk P Γ (.name l) kids := by
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨h1, h2⟩ := h; simp [comb, h1, h2]
  · simp only [comb] at h
    split at h
    · rename_i T hT
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact ⟨hT, by assumption⟩
      · simp at h
    · simp at h

theorem formOk_binder (k : Nat) (kids : List Ty) : FormOk P Γ (.binder k) kids := by
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · simp [comb, h]
  · simpa [comb] using h

theorem formOk_self (kids : List Ty) : FormOk P Γ .self kids := by
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨h1, rfl⟩ := h; simp [comb, h1]
  · simp only [comb] at h; split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨by assumption, rfl⟩
    · simp at h

theorem formOk_sizeOf (m u : Nat) (kids : List Ty) : FormOk P Γ (.sizeOf m u) kids := by
  refine ⟨fun T0 h => h.elim, fun L h => ?_⟩
  simp [comb] at h


theorem formOk_given (hΓ : Scope.WF P Γ) (l : Nat) (fb : Option Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) fb.toList kids) :
    FormOk P Γ (.given l fb) kids := by
  cases fb with
  | none =>
    have hn : kids = [] := List.forall₂_nil_left_iff.mp hk
    subst hn
    refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := h; simp [comb, h1, h2]
    · simp only [comb] at h
      split at h
      · rename_i T hT
        split at h
        · rename_i hw
          simp only [Option.some.injEq] at h; subst h
          exact ⟨hT, hw, fun f hf => by simp at hf⟩
        · simp at h
      · simp at h
  | some f =>
    obtain ⟨k, rfl⟩ : ∃ k, kids = [k] := by
      cases kids with
      | nil => simp at hk
      | cons k ks =>
        cases ks with
        | nil => exact ⟨k, rfl⟩
        | cons _ _ => simp at hk
    have hf : Typed.Least P Γ f k := by simpa using hk
    refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := h
      have := (typed_iff_check hΓ hf).mp (h3 f rfl)
      simp [comb, h1, h2, this]
    · simp only [comb] at h
      split at h
      · rename_i T hT
        split at h
        · rename_i hw
          split at h
          · rename_i hc
            simp only [Option.some.injEq] at h; subst h
            refine ⟨hT, hw, fun f' hf' => ?_⟩
            cases hf'
            exact (typed_iff_check hΓ hf).mpr hc
          · simp at h
        · simp at h
      · simp at h

theorem formOk_project (hΓ : Scope.WF P Γ) (e : Expr) (l : Nat) (s : Finset Nat) (T : Ty)
    (kids : List Ty) (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) [e] kids) :
    FormOk P Γ (.project e l s T) kids := by
  obtain ⟨k, rfl⟩ : ∃ k, kids = [k] := by
    cases kids with
    | nil => simp at hk
    | cons k ks =>
      cases ks with
      | nil => exact ⟨k, rfl⟩
      | cons _ _ => simp at hk
  have hf : Typed.Least P Γ e k := by simpa using hk
  refine ⟨fun T0 h => ⟨T0, ?_, Ty.Sub.refl _⟩, fun L h => ?_⟩
  · obtain ⟨h1, h2, h3, rfl⟩ := h
    have := (typed_iff_check hΓ hf).mp h1
    simp only [comb]; rw [ite_of ⟨this, h2, h3⟩]
  · simp only [comb] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨(typed_iff_check hΓ hf).mpr hc.1, hc.2.1, hc.2.2, rfl⟩
    · simp at h

end Lemma.Ir.Typing
