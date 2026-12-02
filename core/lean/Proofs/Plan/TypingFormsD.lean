module
public import Proofs.Plan.TypingFormsC

/-! `comb` is the least head: the list operators without a body, and the keys. -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir
open Classical

variable {P : Program} {Γ : Scope}

theorem formOk_top (hΓ : Scope.WF P Γ) (l c : Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) [l, c] kids) :
    FormOk P Γ (.top l c) kids := by
  obtain ⟨kl, kc, rfl, h1, h2⟩ := forall₂_two hk
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, ha, hb, rfl⟩ := h
    obtain ⟨E0, hE, hs, _⟩ := listBase_of_typed hΓ h1 ha
    have hc := (typed_iff_check hΓ h2).mp hb
    exact ⟨_, by simp [comb, hE, hc], Ty.Sub.list hs⟩
  · cases hE : listBase P Γ.definition kl with
    | none => simp [comb, hE] at h
    | some e0 =>
      simp only [comb, hE] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        exact ⟨e0, typed_of_listBase h1 hE, (typed_iff_check hΓ h2).mpr hc, rfl⟩
      · simp at h

theorem formOk_first (hΓ : Scope.WF P Γ) (l : Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) [l] kids) :
    FormOk P Γ (.first l) kids := by
  obtain ⟨kl, rfl, h1⟩ := forall₂_one hk
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, ha, rfl⟩ := h
    obtain ⟨E0, hE, hs, _⟩ := listBase_of_typed hΓ h1 ha
    exact ⟨_, by simp [comb, hE], Ty.Sub.elem hs⟩
  · cases hE : listBase P Γ.definition kl with
    | none => simp [comb, hE] at h
    | some e0 =>
      simp only [comb, hE, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨e0, typed_of_listBase h1 hE, rfl⟩

theorem formOk_last (hΓ : Scope.WF P Γ) (l : Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) [l] kids) :
    FormOk P Γ (.last l) kids := by
  obtain ⟨kl, rfl, h1⟩ := forall₂_one hk
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, ha, rfl⟩ := h
    obtain ⟨E0, hE, hs, _⟩ := listBase_of_typed hΓ h1 ha
    exact ⟨_, by simp [comb, hE], Ty.Sub.elem hs⟩
  · cases hE : listBase P Γ.definition kl with
    | none => simp [comb, hE] at h
    | some e0 =>
      simp only [comb, hE, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨e0, typed_of_listBase h1 hE, rfl⟩

/-! ### Key parts -/

theorem instDefs_sub {E0 E : Elem} {s : Finset Nat} (h : Elem.Sub E0 E) (hs : E.instDefs = some s) :
    ∃ s0, E0.instDefs = some s0 ∧ s0 ⊆ s := by
  cases h with
  | refl => exact ⟨s, hs, subset_rfl⟩
  | inst h =>
    simp only [Elem.instDefs, Option.some.injEq] at hs
    subst hs; exact ⟨_, rfl, h⟩
  | row h =>
    simp only [Elem.instDefs, Option.some.injEq] at hs
    subst hs; exact ⟨_, rfl, Finset.singleton_subset_iff.mpr h⟩

theorem sub_inst_of_instDefs {E : Elem} {x z : Finset Nat} (h : E.instDefs = some x) (hz : x ⊆ z) :
    Elem.Sub E (.inst z) := by
  cases E with
  | inst a => simp only [Elem.instDefs, Option.some.injEq] at h; subst h; exact Elem.Sub.inst hz
  | row d =>
    simp only [Elem.instDefs, Option.some.injEq] at h; subst h
    exact Elem.Sub.row (Finset.singleton_subset_iff.mp hz)
  | _ => simp [Elem.instDefs] at h

theorem wf_instDefs_nonempty {D : Nat} {E : Elem} {s : Finset Nat} (hw : Elem.WF P D E)
    (h : E.instDefs = some s) : s.Nonempty := by
  cases E with
  | inst a => simp only [Elem.instDefs, Option.some.injEq] at h; subst h; exact hw.1
  | row d => simp only [Elem.instDefs, Option.some.injEq] at h; subst h; exact Finset.singleton_nonempty _
  | _ => simp [Elem.instDefs] at h

theorem wf_instDefs_lt {D : Nat} {E : Elem} {s : Finset Nat} (hw : Elem.WF P D E)
    (h : E.instDefs = some s) : ∀ d ∈ s, d < P.definitions.length := by
  cases E with
  | inst a => simp only [Elem.instDefs, Option.some.injEq] at h; subst h; exact hw.2
  | row d =>
    simp only [Elem.instDefs, Option.some.injEq] at h; subst h
    intro x hx; rw [Finset.mem_singleton.mp hx]; exact hw.2
  | _ => simp [Elem.instDefs] at h

theorem keyParts_mono {s s0 : Finset Nat} {ps : List KeyPart} (h : KeyParts P s ps)
    (hs : s0 ⊆ s) (hne : s0.Nonempty) : KeyParts P s0 ps :=
  ⟨hne, fun d hd => h.2 d (hs hd)⟩

theorem keyParts_unique {s : Finset Nat} {ps ps' : List KeyPart} (h : KeyParts P s ps)
    (h' : KeyParts P s ps') : ps = ps' := by
  obtain ⟨d, hd⟩ := h.1
  obtain ⟨D, hD, _, hk⟩ := h.2 d hd
  obtain ⟨D', hD', _, hk'⟩ := h'.2 d hd
  rw [hD] at hD'; cases hD'
  rw [hk] at hk'; exact Option.some.inj hk'

theorem keyParts_eq_some {s : Finset Nat} {ps : List KeyPart} (h : KeyParts P s ps) :
    keyParts P s = some ps := by
  have hex : ∃ ps, KeyParts P s ps := ⟨ps, h⟩
  simp only [keyParts, hex, ↓reduceDIte]
  rw [keyParts_unique hex.choose_spec h]

theorem keyParts_spec {s : Finset Nat} {ps : List KeyPart} (h : keyParts P s = some ps) :
    KeyParts P s ps := by
  by_cases hex : ∃ ps, KeyParts P s ps
  · simp only [keyParts, hex, ↓reduceDIte, Option.some.injEq] at h
    subst h; exact hex.choose_spec
  · simp [keyParts, hex] at h

theorem formOk_unique (hΓ : Scope.WF P Γ) (l : Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) [l] kids) :
    FormOk P Γ (.unique l) kids := by
  obtain ⟨kl, rfl, h1⟩ := forall₂_one hk
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, s, ps, ha, hs, hkp, rfl⟩ := h
    obtain ⟨E0, hE, hsub, _⟩ := listBase_of_typed hΓ h1 ha
    obtain ⟨s0, hs0, hss⟩ := instDefs_sub hsub hs
    have hne := wf_instDefs_nonempty (wf_of_listBase hΓ h1 hE) hs0
    have := keyParts_eq_some (keyParts_mono hkp hss hne)
    exact ⟨_, by simp [comb, hE, hs0, this], Ty.Sub.refl _⟩
  · cases hE : listBase P Γ.definition kl with
    | none => simp [comb, hE] at h
    | some e0 =>
      cases hs0 : e0.instDefs with
      | none => simp [comb, hE, hs0] at h
      | some s0 =>
        simp only [comb, hE, hs0] at h
        split at h
        · rename_i hc
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp hc
          exact ⟨e0, s0, ps, typed_of_listBase h1 hE, hs0, keyParts_spec hps, rfl⟩
        · simp at h

theorem formOk_index (hΓ : Scope.WF P Γ) (l : Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) [l] kids) :
    FormOk P Γ (.index l) kids := by
  obtain ⟨kl, rfl, h1⟩ := forall₂_one hk
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, s, ps, ha, hs, hkp, hw, rfl⟩ := h
    obtain ⟨E0, hE, hsub, _⟩ := listBase_of_typed hΓ h1 ha
    obtain ⟨s0, hs0, hss⟩ := instDefs_sub hsub hs
    have hwE := wf_of_listBase hΓ h1 hE
    have hne := wf_instDefs_nonempty hwE hs0
    have hkp0 := keyParts_eq_some (keyParts_mono hkp hss hne)
    have hw0 : Ty.WF P Γ.definition (.keyed s0 ps) :=
      ⟨keyParts_mono hkp hss hne, hw.2.1, hw.2.2⟩
    exact ⟨_, by simp [comb, hE, hs0, hkp0, hw0], Ty.Sub.keyed hss⟩
  · cases hE : listBase P Γ.definition kl with
    | none => simp [comb, hE] at h
    | some e0 =>
      cases hs0 : e0.instDefs with
      | none => simp [comb, hE, hs0] at h
      | some s0 =>
        cases hkp : keyParts P s0 with
        | none => simp [comb, hE, hs0, hkp] at h
        | some ps =>
          simp only [comb, hE, hs0, hkp] at h
          split at h
          · rename_i hw
            simp only [Option.some.injEq] at h; subst h
            exact ⟨e0, s0, ps, typed_of_listBase h1 hE, hs0, keyParts_spec hkp, hw, rfl⟩
          · simp at h

end Lemma.Ir.Typing
