module
public import Proofs.Plan.TypingFormsB

/-! `comb` is the least head: the list operators with a body. -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir
open Classical

variable {P : Program} {Γ : Scope}

theorem tySub_elem_inv {k : Ty} {E : Elem} (h : Ty.Sub k (.elem E)) :
    ∃ a, k = .elem a ∧ Elem.Sub a E := by
  cases h with
  | refl => exact ⟨E, rfl, Elem.Sub.refl _⟩
  | elem h => exact ⟨_, rfl, h⟩

theorem elem_noInstance_of_ordered {K : Elem} (h : K.Ordered) : K.NoInstance := by
  cases K <;> first | exact h.elim | trivial

/-- The scope of a body: the binder of the least element type of the operand is well formed. -/
theorem scopeWF_body {l : Expr} {kl : Ty} {E0 : Elem} (hΓ : Scope.WF P Γ)
    (hl : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0) :
    Scope.WF P (Γ.push (.elem E0)) :=
  scopeWF_push hΓ (wf_of_listBase hΓ hl hE)

/-- A body typed with a binder of a list element type above the least one is typed with the least. -/
theorem body_facts {l b : Expr} {kl : Ty} {E0 E : Elem} {T : Ty} (hΓ : Scope.WF P Γ)
    (hl : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0)
    (h : Typed P Γ l (.list E)) (hb : Typed P (Γ.push (.elem E)) b T) :
    Elem.Sub E0 E ∧ Typed P (Γ.push (.elem E0)) b T := by
  obtain ⟨E0', hE', hs, _⟩ := listBase_of_typed hΓ hl h
  rw [hE] at hE'
  cases hE'
  exact ⟨hs, (body_narrow hΓ h hs hb).2⟩

theorem formOk_map (hΓ : Scope.WF P Γ) (l b : Expr) (kl kb : Ty) (E0 : Elem)
    (hl : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0)
    (hb : Typed.Least P (Γ.push (.elem E0)) b kb) : FormOk P Γ (.map l b) [kl, kb] := by
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, E', h1, h2, rfl⟩ := h
    obtain ⟨hs, h3⟩ := body_facts hΓ hl hE h1 h2
    obtain ⟨a, ha, has⟩ := tySub_elem_inv (hb.2 _ h3)
    subst ha
    exact ⟨_, by simp [comb, hE], Ty.Sub.list has⟩
  · simp only [comb, hE] at h
    rcases kb with a | _ | _ <;> simp at h
    subst h
    exact ⟨E0, a, typed_of_listBase hl hE, hb.1, rfl⟩

theorem formOk_filter (hΓ : Scope.WF P Γ) (l b : Expr) (kl kb : Ty) (E0 : Elem)
    (hl : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0)
    (hb : Typed.Least P (Γ.push (.elem E0)) b kb) : FormOk P Γ (.filter l b) [kl, kb] := by
  have hΓ' := scopeWF_body hΓ hl hE
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, h1, h2, rfl⟩ := h
    obtain ⟨hs, h3⟩ := body_facts hΓ hl hE h1 h2
    have hc : check P Γ.definition kb _ := (typed_iff_check hΓ' hb).mp h3
    exact ⟨_, by simp [comb, hE, hc], Ty.Sub.list hs⟩
  · simp only [comb, hE] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨E0, typed_of_listBase hl hE, (typed_iff_check hΓ' hb).mpr hc, rfl⟩
    · simp at h

theorem formOk_find (hΓ : Scope.WF P Γ) (l b : Expr) (kl kb : Ty) (E0 : Elem)
    (hl : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0)
    (hb : Typed.Least P (Γ.push (.elem E0)) b kb) : FormOk P Γ (.find l b) [kl, kb] := by
  have hΓ' := scopeWF_body hΓ hl hE
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, h1, h2, rfl⟩ := h
    obtain ⟨hs, h3⟩ := body_facts hΓ hl hE h1 h2
    have hc : check P Γ.definition kb _ := (typed_iff_check hΓ' hb).mp h3
    exact ⟨_, by simp [comb, hE, hc], Ty.Sub.elem hs⟩
  · simp only [comb, hE] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨E0, typed_of_listBase hl hE, (typed_iff_check hΓ' hb).mpr hc, rfl⟩
    · simp at h

theorem formOk_any (hΓ : Scope.WF P Γ) (l b : Expr) (kl kb : Ty) (E0 : Elem)
    (hl : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0)
    (hb : Typed.Least P (Γ.push (.elem E0)) b kb) : FormOk P Γ (.any l b) [kl, kb] := by
  have hΓ' := scopeWF_body hΓ hl hE
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, h1, h2, rfl⟩ := h
    obtain ⟨hs, h3⟩ := body_facts hΓ hl hE h1 h2
    have hc : check P Γ.definition kb _ := (typed_iff_check hΓ' hb).mp h3
    exact ⟨_, by simp [comb, hE, hc], Ty.Sub.refl _⟩
  · simp only [comb, hE] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨E0, typed_of_listBase hl hE, (typed_iff_check hΓ' hb).mpr hc, rfl⟩
    · simp at h

theorem formOk_all (hΓ : Scope.WF P Γ) (l b : Expr) (kl kb : Ty) (E0 : Elem)
    (hl : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0)
    (hb : Typed.Least P (Γ.push (.elem E0)) b kb) : FormOk P Γ (.all l b) [kl, kb] := by
  have hΓ' := scopeWF_body hΓ hl hE
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, h1, h2, rfl⟩ := h
    obtain ⟨hs, h3⟩ := body_facts hΓ hl hE h1 h2
    have hc : check P Γ.definition kb _ := (typed_iff_check hΓ' hb).mp h3
    exact ⟨_, by simp [comb, hE, hc], Ty.Sub.refl _⟩
  · simp only [comb, hE] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨E0, typed_of_listBase hl hE, (typed_iff_check hΓ' hb).mpr hc, rfl⟩
    · simp at h

theorem formOk_sort (hΓ : Scope.WF P Γ) (l b : Expr) (dir : Direction) (kl kb : Ty) (E0 : Elem)
    (hl : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0)
    (hb : Typed.Least P (Γ.push (.elem E0)) b kb) : FormOk P Γ (.sort l b dir) [kl, kb] := by
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, K, h1, h2, ho, rfl⟩ := h
    obtain ⟨hs, h3⟩ := body_facts hΓ hl hE h1 h2
    have hk := least_noInstance hb (elem_noInstance_of_ordered ho) h3
    subst hk
    exact ⟨_, by simp [comb, hE, ho], Ty.Sub.list hs⟩
  · simp only [comb, hE] at h
    rcases kb with a | _ | _ <;> simp at h
    obtain ⟨ho, rfl⟩ := h
    exact ⟨E0, a, typed_of_listBase hl hE, hb.1, ho, rfl⟩

theorem formOk_sum (hΓ : Scope.WF P Γ) (l b : Expr) (T : Elem) (kl kb : Ty) (E0 : Elem)
    (hl : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0)
    (hb : Typed.Least P (Γ.push (.elem E0)) b kb) : FormOk P Γ (.sum l b T) [kl, kb] := by
  have hΓ' := scopeWF_body hΓ hl hE
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, h1, h2, hT, hw, rfl⟩ := h
    obtain ⟨hs, h3⟩ := body_facts hΓ hl hE h1 h2
    have hc : check P Γ.definition kb _ := (typed_iff_check hΓ' hb).mp h3
    refine ⟨_, ?_, Ty.Sub.refl _⟩
    simp only [comb, hE]
    rw [ite_of ⟨hT, hc, hw⟩]
  · simp only [comb, hE] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨E0, typed_of_listBase hl hE, (typed_iff_check hΓ' hb).mpr hc.2.1, hc.1, hc.2.2, rfl⟩
    · simp at h

theorem formOk_product (hΓ : Scope.WF P Γ) (l b : Expr) (kl kb : Ty) (E0 : Elem)
    (hl : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0)
    (hb : Typed.Least P (Γ.push (.elem E0)) b kb) : FormOk P Γ (.product l b) [kl, kb] := by
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, T, h1, h2, hT, rfl⟩ := h
    obtain ⟨hs, h3⟩ := body_facts hΓ hl hE h1 h2
    have hn : T.NoInstance := by rcases hT with rfl | rfl <;> trivial
    have hk := least_noInstance hb hn h3
    subst hk
    refine ⟨_, ?_, Ty.Sub.refl _⟩
    simp only [comb, hE]
    exact ite_of hT
  · simp only [comb, hE] at h
    rcases kb with a | _ | _ <;> simp at h
    obtain ⟨ho, rfl⟩ := h
    exact ⟨E0, a, typed_of_listBase hl hE, hb.1, ho, rfl⟩

end Lemma.Ir.Typing
