module
public import Proofs.Plan.TypingFormsF

/-! `CombCorrect`, `TypedOfLeast`: `comb` is the least type of an expression of the least types of
its parts (`Specification/Link/Typing.lean`). -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir
open Classical

variable {P : Program} {Γ : Scope}

/-- Every form: `comb` is the least head of the expression. -/
theorem formOk_of_kids {e : Expr} {kids : List Ty} (hΓ : Scope.WF P Γ)
    (hk : KidTys P Γ e kids) : FormOk P Γ e kids := by
  cases hk with
  | parts hn h =>
    cases e with
    | boolean b => exact formOk_boolean b kids
    | number q => exact formOk_number q kids
    | text s => exact formOk_text s kids
    | given l fb => exact formOk_given hΓ l fb kids h
    | self => exact formOk_self kids
    | name l => exact formOk_name l kids
    | binder k => exact formOk_binder k kids
    | project e l s T => exact formOk_project hΓ e l s T kids h
    | apply f n args => exact formOk_apply hΓ f n args kids h
    | unit fs => exact formOk_unit hΓ fs kids h
    | prim op es => exact formOk_prim op es kids h
    | range lo hi => exact formOk_range lo hi kids h
    | lower e => exact formOk_lower e kids h
    | isVeto e => exact formOk_isVeto e kids h
    | upper e => exact formOk_upper e kids h
    | member x r => exact formOk_member x r kids h
    | and es => exact formOk_and es kids h
    | or es => exact formOk_or es kids h
    | choose d bs T => exact formOk_choose hΓ d bs T kids h
    | violate g es T => exact formOk_violate g es T kids h
    | list es E => exact formOk_list hΓ es E kids h
    | append a b => exact formOk_append hΓ a b kids h
    | top l c => exact formOk_top hΓ l c kids h
    | first l => exact formOk_first hΓ l kids h
    | last l => exact formOk_last hΓ l kids h
    | unique l => exact formOk_unique hΓ l kids h
    | index l => exact formOk_index hΓ l kids h
    | lookup t ks => exact formOk_lookup hΓ t ks kids h
    | sizeOf m u => exact formOk_sizeOf m u kids
    | map l b => simp [Expr.bodyOp?] at hn
    | filter l b => simp [Expr.bodyOp?] at hn
    | sort l b d => simp [Expr.bodyOp?] at hn
    | find l b => simp [Expr.bodyOp?] at hn
    | any l b => simp [Expr.bodyOp?] at hn
    | all l b => simp [Expr.bodyOp?] at hn
    | sum l b T => simp [Expr.bodyOp?] at hn
    | product l b => simp [Expr.bodyOp?] at hn
  | body hb hl hE hbody =>
    cases e with
    | map l b =>
      simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb; exact formOk_map hΓ _ _ _ _ _ hl hE hbody
    | filter l b =>
      simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb; exact formOk_filter hΓ _ _ _ _ _ hl hE hbody
    | sort l b d =>
      simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb; exact formOk_sort hΓ _ _ _ _ _ _ hl hE hbody
    | find l b =>
      simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb; exact formOk_find hΓ _ _ _ _ _ hl hE hbody
    | any l b =>
      simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb; exact formOk_any hΓ _ _ _ _ _ hl hE hbody
    | all l b =>
      simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb; exact formOk_all hΓ _ _ _ _ _ hl hE hbody
    | sum l b T =>
      simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb; exact formOk_sum hΓ _ _ _ _ _ _ hl hE hbody
    | product l b =>
      simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb; exact formOk_product hΓ _ _ _ _ _ hl hE hbody
    | _ => simp [Expr.bodyOp?] at hb

/-- A typing of an expression is the least type of `comb`, or above it and well formed. -/
theorem comb_iff {e : Expr} {kids : List Ty} (hΓ : Scope.WF P Γ) (hk : KidTys P Γ e kids)
    (T : Ty) :
    Typed P Γ e T ↔ ∃ L, comb P Γ e kids = some L ∧ check P Γ.definition L T := by
  have fo := formOk_of_kids hΓ hk
  constructor
  · intro h
    obtain ⟨T0, h0, hs⟩ := Typed.hd h
    obtain ⟨L, hL, hLs⟩ := fo.1 T0 h0
    exact ⟨L, hL, check_of_sub (Lemma.Ir.Ty.Sub.trans hLs hs) (Typed.wf h hΓ)⟩
  · rintro ⟨L, hL, hc⟩
    have hT := (fo.2 L hL).typed
    rcases hc with rfl | ⟨hs, hw⟩
    · exact hT
    · exact Typed.sub hT hs hw

theorem combCorrect_proof : CombCorrect := by
  intro P Γ e kids hΓ hk
  constructor
  · intro L hL
    refine ⟨(comb_iff hΓ hk L).mpr ⟨L, hL, check_refl _ _ _⟩, fun T' hT' => ?_⟩
    obtain ⟨L', hL', hc⟩ := (comb_iff hΓ hk T').mp hT'
    rw [hL] at hL'
    cases hL'
    exact check_sub hc
  · intro hn T hT
    obtain ⟨L, hL, _⟩ := (comb_iff hΓ hk T).mp hT
    rw [hn] at hL
    cases hL

end Lemma.Ir.Typing
