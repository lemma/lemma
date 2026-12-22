module
public import Proofs.Plan.TypingNarrowSub

/-! Narrowing: an expression typed in a scope is typed in a scope with the same definition whose
binders are pointwise below (`Specification/Link/Typing.lean`, `PrincipalTypes`). -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir

/-- `Γs` has the definition of `Γb` and binders that are below those of `Γb`, one by one. -/
def ScopeLe (Γs Γb : Scope) : Prop :=
  Γs.definition = Γb.definition ∧ List.Forall₂ Ty.Sub Γs.binders Γb.binders

theorem scopeLe_push {Γs Γb : Scope} (h : ScopeLe Γs Γb) {E E' : Elem} (hE : Elem.Sub E E') :
    ScopeLe (Γs.push (.elem E)) (Γb.push (.elem E')) :=
  ⟨h.1, List.Forall₂.cons (Ty.Sub.elem hE) h.2⟩

theorem scopeLe_refl (Γ : Scope) : ScopeLe Γ Γ :=
  ⟨rfl, List.forall₂_same.mpr fun t _ => Ty.Sub.refl t⟩

theorem forall₂_getElem?_sub {l m : List Ty} (h : List.Forall₂ Ty.Sub l m) {k : Nat} {T : Ty}
    (hk : m[k]? = some T) : ∃ Ts, l[k]? = some Ts ∧ Ty.Sub Ts T := by
  induction h generalizing k with
  | nil => simp at hk
  | cons hr _ ih =>
    cases k with
    | zero => simp at hk; subst hk; exact ⟨_, rfl, hr⟩
    | succ k => exact ih (by simpa using hk)

theorem scopeLe_push_same {Γs Γb : Scope} (h : ScopeLe Γs Γb) (E : Elem) :
    ScopeLe (Γs.push (.elem E)) (Γb.push (.elem E)) := scopeLe_push h (Elem.Sub.refl E)

/-- A typing in the scope `Γb` is a typing in a scope below it. -/
theorem Typed.narrow {P : Program} {Γb : Scope} {e : Expr} {T : Ty} (h : Typed P Γb e T) :
    ∀ Γs, ScopeLe Γs Γb → Scope.WF P Γb → Typed P Γs e T := by
  induction h with
  | sub _ hs hw ih =>
    intro Γs hle hΓ
    exact Typed.sub (ih Γs hle hΓ) hs (by rw [hle.1]; exact hw)
  | boolean => intro Γs _ _; exact Typed.boolean
  | number h => intro Γs _ _; exact Typed.number h
  | text h hs => intro Γs _ _; exact Typed.text h hs
  | given hT hw _ ih =>
    intro Γs hle hΓ
    exact Typed.given (by rw [hle.1]; exact hT) (by rw [hle.1]; exact hw)
      fun f hf => ih f hf Γs hle hΓ
  | name h hw => intro Γs hle _; exact Typed.name (by rw [hle.1]; exact h) (by rw [hle.1]; exact hw)
  | binder hb =>
    intro Γs hle hΓ
    obtain ⟨Ts, hTs, hsub⟩ := forall₂_getElem?_sub hle.2 hb
    exact Typed.sub (Typed.binder hTs) hsub (by rw [hle.1]; exact hΓ _ (List.mem_of_getElem? hb))
  | self hw => intro Γs hle _; rw [← hle.1] at hw ⊢; exact Typed.self hw
  | project _ hm hw ih =>
    intro Γs hle hΓ
    exact Typed.project (ih Γs hle hΓ) hm (by rw [hle.1]; exact hw)
  | apply ha _ hw ih =>
    intro Γs hle hΓ
    exact Typed.apply ha (fun a ha' T hT => ih a ha' T hT Γs hle hΓ) (by rw [hle.1]; exact hw)
  | unit hne hf hss _ ht hone hd hw ih =>
    intro Γs hle hΓ
    exact Typed.unit hne hf hss (fun p hp => ih p hp Γs hle hΓ) ht hone hd (by rw [hle.1]; exact hw)
  | prim hl _ ho hw ih =>
    intro Γs hle hΓ
    exact Typed.prim hl (fun p hp => ih p hp Γs hle hΓ) ho (by rw [hle.1]; exact hw)
  | range _ _ ih1 ih2 => intro Γs hle hΓ; exact Typed.range (ih1 Γs hle hΓ) (ih2 Γs hle hΓ)
  | lower _ ih => intro Γs hle hΓ; exact Typed.lower (ih Γs hle hΓ)
  | isVeto _ ih => intro Γs hle hΓ; exact Typed.isVeto (ih Γs hle hΓ)
  | upper _ ih => intro Γs hle hΓ; exact Typed.upper (ih Γs hle hΓ)
  | member _ _ ih1 ih2 => intro Γs hle hΓ; exact Typed.member (ih1 Γs hle hΓ) (ih2 Γs hle hΓ)
  | and _ ih => intro Γs hle hΓ; exact Typed.and fun e he => ih e he Γs hle hΓ
  | or _ ih => intro Γs hle hΓ; exact Typed.or fun e he => ih e he Γs hle hΓ
  | choose _ _ _ hw ih1 ih2 ih3 =>
    intro Γs hle hΓ
    exact Typed.choose (ih1 Γs hle hΓ) (fun b hb => ih2 b hb Γs hle hΓ)
      (fun b hb => ih3 b hb Γs hle hΓ) (by rw [hle.1]; exact hw)
  | violate hl _ ha hw ih =>
    intro Γs hle hΓ
    exact Typed.violate hl (fun p hp => ih p hp Γs hle hΓ) ha (by rw [hle.1]; exact hw)
  | list _ hw ih =>
    intro Γs hle hΓ
    exact Typed.list (fun e he => ih e he Γs hle hΓ) (by rw [hle.1]; exact hw)
  | append _ _ hw ih1 ih2 =>
    intro Γs hle hΓ
    exact Typed.append (ih1 Γs hle hΓ) (ih2 Γs hle hΓ) (by rw [hle.1]; exact hw)
  | map hl _ ihl ihb =>
    intro Γs hle hΓ
    exact Typed.map (ihl Γs hle hΓ)
      (ihb _ (scopeLe_push_same hle _) (scopeWF_push hΓ (Typed.wf hl hΓ)))
  | filter hl _ ihl ihb =>
    intro Γs hle hΓ
    exact Typed.filter (ihl Γs hle hΓ)
      (ihb _ (scopeLe_push_same hle _) (scopeWF_push hΓ (Typed.wf hl hΓ)))
  | sort hl _ ho ihl ihb =>
    intro Γs hle hΓ
    exact Typed.sort (ihl Γs hle hΓ)
      (ihb _ (scopeLe_push_same hle _) (scopeWF_push hΓ (Typed.wf hl hΓ))) ho
  | find hl _ ihl ihb =>
    intro Γs hle hΓ
    exact Typed.find (ihl Γs hle hΓ)
      (ihb _ (scopeLe_push_same hle _) (scopeWF_push hΓ (Typed.wf hl hΓ)))
  | any hl _ ihl ihb =>
    intro Γs hle hΓ
    exact Typed.any (ihl Γs hle hΓ)
      (ihb _ (scopeLe_push_same hle _) (scopeWF_push hΓ (Typed.wf hl hΓ)))
  | all hl _ ihl ihb =>
    intro Γs hle hΓ
    exact Typed.all (ihl Γs hle hΓ)
      (ihb _ (scopeLe_push_same hle _) (scopeWF_push hΓ (Typed.wf hl hΓ)))
  | sum hl _ hT hw ihl ihb =>
    intro Γs hle hΓ
    exact Typed.sum (ihl Γs hle hΓ)
      (ihb _ (scopeLe_push_same hle _) (scopeWF_push hΓ (Typed.wf hl hΓ))) hT
      (by rw [hle.1]; exact hw)
  | product hl _ hT ihl ihb =>
    intro Γs hle hΓ
    exact Typed.product (ihl Γs hle hΓ)
      (ihb _ (scopeLe_push_same hle _) (scopeWF_push hΓ (Typed.wf hl hΓ))) hT
  | top _ _ ihl ihc => intro Γs hle hΓ; exact Typed.top (ihl Γs hle hΓ) (ihc Γs hle hΓ)
  | first _ ih => intro Γs hle hΓ; exact Typed.first (ih Γs hle hΓ)
  | last _ ih => intro Γs hle hΓ; exact Typed.last (ih Γs hle hΓ)
  | unique _ hs hk ih => intro Γs hle hΓ; exact Typed.unique (ih Γs hle hΓ) hs hk
  | index _ hs hk hw ih =>
    intro Γs hle hΓ
    exact Typed.index (ih Γs hle hΓ) hs hk (by rw [hle.1]; exact hw)
  | lookup _ hl _ hw iht ihk =>
    intro Γs hle hΓ
    exact Typed.lookup (iht Γs hle hΓ) hl (fun p hp => ihk p hp Γs hle hΓ) (by rw [hle.1]; exact hw)

end Lemma.Ir.Typing
