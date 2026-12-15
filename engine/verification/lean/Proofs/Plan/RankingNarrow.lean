module
public import Proofs.Plan.RankingInv
public import Proofs.Plan.TypingLeastNarrow

/-! `Ranked` is monotone in the scope: the evidence ranks an expression in a scope below one that
has binders of types that are below. What `Ranked` asks of the scope is typings, and a typing in a
scope is a typing in a scope below it (`Typed.narrow`). -/

@[expose] public section

namespace Lemma.Ir

open Lemma.Ir.Typing

variable {P : Program} {A : Annotations}

theorem Ranked.narrow {Γb : Scope} {ops : List (Nat × Nat)} {e : Expr} {a : Ann}
    (h : Ranked P A Γb ops e a) :
    ∀ Γs, ScopeLe Γs Γb → Scope.WF P Γb → Scope.WF P Γs → Ranked P A Γs ops e a := by
  induction h with
  | plain hp hl hb _ ih =>
    intro Γs hle hΓ hΓs
    exact Ranked.plain hp hl hb (fun p hp' => ih p hp' Γs hle hΓ hΓs)
  | name hp hb =>
    intro Γs hle _ _
    exact Ranked.name hp (by rw [hle.1]; exact hb)
  | binder hp hb => intro Γs _ _ _; exact Ranked.binder hp hb
  | project hp hb _ hd ih =>
    intro Γs hle hΓ hΓs
    refine Ranked.project hp hb (ih Γs hle hΓ hΓs) (fun d hd' => ?_)
    rcases hd d hd' with h | ⟨ht, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨Typed.narrow ht Γs hle hΓ, hr⟩
  | apply hl hb _ hk ih =>
    intro Γs hle hΓ hΓs
    exact Ranked.apply hl hb (fun p hp => ih p hp Γs hle hΓ hΓs) hk
  | @unit Γb' ops' fs ss a hl hb _ hss ht hu ih =>
    intro Γs hle hΓ hΓs
    obtain ⟨ss', hss', hq⟩ := zip_choice (fun (f : Expr × Nat × Nat × Int) (s' : Finset Nat) =>
        (∃ E, Typed.Least P Γs f.1 (.elem E) ∧ E.instDefs = some s') ∧
          ∀ d ∈ s', A.unitRank d f.2.1 f.2.2.1 < a.rank) fs (by
      intro f hf
      obtain ⟨s, ⟨E, hL, hs⟩, hus⟩ := zip_choice_of (fun (f : Expr × Nat × Nat × Int) s =>
          (∃ E, Typed.Least P Γb' f.1 (.elem E) ∧ E.instDefs = some s) ∧
            ∀ d ∈ s, A.unitRank d f.2.1 f.2.2.1 < a.rank) fs ss hss
        (fun p hp => ⟨ht p hp, hu p hp⟩) f hf
      obtain ⟨E', s', hL', hs', hsub⟩ := Typed.least_instDefs hΓs (Typed.narrow hL.1 Γs hle hΓ) hs
      exact ⟨s', ⟨E', hL', hs'⟩, fun d hd => hus d (hsub hd)⟩)
    exact Ranked.unit hl hb (fun p hp => ih p hp Γs hle hΓ hΓs) hss'
      (fun p hp => (hq p hp).1) (fun p hp => (hq p hp).2)
  | given hT hl hfb _ ih =>
    intro Γs hle hΓ hΓs
    exact Ranked.given (by rw [hle.1]; exact hT) hl hfb (fun p hp => ih p hp Γs hle hΓ hΓs)
  | body ho hp hbl hbb _ hT hty _ ihl ihb =>
    intro Γs hle hΓ hΓs
    have hWF := scopeWF_push hΓ (Typed.wf hT hΓ)
    have hws := Typed.wf hT hΓ
    rw [← hle.1] at hws
    exact Ranked.body ho hp hbl hbb (ihl Γs hle hΓ hΓs) (Typed.narrow hT Γs hle hΓ)
      (Typed.narrow hty _ (scopeLe_push_same hle _) hWF)
      (ihb _ (scopeLe_push_same hle _) hWF (scopeWF_push hΓs hws))
  | keyed hx hp hb _ hT hs hk ih =>
    intro Γs hle hΓ hΓs
    obtain ⟨E', s', hT', hs', hsub⟩ :=
      Typed.leastElem_instDefs hΓs (Typed.narrow hT.1 Γs hle hΓ) hs
    exact Ranked.keyed hx hp hb (ih Γs hle hΓ hΓs) hT' hs'
      (fun d hd => hk d (hsub hd))

end Lemma.Ir
