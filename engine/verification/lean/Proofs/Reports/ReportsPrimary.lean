module

public import Proofs.Reports.PrimaryOf
public import Proofs.Reports.ScopeWalk
public import Proofs.Reports.FailsComplete
public import Proofs.Reports.ReportsCompleteOf
public import Proofs.Plan.TypingFormsParts

/-! `ReportsPrimary`. A secondary ranking by `Ranked.Unsupported` is at a node
without a type, which is the case of the whole expression, so that its `noType` cause is a primary
report or is secondary to a scope cause. -/

@[expose] public section

namespace Lemma.Ir

open Classical
open Lemma.Ir.Typing

namespace Primary

variable {P : Program}

/-- A step of the walk of the ranking is a step of the walk of the typing. -/
theorem rankStep_typeStep {c c' : Scope × List (Nat × Nat)} {n n' : Expr × Ann} {i : Nat}
    (h : P.RankStep c n i c' n') : P.TypeStep c.1 n.1 i c'.1 n'.1 := by
  obtain ⟨h1, -, h3⟩ := h
  refine ⟨h1, ?_⟩
  rcases hb : n.1.bodyOp? with _ | ⟨l, b⟩
  · simp only [hb] at h3 ⊢
    subst h3
    rfl
  · simp only [hb] at h3 ⊢
    by_cases hi : i = 1
    · simp only [hi, ite_true] at h3 ⊢
      obtain ⟨E, al, -, hE, hc, -⟩ := h3
      exact ⟨E, hE, hc⟩
    · simp only [hi, ite_false] at h3 ⊢
      subst h3
      rfl

theorem rankWalk_typeWalk :
    ∀ (ns : List Nat) (c : Scope × List (Nat × Nat)) (n : Expr × Ann)
      (cc : Scope × List (Nat × Nat)) (nn : Expr × Ann),
      Walk P.RankStep ns c n cc nn → Walk P.TypeStep ns c.1 n.1 cc.1 nn.1 := by
  intro ns
  induction ns with
  | nil =>
    intro c n cc nn w
    obtain ⟨rfl, rfl⟩ := w
    exact ⟨rfl, rfl⟩
  | cons i ns ih =>
    intro c n cc nn w
    obtain ⟨c1, n1, s, w⟩ := w
    exact ⟨c1.1, n1.1, rankStep_typeStep s, ih c1 n1 cc nn w⟩

/-- A part of an expression that has a type has a type, in the scope of the step. -/
theorem has_part {Γ Γ' : Scope} {e p : Expr} {i : Nat} (hΓ : Scope.WF P Γ) (h : Typed.Has P Γ e)
    (hs : P.TypeStep Γ e i Γ' p) : Typed.Has P Γ' p := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨hp, hm⟩ := hs
  obtain ⟨T0, h0, -⟩ := Typed.hd hT
  rcases hb : e.bodyOp? with _ | ⟨l, b⟩
  · simp only [hb] at hm
    subst hm
    exact hd_parts h0 hb p (List.mem_of_getElem? hp)
  · simp only [hb] at hm
    have hparts := Scoped.bodyOp_parts hb
    obtain ⟨E, T', h1, h2⟩ := hd_body h0 hb
    by_cases hi : i = 1
    · simp only [hi, ite_true] at hm
      obtain ⟨E0, hE0, rfl⟩ := hm
      rw [hparts] at hp
      simp [hi] at hp
      subst hp
      exact Typed.has_body_canonical hΓ hT hb hE0
    · simp only [hi, ite_false] at hm
      subst hm
      rw [hparts] at hp
      have hi0 : i = 0 := by
        rcases i with _ | _ | i
        · rfl
        · exact absurd rfl hi
        · simp at hp
      subst hi0
      simp at hp
      subst hp
      exact ⟨_, h1⟩

/-- A typed expression has a type at the end of every walk of the typing. -/
theorem has_walk :
    ∀ (ns : List Nat) (Γ : Scope) (e : Expr) (Γc : Scope) (xc : Expr),
      Walk P.TypeStep ns Γ e Γc xc → Scope.WF P Γ → Typed.Has P Γ e → Typed.Has P Γc xc := by
  intro ns
  induction ns with
  | nil =>
    intro Γ e Γc xc w _ h
    obtain ⟨rfl, rfl⟩ := w
    exact h
  | cons i ns ih =>
    intro Γ e Γc xc w hΓ h
    obtain ⟨Γ1, p1, s, w⟩ := w
    refine ih Γ1 p1 Γc xc w ?_ (has_part hΓ h s)
    exact Scoped.type_walk_wf [i] Γ e Γ1 p1 ⟨Γ1, p1, s, rfl, rfl⟩ hΓ

/-- At a node where `Ranked.Unsupported` holds the expression has no type. -/
theorem unsupported_not_has_node {A : Annotations} {Γ : Scope} {e : Expr} {a : Ann}
    (hΓ : Scope.WF P Γ) (hu : Ranked.Unsupported P A Γ e a) : ¬ Typed.Has P Γ e := by
  by_cases hp : ∀ x l s T, e ≠ .project x l s T
  · exact unsupported_not_has hΓ hu hp
  · push Not at hp
    obtain ⟨x, l, s, T, rfl⟩ := hp
    rintro ⟨T', hT⟩
    obtain ⟨T0, h0, -⟩ := Typed.hd hT
    rcases hu with ⟨x', l', s', T'', he, d, -, -, hx⟩ | ⟨fs, he, -⟩ | ⟨l', b, hb, -⟩ | ⟨y, he, -⟩
    · injection he with he1
      subst he1
      exact hx (hd_parts h0 rfl x (by simp [Expr.parts]))
    · cases he
    · simp [Expr.bodyOp?] at hb
    · rcases he with he | he <;> cases he

/-- A ranking that fails secondarily by `Ranked.Unsupported` is of an expression that has no type. -/
theorem rankUnsupported_not_has {A : Annotations} {d : Nat} {e : Expr} {a : Ann} {ns : List Nat}
    (h : RankUnsupported P A d e a ns) : ¬ Typed.Has P ⟨d, []⟩ e := by
  obtain ⟨-, c, n, hw, -, hq⟩ := h
  intro hH
  have ht := rankWalk_typeWalk ns _ _ c n hw
  exact unsupported_not_has_node
    (Scoped.type_walk_wf ns _ e c.1 n.1 ht (fun T hT => by simp at hT)) hq
    (has_walk ns _ e c.1 n.1 ht (fun T hT => by simp at hT) hH)

end Primary

/-- Every program that is not planned has a primary report. -/
theorem reportsPrimary : ReportsPrimary := by
  refine reportsPrimary_of_unsupported (reportsComplete_of failsComplete) ?_
  intro P A L r hr hs hu
  have hT : ¬ P.TooManyOccurrences A := by
    obtain ⟨-, hfil, -, -⟩ := hr
    apply hfil
    rcases r with ⟨sp, k, c, b⟩
    cases k <;> cases sp <;> cases c <;> simp only [Primary.RankUnsupportedReport] at hu <;>
      simp [Reason.InExpression]
  rcases r with ⟨sp, k, c, b⟩
  cases k <;> cases sp <;> cases c <;> simp only [Primary.RankUnsupportedReport] at hu
  · obtain ⟨D, m, hD, hm, hU⟩ := hu
    exact Primary.noType_member hD hm (Primary.rankUnsupported_not_has hU) hT
  · obtain ⟨D, t, r, hD, ht, hm, hr2, hu2, hU⟩ := hu
    exact Primary.noType_size hD ht hm hr2 hu2 (Primary.rankUnsupported_not_has hU) hT

end Lemma.Ir
