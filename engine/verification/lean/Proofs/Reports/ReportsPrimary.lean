module

public import Proofs.Reports.PrimaryOf
public import Proofs.Reports.ScopeWalk
public import Proofs.Reports.FailsComplete
public import Proofs.Reports.ReportsCompleteOf
public import Proofs.Plan.TypingFormsParts
public import Proofs.Reasons.TypingHasWalk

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
    (Lemma.Ir.TyHas.has_walk ns _ e c.1 n.1 ht (fun T hT => by simp at hT) hH)

end Primary

/-- Every program that is not planned has a primary report. -/
theorem reportsPrimary : ReportsPrimary := by
  refine reportsPrimary_of_unsupported (reportsComplete_of failsComplete) ?_
  intro P A r hr hs hu
  rcases r with ⟨sp, k, c, b⟩
  cases k <;> cases sp <;> cases c <;> simp only [Primary.RankUnsupportedReport] at hu
  · obtain ⟨D, m, hD, hm, hU⟩ := hu
    exact Primary.noType_member hD hm (Primary.rankUnsupported_not_has hU)
  · obtain ⟨D, t, r, hD, ht, hm, hr2, hu2, hU⟩ := hu
    exact Primary.noType_size hD ht hm hr2 hu2 (Primary.rankUnsupported_not_has hU)

end Lemma.Ir
