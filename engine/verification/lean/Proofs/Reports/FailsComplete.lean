module

public import Proofs.Reports.FailsCompleteScope
public import Proofs.Reports.FailsCompleteTyping
public import Proofs.Reports.FailsCompleteRank

/-! `FailsComplete` (`Specification/Ir/Reports.lean`): a premise of a kind does not hold at a spot
exactly when some cause holds there. By cases on the kind and the spot, as `Spot.Holds` and
`Spot.Fails` are. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem failsComplete : FailsComplete := by
  intro P A k s
  match k, s with
  | .scope, .program =>
    simp only [Spot.Holds, Spot.Fails]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hc, h⟩ => h⟩
  | .scope, .definition d =>
    simp only [Spot.Holds, Spot.Fails]
    constructor
    · intro h
      by_contra h'
      apply h
      intro D hD
      by_contra hq
      exact h' ⟨_, rfl, D, hD, hq⟩
    · rintro ⟨c, rfl, D, hD, hc⟩ h
      exact hc (h D hD)
  | .typing, .definition d =>
    simp only [Spot.Holds, Spot.Fails]
    constructor
    · intro h
      by_contra h'
      apply h
      intro D hD
      by_contra hq
      obtain ⟨c, hc⟩ := (Program.not_shapeOk_iff P D).mp hq
      exact h' ⟨c, D, hD, hc⟩
    · rintro ⟨c, D, hD, hc⟩ h
      exact (Program.not_shapeOk_iff P D).mpr ⟨c, hc⟩ (h D hD)
  | .typing, .measure i =>
    simp only [Spot.Holds, Spot.Fails]
    exact Program.not_measureOk_iff P i
  | .typing, .program =>
    simp only [Spot.Holds, Spot.Fails]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hc, h⟩ => h⟩
  | .scope, .member d l =>
    simp only [Spot.Holds, Spot.Fails]
    constructor
    · intro h
      by_contra h'
      apply h
      intro D m hD hm
      by_contra hq
      obtain ⟨c, hc⟩ := (Program.not_scopeOk_iff P A d m.expr (A.member d l)).mp hq
      exact h' ⟨c, D, m, hD, hm, hc⟩
    · rintro ⟨c, D, m, hD, hm, hc⟩ h
      exact (Program.not_scopeOk_iff P A d m.expr (A.member d l)).mpr ⟨c, hc⟩ (h D m hD hm)
  | .ranking, .member d l =>
    simp only [Spot.Holds, Spot.Fails]
    constructor
    · intro h
      by_contra h'
      apply h
      intro D m hD hm
      by_contra hq
      obtain ⟨c, hc⟩ := (Program.not_ranked_iff P A d m.expr (A.member d l)).mp hq
      exact h' ⟨c, D, m, hD, hm, hc⟩
    · rintro ⟨c, D, m, hD, hm, hc⟩ h
      exact (Program.not_ranked_iff P A d m.expr (A.member d l)).mpr ⟨c, hc⟩ (h D m hD hm)
  | .typing, .member d l =>
    simp only [Spot.Holds, Spot.Fails]
    constructor
    · intro h
      by_contra h'
      apply h
      intro D m hD hm
      by_contra hq
      obtain ⟨c, hc⟩ := (Program.not_memberOk_iff P A d m).mp hq
      exact h' ⟨c, D, m, hD, hm, hc⟩
    · rintro ⟨c, D, m, hD, hm, hc⟩ h
      exact (Program.not_memberOk_iff P A d m).mpr ⟨c, hc⟩ (h D m hD hm)
  | .scope, .size d m u =>
    simp only [Spot.Holds, Spot.Fails]
    constructor
    · intro h
      by_contra h'
      apply h
      intro D t r hD ht hm hr hn
      by_contra hq
      obtain ⟨c, hc⟩ := (Program.not_scopeOk_iff P A d r.size (A.size d m u)).mp hq
      exact h' ⟨c, D, t, r, hD, ht, hm, hr, hn, hc⟩
    · rintro ⟨c, D, t, r, hD, ht, hm, hr, hn, hc⟩ h
      exact (Program.not_scopeOk_iff P A d r.size (A.size d m u)).mpr ⟨c, hc⟩ (h D t r hD ht hm hr hn)
  | .ranking, .size d m u =>
    simp only [Spot.Holds, Spot.Fails]
    constructor
    · intro h
      by_contra h'
      apply h
      intro D t r hD ht hm hr hn
      by_cases hR : Ranked P A ⟨d, []⟩ [] r.size (A.size d m u)
      · refine ⟨hR, ?_⟩
        by_contra hU
        exact h' ⟨.unitRank, D, t, r, hD, ht, hm, hr, hn, Or.inr ⟨rfl, hU⟩⟩
      · obtain ⟨c, hc⟩ := (Program.not_ranked_iff P A d r.size (A.size d m u)).mp hR
        exact absurd ⟨c, D, t, r, hD, ht, hm, hr, hn, Or.inl hc⟩ h'
    · rintro ⟨c, D, t, r, hD, ht, hm, hr, hn, hc | ⟨rfl, hU⟩⟩ h
      · exact (Program.not_ranked_iff P A d r.size (A.size d m u)).mpr ⟨c, hc⟩
          (h D t r hD ht hm hr hn).1
      · exact hU (h D t r hD ht hm hr hn).2
  | .typing, .size d m u =>
    simp only [Spot.Holds, Spot.Fails]
    constructor
    · intro h
      by_contra h'
      apply h
      intro D t r hD ht hm hr hn
      by_contra hq
      obtain ⟨c, hc⟩ := (Program.not_sizeOk_iff P A d t r).mp hq
      exact h' ⟨c, D, t, r, hD, ht, hm, hr, hn, hc⟩
    · rintro ⟨c, D, t, r, hD, ht, hm, hr, hn, hc⟩ h
      exact (Program.not_sizeOk_iff P A d t r).mpr ⟨c, hc⟩ (h D t r hD ht hm hr hn)
  | .ranking, .program | .ranking, .definition _ | .scope, .measure _ | .ranking, .measure _ =>
    simp [Spot.Holds, Spot.Fails]

end Lemma.Ir
