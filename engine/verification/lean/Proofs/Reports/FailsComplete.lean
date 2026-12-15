module

public import Proofs.Reports.FailsCompleteScope
public import Proofs.Reports.FailsCompleteTyping
public import Proofs.Reports.FailsCompleteSize
public import Proofs.Reports.FailsCompleteRank

/-! `FailsComplete` (`Specification/Ir/Reports.lean`): a premise of a kind does not hold at a spot
exactly when some cause holds there. By cases on the kind and the spot, as `Spot.Holds` and
`Spot.Fails` are. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem failsComplete : FailsComplete := by
  intro P A L k s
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
  | .size, .program =>
    simp only [Spot.Holds, Spot.Fails]
    exact not_not.trans (tooLarge_iff P A)
  | .steps, .program =>
    simp only [Spot.Holds, Spot.Fails]
    constructor
    · intro h
      by_cases h1 : P.bound A L.rows ≤ L.steps
      · by_cases h2 : P.bound A L.rows ≤ longest
        · by_cases h3 : RankedProgram P A → P.queryRoom A L.rows ≤ Room.roomCap
          · have h4 : ¬ P.HnfRoom A := fun h4 => h ⟨h1, h2, h3, h4⟩
            simp only [Program.HnfRoom, not_forall] at h4
            obtain ⟨d, l, D, m, dim, hD, hm, hdim, hr⟩ := h4
            exact ⟨.unitSpanTooLarge d l,
              Or.inr (Or.inr (Or.inr ⟨d, l, D, m, dim, rfl, hD, hm, hdim, hr⟩))⟩
          · obtain ⟨hr, h3⟩ := not_imp.mp h3
            exact ⟨.roomAboveLimit, Or.inr (Or.inr (Or.inl ⟨rfl, hr, h3⟩))⟩
        · exact ⟨.boundAboveLongest, Or.inr (Or.inl ⟨rfl, h2⟩)⟩
      · exact ⟨.boundAboveSteps, Or.inl ⟨rfl, h1⟩⟩
    · rintro ⟨c, ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, hk, h3⟩ | ⟨d, l, D, m, dim, rfl, hD, hm, hdim, hr⟩⟩ h
      · exact h1 h.1
      · exact h2 h.2.1
      · exact h3 (h.2.2.1 hk)
      · exact hr (h.2.2.2 d l D m dim hD hm hdim)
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
  | .lengths, .member d l =>
    simp only [Spot.Holds, Spot.Fails]
    constructor
    · intro h
      by_contra h'
      apply h
      intro D m hD hm
      by_cases hL : Long P A L.rows d (P.framesOf A L.rows d) false [] m.expr (A.member d l)
      · refine ⟨hL, ?_⟩
        by_contra hT
        exact h' ⟨.total, D, m, hD, hm, Or.inr ⟨rfl, hT⟩⟩
      · obtain ⟨ns, hns⟩ := Long.failsAt_exists hL
        exact absurd ⟨.length ns, D, m, hD, hm, Or.inl ⟨ns, rfl, hns⟩⟩ h'
    · rintro ⟨c, D, m, hD, hm, ⟨ns, rfl, hns⟩ | ⟨rfl, hT⟩⟩ h
      · exact hns.1 (h D m hD hm).1
      · exact hT (h D m hD hm).2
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
  | .lengths, .size d m u =>
    simp only [Spot.Holds, Spot.Fails]
    constructor
    · intro h
      by_contra h'
      apply h
      intro D t r hD ht hm hr hn
      by_contra hq
      obtain ⟨ns, hns⟩ := Long.failsAt_exists hq
      exact h' ⟨.length ns, D, t, r, hD, ht, hm, hr, hn, ns, rfl, hns⟩
    · rintro ⟨c, D, t, r, hD, ht, hm, hr, hn, ns, rfl, hns⟩ h
      exact hns.1 (h D t r hD ht hm hr hn)
  | .ranking, .program | .lengths, .program | .size, .definition _ | .ranking, .definition _
  | .lengths, .definition _ | .steps, .definition _ | .scope, .measure _ | .ranking, .measure _
  | .size, .measure _ | .lengths, .measure _ | .steps, .measure _ | .size, .member _ _
  | .steps, .member _ _ | .size, .size _ _ _ | .steps, .size _ _ _ =>
    simp [Spot.Holds, Spot.Fails]

end Lemma.Ir
