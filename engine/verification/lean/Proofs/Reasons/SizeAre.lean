module
public import Specification.Link.Plan

/-! The reports of one kind at the spot of the program, none secondary, by their reasons: the shape
of the specification of each loop of `size_reasons` and `steps_reasons`, and how it composes. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link

open Lemma.Ir

/-- The reports `new` are of the kind `k` at the spot of the program, none is secondary, and their
reasons are exactly those that stand for a reason that `Q` holds of, each once. -/
def ReasonsAre (k : plan.reports.Rejection) (new : List plan.reports.Report) (Q : Reason → Prop) :
    Prop :=
  (∀ r ∈ new, r.spot = plan.reports.Spot.Program ∧ r.rejection = k ∧ r.secondary = false ∧
    ∃ c, Q c ∧ ReasonRep r.reason c) ∧
  (∀ c, Q c → ∃ r ∈ new, ReasonRep r.reason c) ∧
  new.Pairwise (fun r r' => ∀ c, ReasonRep r.reason c → ¬ ReasonRep r'.reason c)

theorem ReasonsAre.nil (k : plan.reports.Rejection) : ReasonsAre k [] (fun _ => False) :=
  ⟨by simp, by simp, List.Pairwise.nil⟩

theorem ReasonsAre.single (k : plan.reports.Rejection) (r : plan.reports.Report) (c : Reason)
    (hs : r.spot = plan.reports.Spot.Program) (hk : r.rejection = k) (hsec : r.secondary = false)
    (hc : ReasonRep r.reason c) : ReasonsAre k [r] (fun c' => c' = c) := by
  refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
  · intro r' hr'
    obtain rfl := List.mem_singleton.mp hr'
    exact ⟨hs, hk, hsec, c, rfl, hc⟩
  · rintro c' rfl
    exact ⟨r, by simp, hc⟩

theorem ReasonsAre.congr {k : plan.reports.Rejection} {new : List plan.reports.Report}
    {Q Q' : Reason → Prop} (h : ReasonsAre k new Q) (hQ : ∀ c, Q c ↔ Q' c) :
    ReasonsAre k new Q' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr => ?_, fun c hc => h2 c ((hQ c).mpr hc), h3⟩
  obtain ⟨a, b, c, d, hd, hrep⟩ := h1 r hr
  exact ⟨a, b, c, d, (hQ d).mp hd, hrep⟩

theorem ReasonsAre.append {k : plan.reports.Rejection} {n₁ n₂ : List plan.reports.Report}
    {Q₁ Q₂ : Reason → Prop} (h₁ : ReasonsAre k n₁ Q₁) (h₂ : ReasonsAre k n₂ Q₂)
    (hd : ∀ c, Q₁ c → Q₂ c → False) : ReasonsAre k (n₁ ++ n₂) (fun c => Q₁ c ∨ Q₂ c) := by
  obtain ⟨a1, b1, c1⟩ := h₁
  obtain ⟨a2, b2, c2⟩ := h₂
  refine ⟨fun r hr => ?_, fun c hc => ?_, ?_⟩
  · rcases List.mem_append.mp hr with h | h
    · obtain ⟨s, kk, sc, d, hd', hrep⟩ := a1 r h
      exact ⟨s, kk, sc, d, Or.inl hd', hrep⟩
    · obtain ⟨s, kk, sc, d, hd', hrep⟩ := a2 r h
      exact ⟨s, kk, sc, d, Or.inr hd', hrep⟩
  · rcases hc with h | h
    · obtain ⟨r, hr, hrep⟩ := b1 c h
      exact ⟨r, List.mem_append.mpr (Or.inl hr), hrep⟩
    · obtain ⟨r, hr, hrep⟩ := b2 c h
      exact ⟨r, List.mem_append.mpr (Or.inr hr), hrep⟩
  · rw [List.pairwise_append]
    refine ⟨c1, c2, fun r hr r' hr' c hrc hrc' => ?_⟩
    obtain ⟨-, -, -, d, hd1, hrep⟩ := a1 r hr
    obtain ⟨-, -, -, d', hd2, hrep'⟩ := a2 r' hr'
    have e1 := ReasonRep.unique hrep hrc
    have e2 := ReasonRep.unique hrep' hrc'
    exact hd d hd1 (by rw [e1, ← e2]; exact hd2) |>.elim

/-- The reports of Rust stand for a report of the Lean exactly when `new` stand for the reasons. -/
theorem ReportRep.of_reasonRep {r : plan.reports.Report} {c : Reason}
    (hs : r.spot = plan.reports.Spot.Program) (hk : rejectionIr r.rejection = k)
    (hsec : r.secondary = false) (hc : ReasonRep r.reason c) :
    ReportRep r ⟨.program, k, c, false⟩ := by
  refine ⟨?_, hk, hc, hsec⟩
  rw [hs]
  trivial

end Lemma.Link
