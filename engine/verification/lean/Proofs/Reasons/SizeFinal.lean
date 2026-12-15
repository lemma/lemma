module
public import Proofs.Reasons.SizeAre
public import Proofs.Reasons.SizeCap

/-! From the reasons that the reports stand for to the statement of `Decide.reasonsSize` and
`Decide.reasonsSteps`: the reports of `Reports P A L` of the kind at the spot of the program. -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link

open Lemma.Ir

theorem reports_final (P : Program) (A : Annotations) (L : Limits) (kr : plan.reports.Rejection)
    (new : List plan.reports.Report) (Q : Reason → Prop) (h : ReasonsAre kr new Q)
    (hQ : ∀ c, Q c ↔ Spot.Fails P A L (rejectionIr kr) .program c ∧
      (c.InExpression → ¬ P.TooManyOccurrences A) ∧
      (c.WalksExpression → Spot.RootFits P A .program))
    (hsec : ∀ c, ¬ Spot.Secondary P A L (rejectionIr kr) .program c) :
    (∀ r ∈ new, ∃ y ∈ Reports P A L, y.kind = rejectionIr kr ∧ y.spot = .program ∧ ReportRep r y) ∧
    (∀ y ∈ Reports P A L, y.kind = rejectionIr kr → y.spot = .program →
      ∃ r ∈ new, ReportRep r y) ∧
    new.Pairwise (fun r r' => ∀ y, ReportRep r y → ¬ ReportRep r' y) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hmem : ∀ r ∈ new, ∃ y ∈ Reports P A L, y.kind = rejectionIr kr ∧ y.spot = .program ∧
      ReportRep r y := by
    intro r hr
    obtain ⟨hs, hk, hsc, c, hQc, hrep⟩ := h1 r hr
    obtain ⟨hf, hfi, hfw⟩ := (hQ c).mp hQc
    refine ⟨⟨.program, rejectionIr kr, c, false⟩, ⟨hf, hfi, hfw, ?_⟩, rfl, rfl, ?_⟩
    · simp only [Bool.false_eq_true, false_iff]
      exact hsec c
    · refine ⟨?_, by rw [hk], hrep, hsc⟩
      rw [hs]
      trivial
  have hall : ∀ y ∈ Reports P A L, y.kind = rejectionIr kr → y.spot = .program →
      ∃ r ∈ new, ReportRep r y := by
    intro y hy hyk hys
    obtain ⟨hf, hfi, hfw, hyc⟩ := hy
    rw [hyk, hys] at hf
    have hq : Q y.reason := (hQ _).mpr ⟨hf, hfi, by rw [hys] at hfw; exact hfw⟩
    obtain ⟨r, hr, hrep⟩ := h2 _ hq
    obtain ⟨hs, hk, hsc, -⟩ := h1 r hr
    have hy2 : y.secondary = false := by
      by_contra hne
      have : y.secondary = true := by simpa using hne
      rw [hyk, hys] at hyc
      exact hsec _ (hyc.mp this)
    refine ⟨r, hr, ?_, by rw [hk, hyk], hrep, by rw [hsc, hy2]⟩
    rw [hs, hys]
    trivial
  have hpw : new.Pairwise (fun r r' => ∀ y, ReportRep r y → ¬ ReportRep r' y) := by
    refine List.Pairwise.imp_of_mem (fun {r r'} hr hr' hrr' y hry hry' => ?_) h3
    exact hrr' y.reason hry.2.2.1 hry'.2.2.1
  exact ⟨hmem, hall, hpw⟩

/-- The vector has room for the reasons that are reported, when it has for the reports. -/
theorem cap_of_room (P : Program) (A : Annotations) (L : Limits) (kr : plan.reports.Rejection)
    (Q : Reason → Prop)
    (hQ : ∀ c, Q c ↔ Spot.Fails P A L (rejectionIr kr) .program c ∧
      (c.InExpression → ¬ P.TooManyOccurrences A) ∧
      (c.WalksExpression → Spot.RootFits P A .program))
    (hsec : ∀ c, ¬ Spot.Secondary P A L (rejectionIr kr) .program c) (base : Nat)
    (hroom : ∀ ys : List Report, ys.Nodup →
      (∀ y ∈ ys, y ∈ Reports P A L ∧ y.kind = rejectionIr kr ∧ y.spot = .program) →
      base + ys.length ≤ Usize.max) : Cap base Q := by
  intro cs hnd hq
  have h := hroom (cs.map fun c => ⟨.program, rejectionIr kr, c, false⟩) ?_ ?_
  · simpa using h
  · refine List.Nodup.map (fun a b hab => ?_) hnd
    simpa using hab
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hf, hfi, hfw⟩ := (hQ c).mp (hq c hc)
    refine ⟨⟨hf, hfi, hfw, ?_⟩, rfl, rfl⟩
    simp only [Bool.false_eq_true, false_iff]
    exact hsec c

end Lemma.Link
