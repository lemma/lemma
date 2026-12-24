module
public import Proofs.Plan.ReportsSpots
public import Proofs.Plan.Pl2Roots
public import Proofs.Reasons.TypingMemberDeclared
public import Proofs.Plan.MeasuresShapeLoops

/-! `about_reasons`: the clauses `aboutMissing` and `givenAboutOther` of `Program.MemberFails`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open Classical

/-- `about_reasons`. -/
theorem about_acc {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} {d mi : Usize} {dl ll : Nat} {D : Definition} {m : MemberDecl}
    {rd : ir.program.Definition} {rm : ir.program.Member} (E : MemEnv rp ra P A d mi dl ll D m rd rm)
    (sh : plan.Shared) (indexes : ReportIndexes rp ra P A sh)
    (sp : plan.reports.Spot) (out : alloc.vec.Vec plan.reports.Report)
    (hroom : out.val.length + 4 < Usize.max) :
    Spec' (SC.delivered (plan.typing_reasons.about_reasons SC.directReports rp sh sp d mi ((),out)))
      (fun out' => Acc (MemberLt P A dl ll) sp (TyF P A (.member dl ll)) out out'
        (fun c => P.MemberFails A dl m c ∧ (c = .aboutMissing ∨ c = .givenAboutOther)) 2) := by
  have hF : ∀ c : Reason, (∀ ns, c ≠ .noType ns) → c ≠ .declaredTypeMismatch →
      (false = true ↔ TyF P A (.member dl ll) c) := fun c h1 h2 =>
    ⟨fun h => absurd h (by simp), fun h => absurd h (tyf_member_not h1 h2)⟩
  unfold plan.typing_reasons.about_reasons
  rw [E.idx_def]
  simp only [Std.bind_ok]
  rw [E.idx_mem]
  simp only [Std.bind_ok]
  obtain ⟨o, ho, hoi⟩ := Lemma.Proofs.spec_imp_exists (PremFindMember_spec rd rm.about)
  rw [declaration_lookup_eq indexes.members d rm.about E.hrd, ho]
  simp only [Std.bind_ok]
  have hFM := PremFindMember_lean E.hdr rm.about m.about E.hmr.2.2.1.1
  have hmiss : (core.option.Option.is_none o) = true ↔ P.MemberFails A dl m .aboutMissing := by
    show _ ↔ ¬ ∃ D', P.definitions[dl]? = some D' ∧ (D'.member m.about).isSome
    have : (core.option.Option.is_none o) = true ↔ ¬ o.isSome = true := by
      cases o <;> simp [core.option.Option.is_none]
    rw [this, hoi, hFM]
    constructor
    · intro h ⟨D', hD', h'⟩
      rw [E.hD] at hD'; cases hD'; exact h h'
    · intro h h'; exact h ⟨D, E.hD, h'⟩
  simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
    Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    SC.delivered_bind,SC.delivered_if,SC.delivered_value,Std.bind_pure]
  rw [SC.report_then]
  refine Spec'.bind (Acc.push_if (n := 0) (Acc.refl (R := MemberLt P A dl ll) sp (TyF P A (.member dl ll)) out) _ _ hmiss
    plan.reports.Reason.AboutMissing .aboutMissing trivial false (hF _ (by simp) (by simp))
    (by simp) (by omega)) ?_
  intro out1 hacc1
  obtain ⟨n0, hn0⟩ := Lemma.Link.ExprRep.node E.hmr.2.2.2.1
  have hgv : (∃ u f, n0 = ir.program.Node.Given u f) ↔ m.expr.IsGiven := by
    rw [← PremGiven_of_rep E.hmr.2.2.2.1]
    constructor
    · rintro ⟨u, f, rfl⟩; exact ⟨u, f, hn0⟩
    · rintro ⟨u, f, h1⟩; rw [hn0] at h1; exact ⟨u, f, Option.some.inj h1⟩
  obtain ⟨b1, hb1, hb1i⟩ := Lemma.Proofs.spec_imp_exists (PremIsGiven_spec rp rm.expr n0 hn0)
  rw [hb1]
  simp only [Std.bind_ok]
  have hl1 := hacc1.length
  have hfin : ∀ out', Acc (MemberLt P A dl ll) sp (TyF P A (.member dl ll)) out out'
      (fun c => (False ∨ (c = .aboutMissing ∧ P.MemberFails A dl m .aboutMissing)) ∨
        (c = .givenAboutOther ∧ P.MemberFails A dl m .givenAboutOther)) 2 →
      Acc (MemberLt P A dl ll) sp (TyF P A (.member dl ll)) out out'
        (fun c => P.MemberFails A dl m c ∧ (c = .aboutMissing ∨ c = .givenAboutOther)) 2 := by
    intro out' h
    refine h.congr (fun c => ?_)
    constructor
    · rintro ((h | ⟨rfl, h⟩) | ⟨rfl, h⟩)
      · exact h.elim
      · exact ⟨h, Or.inl rfl⟩
      · exact ⟨h, Or.inr rfl⟩
    · rintro ⟨h, (rfl | rfl)⟩
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
      · exact Or.inr ⟨rfl, h⟩
  by_cases hb : b1 = true
  · simp only [hb, ↓reduceIte]
    have hg : m.expr.IsGiven := hgv.mp (hb1i.mp hb)
    have hbne : (rm.about != rm.label) = true ↔ P.MemberFails A dl m .givenAboutOther := by
      show _ ↔ m.expr.IsGiven ∧ m.about ≠ m.label
      rw [Meas.usize_bne, E.hmr.2.2.1.1, E.hmr.1.1]
      exact ⟨fun h => ⟨hg, h⟩, fun h => h.2⟩
    refine Spec'.mono (Acc.push_if (n := 1) hacc1 _ _ hbne plan.reports.Reason.GivenAboutOther
      .givenAboutOther trivial false (hF _ (by simp) (by simp)) ?_ ?_) (fun o' h => hfin o' ?_)
    · rintro c (h | ⟨rfl, -⟩)
      · exact h.elim
      · exact RLt.clause (by simp [Reason.slot])
    · omega
    · exact (h.congr (fun c => Iff.rfl)).mono (by omega)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine Spec'.of_ok (hfin out1 ?_)
    refine (hacc1.congr (fun c => ?_)).mono (by omega)
    constructor
    · rintro (h | ⟨rfl, h⟩)
      · exact h.elim
      · exact Or.inl (Or.inr ⟨rfl, h⟩)
    · rintro ((h | ⟨rfl, h⟩) | ⟨rfl, ⟨hg, -⟩⟩)
      · exact h.elim
      · exact Or.inr ⟨rfl, h⟩
      · exact absurd (hb1i.mpr (hgv.mpr hg)) hb

end Lemma.Link
