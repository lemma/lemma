module
public import Proofs.Reasons.TypingMeasureBase

/-! The spot of the program: `program_reasons`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem programPiece_proof : ProgramPiece := by
  intro dd P A rep hP hA dataRoom out hout
  have hin : PlanInputs dd.program dd.annotations P A :=
    ⟨rep.1, rep.2.1, rep.2.2.1, rep.2.2.2.1, hP, hA, dataRoom⟩
  have hmax := nodeLimit_room.1
  have large := nodeLimit_large
  have hroom : out.val.length < Usize.max := by
    unfold tyRoomIn at hout; omega
  obtain ⟨b, hb, hbi⟩ := Decide.programRootOk_proof dd.program dd.annotations P A hin
  unfold plan.typing_reasons.program_reasons
  rw [hb]
  simp only [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.report,
    Std.bind_assoc,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    SC.delivered_bind,SC.delivered_if,SC.delivered_value,Std.bind_pure]
  have hQ : ∀ c, TyQ P A .program c ↔ (c = .rootOutOfRange ∧ ¬ b = true) := by
    intro c
    constructor
    · rintro ⟨hf, -⟩
      obtain ⟨h1, h2⟩ := hf
      exact ⟨h1, fun h => h2 (hbi.mp h)⟩
    · rintro ⟨rfl, hn⟩
      exact ⟨⟨rfl, fun h => hn (hbi.mpr h)⟩, fun _ => trivial⟩
  have hF : ¬ TyF P A .program .rootOutOfRange := by simp [TyF, Spot.Secondary]
  obtain ⟨o, ho, hv, -⟩ := cond_push out hroom plan.reports.Spot.Program
    plan.reports.Reason.RootOutOfRange (!b)
  have hbn : (if (!b) = true then
        (do let r ← plan.typing_reasons.report plan.reports.Spot.Program
              plan.reports.Reason.RootOutOfRange false; alloc.vec.Vec.push out r)
      else ok out) = (if b = true then ok out else
        (do let r ← plan.typing_reasons.report plan.reports.Spot.Program
              plan.reports.Reason.RootOutOfRange false; alloc.vec.Vec.push out r)) := by
    cases b <;> simp
  rw [← hbn, ho]
  refine ⟨o, _, rfl, hv, ?_, ?_⟩
  · have := tyAre_cond (R := RLt (rowAt P A .typing .program)) plan.reports.Spot.Program (TyF P A .program) plan.reports.Reason.RootOutOfRange
      .rootOutOfRange trivial hF (!b) (¬ b = true) (by cases b <;> simp)
    exact this.congr (fun c => by rw [hQ c])
  · unfold tyRoomNew; split <;> simp; omega
end Lemma.Link
