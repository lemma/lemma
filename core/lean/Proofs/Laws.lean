import Proofs.Intake
import Proofs.Machine
import Proofs.Planning
import Proofs.Premises

/-! The laws of `plan`, `intake` and `eval`. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification

theorem plan_law : PlanLaw := plan_law_of_check fun _ rk h => check_spec h rk

/-- What planning has settled about a plan. -/
theorem plan_accepts {p : Program} {rk : Ranking} {limits : planning.Limits} {plan : Plan}
    (h : planning.plan p rk limits = ok (.Accepted plan)) : plan.program = p ∧ plan.limits = limits ∧
      Accepts p rk limits ∧ IsLayout p plan.layout ∧ IsBound p limits.rows.val plan.bound.val := by
  rcases plan_law p rk limits with ⟨ha, plan', hp, h1, h2, h3, h4⟩ | ⟨-, rs, hr, -⟩
  · rw [h] at hp
    obtain rfl : plan = plan' := by simpa using hp
    exact ⟨h1, h2, ha, h3, h4⟩
  · rw [h] at hr
    simp at hr

theorem intake_law : IntakeLaw := by
  intro p rk limits plan request h
  obtain ⟨rfl, rfl, ha, -, -⟩ := plan_accepts h
  exact intake_law_of_premises plan (premises_of ha.premises) request

/-- What planning and intake settle. -/
theorem accepted_setting {p : Program} {rk : Ranking} {limits : Limits} {plan : Plan} {request : Request}
    (h : planning.plan p rk limits = ok (.Accepted plan))
    (hi : evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩)) :
    plan.program = p ∧ plan.limits = limits ∧ ∃ owners, Setting plan request owners := by
  obtain ⟨rfl, rfl, ha, hl, hb⟩ := plan_accepts h
  have hw : WellFormed plan.program plan.limits request := by
    rcases intake_law _ _ _ _ request h with ⟨hw, -⟩ | ⟨-, f, hf⟩
    · exact hw
    · rw [hi] at hf
      simp at hf
  obtain ⟨n, hn, -, hcap⟩ := ha.steps
  obtain ⟨hinstant, owners, h1, h2, h3, h4, h5, h6, -, h7⟩ := hw
  exact ⟨rfl, rfl, owners, ha.size, premises_of ha.premises, hl, hb,
    isBound_unique (premises_of ha.premises) hb hn ▸ hcap, hinstant, ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

theorem eval_law : EvalLaw := by
  intro p rk limits plan request h hi
  obtain ⟨rfl, -, owners, hs⟩ := accepted_setting h hi
  exact spec_imp_exists (eval_spec hs)

end Lemma.Proofs
