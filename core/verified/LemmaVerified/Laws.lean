import LemmaVerified.Bounding
import LemmaVerified.Intake
import LemmaVerified.Machine
import LemmaVerified.Premises

/-! The laws of `plan`, `intake` and `eval`. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open programs planning Rules

theorem plan_law : PlanLaw := plan_law_of_check fun _ h => check_spec h

/-- What planning has settled about a plan. -/
theorem plan_accepts {p : Program} {limits : planning.Limits} {plan : Plan}
    (h : planning.plan p limits = ok (.Accepted plan)) : plan.program = p ∧ Accepts p limits ∧
      IsLayout p plan.layout ∧ IsBound p plan.bound.val := by
  rcases plan_law p limits with ⟨ha, plan', hp, h1, -, h2, h3⟩ | ⟨-, rs, hr, -⟩
  · rw [h] at hp
    obtain rfl : plan = plan' := by simpa using hp
    exact ⟨h1, ha, h2, h3⟩
  · rw [h] at hr
    simp at hr

theorem intake_law : IntakeLaw := by
  intro p limits plan request h
  obtain ⟨rfl, ha, -, -⟩ := plan_accepts h
  exact intake_law_of_premises plan ha.premises request

theorem eval_law : EvalLaw := by
  intro p limits plan request h hi
  obtain ⟨rfl, ha, hl, hb⟩ := plan_accepts h
  have hw : WellFormed plan.program request := by
    rcases intake_law _ _ _ request h with ⟨hw, -⟩ | ⟨-, f, hf⟩
    · exact hw
    · rw [hi] at hf
      simp at hf
  obtain ⟨n, hn, -, hcap⟩ := ha.steps
  obtain ⟨owners, h1, h2, h3, h4, h5, -, -⟩ := hw
  have hs : Setting plan request owners :=
    ⟨ha.size, ha.premises, hl, hb, isBound_unique hb hn ▸ hcap, h1, h2, h3, h4,
      fun n k c owner hc ho => (h5 n k c owner hc ho).2.2⟩
  exact spec_imp_exists (eval_spec hs)

end Lemma.Proofs
