import LemmaVerified.Answers
import LemmaVerified.ApproximatePower
import LemmaVerified.Approximations
import LemmaVerified.CalendarMonths
import LemmaVerified.ChangePoints
import LemmaVerified.Constancy
import LemmaVerified.Determinism
import LemmaVerified.Explanation
import LemmaVerified.Irrational
import LemmaVerified.Laws
import LemmaVerified.Needed
import LemmaVerified.OpenKeys
import LemmaVerified.Owners
import LemmaVerified.Provenance
import LemmaVerified.Required
import LemmaVerified.SweepLaw

/-! The assumptions of the theorems: Lean's own axioms only. -/

open Lemma

#print axioms Proofs.plan_law
#print axioms Proofs.intake_law
#print axioms Proofs.eval_law
#print axioms Proofs.sweep_law
#print axioms Proofs.sweep_exists
#print axioms Proofs.segment_exists
#print axioms Proofs.eval_answer
#print axioms Proofs.sweep_answers
#print axioms Proofs.segment_answers
#print axioms Proofs.power_spec
#print axioms Proofs.Calendar.shift_micros_spec
#print axioms Proofs.Calendar.shift_months_spec
#print axioms Proofs.Calendar.span_micros_spec
#print axioms Proofs.Calendar.span_months_spec
#print axioms Proofs.Calendar.calendar_year_spec
#print axioms Proofs.Calendar.calendar_month_spec
#print axioms Proofs.Calendar.calendar_week_spec
#print axioms Proofs.irrational_exp_rat
#print axioms Proofs.irrational_log_rat
#print axioms Proofs.irrational_sin_rat
#print axioms Proofs.irrational_cos_rat
#print axioms Proofs.irrational_tan_rat
#print axioms Proofs.irrational_arcsin_rat
#print axioms Proofs.irrational_arccos_rat
#print axioms Proofs.irrational_arctan_rat
#print axioms Proofs.irrational_rpow_rat_iff
#print axioms Proofs.Approximate.sqrt_spec
#print axioms Proofs.Approximate.exp_spec
#print axioms Proofs.Approximate.log_spec
#print axioms Proofs.Approximate.sin_spec
#print axioms Proofs.Approximate.cos_spec
#print axioms Proofs.Approximate.tan_spec
#print axioms Proofs.Approximate.asin_spec
#print axioms Proofs.Approximate.acos_spec
#print axioms Proofs.Approximate.atan_spec
#print axioms Proofs.Approximate.power_spec
#print axioms Proofs.sqrt_approximates
#print axioms Proofs.sin_approximates
#print axioms Proofs.cos_approximates
#print axioms Proofs.tan_approximates
#print axioms Proofs.asin_approximates
#print axioms Proofs.acos_approximates
#print axioms Proofs.atan_approximates
#print axioms Proofs.log_approximates
#print axioms Proofs.exp_approximates
#print axioms Proofs.power_approximates
#print axioms Proofs.Constancy.nothing_changes
#print axioms Proofs.swept_agree
#print axioms Proofs.intake_atInstant
#print axioms Proofs.nothing_changes_between
#print axioms Proofs.results_between
#print axioms Proofs.Explanation.rule_demand
#print axioms Proofs.Explanation.explanation_faithful
#print axioms Provenance.veto_source
#print axioms Provenance.missing_source
#print axioms Determinism.determinism
#print axioms Stability.stability
#print axioms Proofs.AnswerOf.frames_typed
#print axioms Proofs.AnswerOf.place_valid
#print axioms Proofs.AnswerOf.good
#print axioms Proofs.AnswerOf.typed
#print axioms Proofs.eval_needed
#print axioms Proofs.eval_reached
#print axioms Proofs.sweep_reached
#print axioms Proofs.AnswerOf.named
#print axioms Proofs.AnswerOf.explained
#print axioms Proofs.AnswerOf.missing
#print axioms Proofs.AnswerOf.stable
#print axioms Proofs.AnswerOf.required
#print axioms Proofs.AnswerOf.results_required
#print axioms Proofs.AnswerOf.swept_required
#print axioms Proofs.AnswerOf.keys
#print axioms Proofs.AnswerOf.open_required
#print axioms Proofs.AnswerOf.results_open
#print axioms Proofs.AnswerOf.swept_open
#print axioms Proofs.AnswerOf.one_family
#print axioms Proofs.AnswerOf.range_family
#print axioms Proofs.AnswerOf.unowned
#print axioms Proofs.AnswerOf.owned_by
#print axioms Proofs.AnswerOf.element_owned_by
#print axioms Proofs.AnswerOf.place_element_owned_by
#print axioms Proofs.AnswerOf.owner_declares
#print axioms Proofs.AnswerOf.keep_owner
#print axioms Proofs.AnswerOf.quantity_scales
#print axioms Proofs.AnswerOf.magnitude_scales
#print axioms Proofs.AnswerOf.given_scales
#print axioms Proofs.AnswerOf.magnitude_found
