import LemmaVerified.Answers
import LemmaVerified.ApproximatePower
import LemmaVerified.Approximations
import LemmaVerified.CalendarMonths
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
#print axioms Proofs.Explanation.rule_demand
#print axioms Proofs.Explanation.explanation_faithful
#print axioms Provenance.veto_source
#print axioms Provenance.missing_source
#print axioms Determinism.determinism
#print axioms Stability.stability
#print axioms Proofs.EvalAnswer.good
#print axioms Proofs.EvalAnswer.typed
#print axioms Proofs.EvalAnswer.needed
#print axioms Proofs.EvalAnswer.reached
#print axioms Proofs.EvalAnswer.named
#print axioms Proofs.EvalAnswer.explained
#print axioms Proofs.EvalAnswer.missing
#print axioms Proofs.EvalAnswer.stable
#print axioms Proofs.EvalAnswer.required
#print axioms Proofs.EvalAnswer.results_required
#print axioms Proofs.EvalAnswer.keys
#print axioms Proofs.EvalAnswer.open_required
#print axioms Proofs.EvalAnswer.results_open
#print axioms Proofs.EvalAnswer.one_family
#print axioms Proofs.EvalAnswer.range_family
#print axioms Proofs.EvalAnswer.unowned
#print axioms Proofs.EvalAnswer.owned_by
#print axioms Proofs.EvalAnswer.element_owned_by
#print axioms Proofs.EvalAnswer.place_element_owned_by
#print axioms Proofs.EvalAnswer.keep_owner
#print axioms Proofs.EvalAnswer.quantity_scales
#print axioms Proofs.EvalAnswer.magnitude_scales
#print axioms Proofs.EvalAnswer.given_scales
#print axioms Proofs.EvalAnswer.magnitude_found
