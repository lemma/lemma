import Proofs.ApproximatePower
import Proofs.Approximations
import Proofs.CalendarMonths
import Proofs.Irrational
import Proofs.MeaningChanges
import Proofs.MeaningExplanations
import Proofs.MeaningSources
import Proofs.MeaningStability
import Proofs.Runs
import Proofs.Theorems
import Proofs.Trees
import Proofs.Written
import Proofs.WrittenAnalysis

/-! The assumptions of the theorems: Lean's own axioms only. First those of the propositions of
`Specification`, then those of the arithmetic, the calendar and the approximate functions by
themselves. -/

open Lemma

#print axioms Theorems.plan_law
#print axioms Theorems.intake_law
#print axioms Theorems.eval_law
#print axioms Theorems.sweep_law
#print axioms Theorems.frames_typed
#print axioms Theorems.places_typed
#print axioms Theorems.outcomes_typed
#print axioms Theorems.values_unowned
#print axioms Theorems.values_owned_by
#print axioms Theorems.elements_owned_by
#print axioms Theorems.place_elements_owned_by
#print axioms Theorems.owner_declares
#print axioms Theorems.keep_owner
#print axioms Theorems.quantity_scales
#print axioms Theorems.magnitude_scales
#print axioms Theorems.given_scales
#print axioms Theorems.magnitude_found
#print axioms Theorems.sweep_exists
#print axioms Theorems.segment_exists
#print axioms Theorems.eval_needed
#print axioms Theorems.eval_reached
#print axioms Theorems.sweep_reached
#print axioms Theorems.determinism
#print axioms Theorems.swept_agree
#print axioms Theorems.veto_source
#print axioms Theorems.missing_source
#print axioms Theorems.missing_required
#print axioms Theorems.results_required
#print axioms Theorems.swept_required
#print axioms Theorems.rule_demand
#print axioms Theorems.explained
#print axioms Theorems.one_family
#print axioms Theorems.range_family
#print axioms Theorems.stability
#print axioms Theorems.answers_stable
#print axioms Theorems.keys
#print axioms Theorems.open_required
#print axioms Theorems.results_open
#print axioms Theorems.swept_open
#print axioms Theorems.nothing_changes
#print axioms Theorems.intake_at_instant
#print axioms Theorems.nothing_changes_between
#print axioms Theorems.results_between
#print axioms Theorems.sqrt_approximates
#print axioms Theorems.sin_approximates
#print axioms Theorems.cos_approximates
#print axioms Theorems.tan_approximates
#print axioms Theorems.asin_approximates
#print axioms Theorems.acos_approximates
#print axioms Theorems.atan_approximates
#print axioms Theorems.log_approximates
#print axioms Theorems.exp_approximates
#print axioms Theorems.power_approximates
#print axioms Theorems.keys_contain
#print axioms Theorems.keys_distinct
#print axioms Theorems.lookup_finds
#print axioms Theorems.index_holds

#print axioms Proofs.power_spec
#print axioms Calendar.shift_micros_spec
#print axioms Calendar.shift_months_spec
#print axioms Calendar.span_micros_spec
#print axioms Calendar.span_months_spec
#print axioms Calendar.calendar_year_spec
#print axioms Calendar.calendar_month_spec
#print axioms Calendar.calendar_week_spec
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
#print axioms Proofs.eval_means
#print axioms Proofs.trees_of_one
#print axioms Proofs.meaning_whole
#print axioms Proofs.number_answers
#print axioms Proofs.number_writes
#print axioms Proofs.tree_means
#print axioms Meaning.Evaluates.unique
#print axioms Meaning.sorted_spec
#print axioms Proofs.precision_faithful
#print axioms Meaning.add_exact
#print axioms Meaning.subtract_exact
#print axioms Meaning.multiply_exact
#print axioms Meaning.divide_exact
#print axioms Meaning.approximate_spec
#print axioms Meaning.approximate_decided
#print axioms Meaning.apply_entry_wellMade
#print axioms Meaning.indexOut_wellMade
#print axioms Meaning.lookupOut_value
#print axioms Meaning.Derives.evaluates
#print axioms Meaning.Derives.unique
#print axioms Meaning.Derives.keys
#print axioms Meaning.veto_source
#print axioms Meaning.missing_source
#print axioms Meaning.open_required
#print axioms Meaning.stability
#print axioms Meaning.explained
#print axioms Meaning.nothing_changes
#print axioms Proofs.analyses_mean
#print axioms Proofs.results_mean
#print axioms Proofs.whole_means
#print axioms Proofs.request_means
#print axioms Proofs.trees_run
