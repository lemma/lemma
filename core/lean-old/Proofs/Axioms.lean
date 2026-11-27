import Proofs.ApproximatePower
import Proofs.Approximations
import Proofs.CalendarMonths
import Proofs.Irrational
import Proofs.MeaningEntries
import Proofs.MeaningExplanations
import Proofs.MeaningKeys
import Proofs.MeaningOwners
import Proofs.MeaningReadBack
import Proofs.MeaningSoundness
import Proofs.MeaningSources
import Proofs.MeaningStability
import Proofs.MeaningTypesSteps
import Proofs.MeaningUses
import Proofs.Runs
import Proofs.Theorems
import Proofs.Trees
import Proofs.TreesAccepted
import Proofs.ValidProgram
import Proofs.Written
import Proofs.WrittenAnalysis
import Proofs.WrittenTypes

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
#print axioms Theorems.eval_needed
#print axioms Theorems.eval_reached
#print axioms Theorems.sweep_reached
#print axioms Theorems.accepted_once
#print axioms Theorems.determinism
#print axioms Theorems.swept_agree
#print axioms Theorems.veto_source
#print axioms Theorems.wait_source
#print axioms Theorems.wait_read
#print axioms Theorems.results_wait
#print axioms Theorems.swept_wait
#print axioms Theorems.rule_reads
#print axioms Theorems.explained
#print axioms Theorems.one_family
#print axioms Theorems.range_family
#print axioms Theorems.stability
#print axioms Theorems.answers_stable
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
#print axioms Meaning.veto_source
#print axioms Meaning.waits_source
#print axioms Meaning.stability
#print axioms Meaning.explained
#print axioms Proofs.analyses_mean
#print axioms Proofs.results_mean
#print axioms Proofs.whole_means
#print axioms Proofs.request_means
#print axioms Proofs.trees_run
#print axioms Meaning.bindings_typed
#print axioms Meaning.soundness
#print axioms Meaning.parameter_soundness
#print axioms Meaning.reached_typed
#print axioms Meaning.values_within
#print axioms Meaning.owners_known
#print axioms Meaning.keeps_owner
#print axioms Meaning.one_family
#print axioms Meaning.range_family
#print axioms Meaning.measures_of_type
#print axioms Meaning.intermediate_owners_known
#print axioms Meaning.entry_family
#print axioms Meaning.lookup_family
#print axioms Meaning.products_exact
#print axioms Meaning.scales_found
#print axioms Meaning.scales_exact
#print axioms Meaning.scales_read
#print axioms Meaning.scales_used
#print axioms Meaning.not_positive_source
#print axioms Meaning.given_scaled
#print axioms Meaning.sum_keeps_owner
#print axioms Meaning.declarations_agree
#print axioms Meaning.read_back
#print axioms Meaning.read_back_given
#print axioms Proofs.accepted_means
#print axioms Proofs.signature_exists
#print axioms Proofs.names_mean
#print axioms Proofs.request_types
#print axioms Proofs.meant_given
#print axioms Meaning.keys_kept
#print axioms Meaning.entries_made
#print axioms Meaning.keys_compared
#print axioms Proofs.trees_accepted
#print axioms Proofs.trees_requested
#print axioms Proofs.trees_valid
