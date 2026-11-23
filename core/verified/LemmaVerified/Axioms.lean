import LemmaVerified.Analysis
import LemmaVerified.Checker
import LemmaVerified.CheckerOg
import LemmaVerified.CheckerExample
import LemmaCore

/-!
The axioms of the model's theorems and of proofs 1 and 2 (with the origin theorems). `cargo run -p xtask -- verified` reads this output and fails on
any axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms LemmaCore.type_soundness
#print axioms LemmaCore.evaluate_sound
#print axioms LemmaCore.termination
#print axioms LemmaCore.evaluate_terminates
#print axioms LemmaCore.veto_provenance
#print axioms LemmaCore.evaluate_provenance
#print axioms LemmaCore.dimension_soundness
#print axioms LemmaCore.range_dimension_soundness
#print axioms LemmaCore.fold_dimension_soundness
#print axioms LemmaCore.empty_sum_fallback
#print axioms LemmaCore.Examples.box_fallback
#print axioms LemmaCore.range_ordered
#print axioms LemmaCore.reqMRangeA_ordered
#print axioms LemmaCore.origin_soundness
#print axioms LemmaCore.origin_root
#print axioms LemmaCore.origin_self
#print axioms LemmaCore.origin_dot
#print axioms LemmaCore.origin_several
#print axioms LemmaCore.origin_term
#print axioms LemmaCore.origin_soundness_range
#print axioms LemmaCore.keep_owner
#print axioms LemmaCore.keep_owner_term
#print axioms LemmaCore.keep_owner_self
#print axioms LemmaCore.og_span
#print axioms LemmaCore.loose_literal_unit
#print axioms LemmaCore.loose_fold_literal_unit
#print axioms LemmaCore.shop_ranked
#print axioms LemmaCore.shop_origins
#print axioms LemmaCore.shop_price_owner
#print axioms LemmaCore.global_inst
#print axioms LemmaCore.global_origins
#print axioms LemmaCore.kept_sum_self
#print axioms LemmaCore.kept_not_several
#print axioms LemmaCore.loose_origins
#print axioms LemmaCore.loose_several
#print axioms LemmaCore.loose_kept_not_several
#print axioms LemmaCore.loose_join
#print axioms LemmaCore.veto_read
#print axioms LemmaCore.veto_arg
#print axioms LemmaCore.veto_project
#print axioms LemmaCore.loose_impOT_static
#print axioms LemmaCore.loose_impOT_dynamic
#print axioms LemmaCore.Examples.shop_total_literal
#print axioms LemmaCore.stability
#print axioms LemmaCore.intake
#print axioms LemmaCore.ask_sub_opn
#print axioms LemmaVerified.mk_eq
#print axioms LemmaVerified.strict_open_eq
#print axioms LemmaVerified.strict_ask_eq
#print axioms LemmaVerified.all_dflt_eq
#print axioms LemmaVerified.strict_outcomes_eq
#print axioms LemmaVerified.strict_refines
#print axioms LemmaVerified.strict_eq_parts
#print axioms LemmaVerified.strict_apply
#print axioms LemmaVerified.dependent_refines
#print axioms LemmaVerified.junction_refines
#print axioms LemmaVerified.choose_a_refines
#print axioms LemmaVerified.is_veto_a_refines
#print axioms LemmaVerified.no_match_eq
#print axioms LemmaVerified.find_a_refines

#print axioms LemmaVerified.check_spec
#print axioms LemmaVerified.typed_terms
#print axioms LemmaVerified.zeroLit_abs
#print axioms LemmaVerified.ranked_terms
#print axioms LemmaVerified.check_total
#print axioms LemmaVerified.check_sound
#print axioms LemmaVerified.origins_of_spec
#print axioms LemmaVerified.og_terms
#print axioms LemmaVerified.check_origins
#print axioms LemmaVerified.check_keep_operands
#print axioms LemmaVerified.CheckerExample.exCheck
#print axioms LemmaVerified.CheckerExample.ex_sound
#print axioms LemmaVerified.CheckerExample.ex_origins
#print axioms LemmaVerified.CheckerExample.ex_root_owner
