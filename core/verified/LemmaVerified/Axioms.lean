import LemmaVerified.Analysis

/-!
The axioms of proof 1. `cargo run -p xtask -- verified` reads this output and fails on
any axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-/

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
