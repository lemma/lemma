import LemmaVerified.Analysis
import LemmaVerified.Checker
import LemmaVerified.CheckerExample

/-!
The axioms of proofs 1 and 2. `cargo run -p xtask -- verified` reads this output and fails on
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

#print axioms LemmaVerified.check_spec
#print axioms LemmaVerified.typed_terms
#print axioms LemmaVerified.ranked_terms
#print axioms LemmaVerified.check_total
#print axioms LemmaVerified.check_sound
#print axioms LemmaVerified.CheckerExample.exCheck
#print axioms LemmaVerified.CheckerExample.ex_sound
