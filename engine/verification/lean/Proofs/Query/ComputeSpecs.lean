module

public import Proofs.Query.ComputeDefs
public import Proofs.Query.RulePick
public import Proofs.Query.RuleBody
public import Proofs.Query.RuleKey
public import Proofs.Query.RuleRows
public import Proofs.Query.RuleGiven
public import Proofs.Query.RuleElements
public import Proofs.Query.RuleNamed
public import Proofs.Query.WorldAStepRun
public import Proofs.Query.WorldProject

/-! **The contracts of the rules of `World::compute`** (`world.rs`), one statement per function that
`compute` calls, each at the place `π` of the known world of `compute` (`At`): `named_by_spec`,
`step_of_spec`, `given_rules_spec`, `element_rules_spec`, `pick_rules_spec`, `body_rules_spec`,
`key_rules_spec`, `elements_spec` and `rows_given_spec`. A rule gives `Post`: its result and what it
adds to the rep, the reads and the elements of the record, as the lists of `Record.aCompute`; or the
places it needs first; or a stop for the indices. With its result a rule says that the records it
recalled are exact (the fields of `Record.Uses`). -/
