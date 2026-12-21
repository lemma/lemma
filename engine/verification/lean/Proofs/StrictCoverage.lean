module
public import Proofs.QueryNoCompletion
public import Proofs.FinalIsFinal

@[expose] public section

namespace Lemma.Ir

/-- An unavoidable final cause does not erase the other operands of a
strict operation. A missing operand observed in an extension is therefore
covered by the explanation inputs even if that branch cannot yield a value. -/
theorem strict_coverage {c c' : Ctx} {A : Annotations} {es : List Entry}
    {e : Entry} {os : List Outcome} {f : List Value → Option Outcome} {missing final : Source}
    (setup : Setup c A) (extended : Setup c' A) (total : TotalLaw c' es)
    (extension : Extends c c') (entry : e ∈ es)
    (run : strict os f = some e.outcome)
    (absent : OutcomesHave os missing) (present : missing.requirement = .present)
    (cause : OutcomesHave os final) (fixed : final.requirement ≠ .present) :
    missing ≠ final ∧ missing ∈ e.outcome.sources ∧ final ∈ e.outcome.sources ∧
      ∃ k, missing.keyOf = some k ∧ SourceDemand c A e.place k := by
  have kept := strict_final absent run
  exact ⟨fun eq => fixed (eq ▸ present), kept, strict_final cause run,
    source_coverage c c' A es setup extended total extension e entry missing kept present⟩

end Lemma.Ir
