module
public import Proofs.Veto.ScalarRestrictionInspection

@[expose] public section

namespace Lemma.Ir.ScalarRestriction

variable {query : Query} {c t : Ctx} {A : Annotations} {π : Place} {k : Key}
  {es : List Entry} {e : Entry} {s : Source}

/-- Applications of the restriction preserve each original analysis
separately. No agreement hypothesis on an intersection is required. -/
theorem wide_restricted : Laws (restrict WideDemand) := wide.restricted

theorem paths_restricted (guards : Set Place) :
    Laws (restrict (fun w B ρ => PathDemand w B ρ guards)) := (paths guards).restricted

/-- Fallback overrides belong in the least admissible predecessor.
Relevance requires coverage there, while explanations have their own
larger bound that does not lose sources at blocked places. -/
theorem Laws.at_base (laws : Laws query) (setup : Setup c A) :
    (SemanticOpen c A π k → query (EmptyQuery.base c) A π k) ∧
    (query c A π k → query (EmptyQuery.base c) A π k) ∧
    (SourceDemand c A π k → SourceDemand (EmptyQuery.base c) A π k) := by
  have shrink := laws.shrinks (π := π) (k := k) (EmptyQuery.base_setup setup) setup
    (EmptyQuery.extends_base setup)
  exact ⟨fun h => shrink (laws.cover setup h),shrink,(EmptyQuery.all_requests setup π k).1⟩

theorem Laws.at_empty (laws : Laws query) (setup : Setup c A) (widens : Widens c.empty c) :
    (SemanticOpen c A π k → query c.empty A π k) ∧
    (query c A π k → query c.empty A π k) ∧
    (SourceDemand c A π k → SourceDemand c.empty A π k) := by
  have bounds := laws.at_base (π := π) (k := k) setup
  rwa [(EmptyQuery.base_empty_iff setup).mpr widens] at bounds

/-- A missing mandatory input with a present source cannot be pruned
as long as some extension succeeds. Without the success witness the
zero-divisor case would contradict this conclusion. -/
theorem Laws.mandatory (laws : Laws query) (required : SemanticRequired c A e.place k)
    (setup : Setup c A) (law : TotalLaw c es) (entry : e ∈ es) (absent : c.req k = none)
    (source : s ∈ e.outcome.sources) (present : s.requirement = .present)
    (key : s.keyOf = some k) (ext : Extends c t) (success : SuccessfulInput c A e.place t) :
    query c A e.place k :=
  laws.cover setup (required.needed setup law entry absent source present key ext success)

end Lemma.Ir.ScalarRestriction
