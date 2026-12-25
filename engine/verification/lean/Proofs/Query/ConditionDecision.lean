module
public import Proofs.Query.ConditionPaths

@[expose] public section

namespace Lemma.Link.QueryContract

open Lemma.Ir Lemma.Ir.PatternWitness.Work

/-- Each row comes from the pending closure of that particular place.
The storage of a later call need not equal that of an earlier one. -/
def PendingKeys (c : Ctx) (es : List Entry) (π : Place) (keys : List Key) : Prop :=
  ∃ ctx heap1 memo place heap ps cl,
    QueryInputs ctx heap1 c memo es place π ∧
    ClosedRep c ctx.request.values.val heap ps .Pending π cl ∧ SourceKeys heap cl keys

variable [DecidableEq Place] {c : Ctx} {es : List Entry}
  {answers : Place → RequiredKeys} {sources : Place → List Key} {π : Place}

/-- These columns come from the accepting solve before any restricted
pass. Reusing the final public answers would run the refinement twice. -/
theorem conditional_calls (setup : Setup c c.ann) (law : TotalLaw c es)
    (seeds : ∀ k y, HasEntry es y → ((answers y).test k = true ↔ ReportedRequired c c.ann y k))
    (rows : ∀ y, HasEntry es y → PendingKeys c es y (sources y))
    (entry : HasEntry es π) (guards : List Place) :
    (∀ p, select (summary c.prog es sources answers) c.prog (es.map Entry.place)
        guards π p = true ↔ PathActive c c.ann π {g | g ∈ guards} p) ∧
    (∀ k, mandatory c.prog es (fun y => (answers y).test k) π guards = true ↔
      RefinedRequired c c.ann π {g | g ∈ guards} k) := by
  have patterns : ∀ y, HasEntry es y → ∀ k, SourceDemand c c.ann y k ↔
      ∃ p ∈ sources y, Key.Matches p k := by
    intro y inside
    obtain ⟨_,_,_,_,_,_,_,hin,cl,rep⟩ := rows y inside
    exact rep.patterns hin cl
  have correct := summary_correct setup law patterns (seeds []) (π :: guards)
  exact ⟨fun _ => select_spec correct law entry,fun k =>
    mandatory_spec setup law (seeds k) entry⟩

end Lemma.Link.QueryContract
