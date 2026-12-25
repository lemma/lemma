module
public import Specification.Ir.QuerySplit
public import Proofs.Query.ViableCompletion
public import Proofs.VetoDemand

@[expose] public section

namespace Lemma.Ir

variable {s later : QuerySplit} {c t : Ctx} {A : Annotations} {π : Place} {k : Key}
  {observe : Outcome → Outcome} {base next : Key → Prop}

theorem QuerySplit.open_bounds (cover : s.Covers observe c A π)
    (bound : ∀ j, OpenAfter observe c A π j → base j) :
    (OpenAfter observe c A π k → s.needs base k) ∧ (s.needs base k → base k) := by
  refine ⟨fun needed => ⟨bound k needed,?_⟩,And.left⟩
  intro g member
  obtain ⟨r,es,cr,valid,law,absent,source,t,rt,success,_⟩ := needed
  obtain ⟨entries,total,_⟩ := success.2.2.2.2
  exact ⟨_,cover g member _ r t cr rt success ⟨entries,total,rfl⟩ k absent
    ⟨valid,rfl,rfl,rfl,es,law,source⟩⟩

theorem QuerySplit.required_bounds (sound : s.Unavoidable observe c A π)
    (bound : ∀ j, base j → RequiredInput (SuccessfulAfter observe c A π) j) :
    (base k → s.requires base k) ∧
    (s.requires base k → RequiredInput (SuccessfulAfter observe c A π) k) := by
  refine ⟨Or.inl,?_⟩
  rintro (required | ⟨g,member,all⟩)
  · exact bound k required
  intro w success
  obtain ⟨entries,total,_⟩ := success.2.2.2.2
  exact sound g member _ k (all _) w ⟨success,entries,total,rfl⟩

theorem QuerySplit.ordinary (setup : Setup c A)
    (cover : s.Covers id c A π) (sound : s.Unavoidable id c A π) :
    (SemanticOpen c A π k → s.needs (ViableDemand c A π) k) ∧
    (s.needs (ViableDemand c A π) k → SourceDemand c A π k) ∧
    (RequiredByForm c A π k → s.requires (RequiredByForm c A π) k) ∧
    (s.requires (RequiredByForm c A π) k → SemanticRequired c A π k) :=
  ⟨(s.open_bounds cover (fun _ h => SemanticOpen.viable setup h)).1,
    fun h => h.1.1,s.required_bounds sound (fun _ req => RequiredByForm.required req)⟩

theorem QuerySplit.inspection (setup : Setup c A)
    (cover : s.Covers Outcome.inspectVeto c A π)
    (sound : s.Unavoidable Outcome.inspectVeto c A π)
    (bound : ∀ j, base j → RequiredInput (SuccessfulAfter Outcome.inspectVeto c A π) j) :
    (OpenAfter Outcome.inspectVeto c A π k → s.needs (SourceDemand c A π) k) ∧
    (s.needs (SourceDemand c A π) k → SourceDemand c A π k) ∧
    (base k → s.requires base k) ∧
    (s.requires base k → RequiredInput (SuccessfulAfter Outcome.inspectVeto c A π) k) :=
  ⟨(s.open_bounds cover (fun _ => inspection_covered setup)).1,And.left,
    s.required_bounds sound bound⟩

/-- A resolved guard can disappear from the later set of splits only
when every remaining key still passes its earlier restriction. -/
theorem QuerySplit.shrinks
    (shrink : ∀ j, next j → base j)
    (fixed : ∀ g ∈ s.conditions, g ∉ later.conditions →
      ∀ j, next j → ∃ result, s.needed g result j)
    (compatible : ∀ g ∈ s.conditions, g ∈ later.conditions →
      ∀ result j, later.needed g result j → s.needed g result j)
    (need : later.needs next k) : s.needs base k := by
  refine ⟨shrink k need.1,?_⟩
  intro g member
  by_cases kept : g ∈ later.conditions
  · obtain ⟨result,h⟩ := need.2 g kept
    exact ⟨result,compatible g member kept result k h⟩
  · exact fixed g member kept k need.1

end Lemma.Ir
