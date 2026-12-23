module
public import Proofs.Query.ViableIrrelevance
public import Proofs.QueryEmpty

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π : Place} {k : Key}
  {e f : Entry} {es ts : List Entry}

/-- A supplied key stays supplied. An unsupplied fallback cannot become
supplied in an extension. -/
theorem Known.fixed (ext : Extends c t) (known : Known c A π k) :
    t.req k = c.req k := by
  cases h : c.req k with
  | some v => exact ext.2.2.2.1 k v h
  | none =>
    by_contra changed
    exact EmptyQuery.disjoint (ext.2.2.2.2 k h changed) (known.2.resolve_left (not_not.mpr h))

theorem Known.earlier (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (known : Known t A π k) :
    Known c A π k ∨ (Reach c A π k ∧ ¬ c.HasValue k ∧ t.req k ≠ none) := by
  have reached := QueryTheorems.reach_shrinks setup valid ext π k
    ((EmptyQuery.hasValue_rowsSited valid known.2).congr
      (Ctx.evidence_eq ext.1 ext.2.2.1)) known.1
  by_cases value : c.HasValue k
  · exact .inl ⟨reached,value⟩
  refine .inr ⟨reached,value,known.2.resolve_right ?_⟩
  rw [Ctx.evidence_eq ext.1 ext.2.2.1,ext.1]
  exact fun fallback => value (.inr fallback)

theorem ViableDemand.shrinking (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (later : ViableDemand t A π k ∨ Known t A π k) :
    ViableDemand c A π k ∨ Known c A π k ∨
      (Reach c A π k ∧ ¬ c.HasValue k ∧ t.req k ≠ none) := by
  rcases later with need | known
  · exact .inl (need.shrinks setup valid ext)
  · exact .inr (known.earlier setup valid ext)

/-- An empty query fixes the value across extensions, including its
absence when the outcome still mentions a missing input. -/
theorem ViableDemand.fixed (setup : Setup c A) (valid : Setup t A)
    (law : TotalLaw c es) (total : TotalLaw t ts) (ext : Extends c t)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (empty : ∀ j, ¬ ViableDemand c A e.place j) :
    f.outcome.value? = e.outcome.value? :=
  ViableDemand.irrelevance setup valid law total ext.1 ext.2.1 ext.2.2.1 entry other eq
    fun key h => (h.resolve_left (empty key)).fixed ext

theorem ViableDemand.permanent_failure (setup : Setup c A)
    (law : TotalLaw c es) (entry : e ∈ es) (failed : e.outcome.NoValue)
    (empty : ∀ j, ¬ ViableDemand c A e.place j) : NoCompletion c A e.place := by
  rintro w ext ⟨valid,_,_,_,after,total,x,hx,loc,v,value⟩
  have stable := ViableDemand.fixed setup valid law total ext entry hx loc.symm empty
  change x.outcome = .val v at value
  rw [value,FKeyed.noValue_value? failed] at stable
  cases stable

/-- At the least accepted predecessor, including necessary fallback
overrides, relevance and explanation coverage remain separate. -/
theorem EmptyQuery.viable_base (setup : Setup c A) :
    (SemanticNeeded c A π k → ViableDemand (EmptyQuery.base c) A π k) ∧
    (ViableDemand c A π k → ViableDemand (EmptyQuery.base c) A π k) ∧
    (SourceDemand c A π k → SourceDemand (EmptyQuery.base c) A π k) :=
  have shrink := fun h : ViableDemand c A π k =>
    h.shrinks (EmptyQuery.base_setup setup) setup (EmptyQuery.extends_base setup)
  ⟨fun h => shrink (h.viable setup), shrink, (EmptyQuery.all_requests setup π k).1⟩

theorem EmptyQuery.viable_empty (setup : Setup c A) (widens : Widens c.empty c) :
    (SemanticNeeded c A π k → ViableDemand c.empty A π k) ∧
    (ViableDemand c A π k → ViableDemand c.empty A π k) ∧
    (SourceDemand c A π k → SourceDemand c.empty A π k) := by
  have bounds := EmptyQuery.viable_base (π := π) (k := k) setup
  rwa [(EmptyQuery.base_empty_iff setup).mpr widens] at bounds

end Lemma.Ir
