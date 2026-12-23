module
public import Proofs.Query.ViableCompletion

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π : Place} {k : Key}
  {e f : Entry} {es ts : List Entry}

/-- A pending closure at an ordinary root is unchanged when the accepting
    analysis admits a value. -/
theorem SelectedDemand.ordinary
    (plain : ∀ Φ d test body ty, π ≠ ⟨Φ,.choose d [(test,body)] ty⟩) :
    SelectedDemand c A π k ↔ SourceDemand c A π k ∧ CanValue (c.accepting A).ctx A π := by
  constructor
  · exact fun h => ⟨h.1.1,h.2.1⟩
  · exact fun h => ⟨⟨h.1,.inl rfl⟩,h.2,fun Φ d test body ty eq =>
      (plain Φ d test body ty eq).elim⟩

/-- Only the immediate read is restricted. An accepted child contributes
    its ordinary source closure, including sources inspected by a probe. -/
theorem SelectedDemand.choice {Φ : Frame} {test body d : Expr} {ty : Ty}
    (root : π = ⟨Φ,.choose d [(test,body)] ty⟩) :
    SelectedDemand c A π k ↔
      MayBePresent (c.widening A) π ∧ CanValue (c.accepting A).ctx A π ∧
      ∃ x, MayRead' (c.widening A) π ⟨Φ,x⟩ ∧ SourceDemand c A ⟨Φ,x⟩ k ∧
        (x = test ∨ ((x = body ∨ x = d) ∧ CanValue (c.accepting A).ctx A ⟨Φ,x⟩)) := by
  subst π
  constructor
  · intro h
    obtain ⟨_,_,pend,_⟩ := h.1.1
    refine ⟨pend.head,h.2.1,?_⟩
    rcases h.2.2 Φ d test body ty rfl with ⟨src,read⟩ | ⟨⟨src,read⟩,can⟩ | ⟨⟨src,read⟩,can⟩
    · refine ⟨test,read.resolve_left ?_,src,.inl rfl⟩
      intro eq
      have impossible := congrArg (fun p : Place => sizeOf p.expr) eq
      simp at impossible
      omega
    · refine ⟨body,read.resolve_left ?_,src,.inr ⟨.inl rfl,can⟩⟩
      intro eq
      have impossible := congrArg (fun p : Place => sizeOf p.expr) eq
      simp at impossible
      omega
    · refine ⟨d,read.resolve_left ?_,src,.inr ⟨.inr rfl,can⟩⟩
      intro eq
      have impossible := congrArg (fun p : Place => sizeOf p.expr) eq
      simp at impossible
      omega
  · rintro ⟨pending,can,x,read,src,allowed⟩
    refine ⟨⟨?_,.inl rfl⟩,can,?_⟩
    · obtain ⟨Ψ,l,path,rest⟩ := src
      exact ⟨Ψ,l,path.cons pending read,rest⟩
    · rintro Ψ fallback guard arm result same
      cases same
      rcases allowed with rfl | ⟨rfl | rfl,possible⟩
      · exact .inl ⟨src,.inr read⟩
      · exact .inr (.inl ⟨⟨src,.inr read⟩,possible⟩)
      · exact .inr (.inr ⟨⟨src,.inr read⟩,possible⟩)

theorem SelectedDemand.done (setup : Setup c A) (law : TotalLaw c es) (entry : e ∈ es) :
    (¬ e.outcome.HasPresent → ∀ k, ¬ SelectedDemand c A e.place k) ∧
    ((∀ k, ¬ SelectedDemand c A e.place k) → ∀ k, ¬ SemanticNeeded c A e.place k) :=
  ⟨fun complete k h => (ViableDemand.done setup law entry).1 complete k h.viable,
    fun empty k h => empty k (h.selected setup)⟩

theorem SelectedDemand.shrinking (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (later : SelectedDemand t A π k ∨ Known t A π k) :
    SelectedDemand c A π k ∨ Known c A π k ∨
      (Reach c A π k ∧ ¬ c.HasValue k ∧ t.req k ≠ none) := by
  rcases later with need | known
  · exact .inl (need.shrinks setup valid ext)
  · exact .inr (known.earlier setup valid ext)

/-- An empty query fixes the value across extensions, including its
absence when the outcome still mentions a missing input. -/
theorem SelectedDemand.fixed (setup : Setup c A) (valid : Setup t A)
    (law : TotalLaw c es) (total : TotalLaw t ts) (ext : Extends c t)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (empty : ∀ j, ¬ SelectedDemand c A e.place j) :
    f.outcome.value? = e.outcome.value? :=
  SelectedDemand.irrelevance setup valid law total ext.1 ext.2.1 ext.2.2.1 entry other eq
    fun key h => (h.resolve_left (empty key)).fixed ext

theorem SelectedDemand.permanent_failure (setup : Setup c A)
    (law : TotalLaw c es) (entry : e ∈ es) (failed : e.outcome.NoValue)
    (empty : ∀ j, ¬ SelectedDemand c A e.place j) : NoCompletion c A e.place := by
  rintro w ext ⟨valid,_,_,_,after,total,x,hx,loc,v,value⟩
  have stable := SelectedDemand.fixed setup valid law total ext entry hx loc.symm empty
  change x.outcome = .val v at value
  rw [value,FKeyed.noValue_value? failed] at stable
  cases stable

end Lemma.Ir
