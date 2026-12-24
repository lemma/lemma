module
public import Proofs.Veto.ScalarRestrictionBlocked
public import Proofs.Query.StableWideShrink

@[expose] public section

namespace Lemma.Ir.ScalarRestriction

abbrev Query := Ctx → Annotations → Place → Key → Prop

/-- Only the question of what could enable a value changes.
Explanations retain SourceDemand, and known and mandatory inputs
continue to use the original predicates. -/
def restrict (query : Query) (c : Ctx) (A : Annotations) (π : Place) (k : Key) : Prop :=
  query c A π k ∧ ¬ Blocked c π

/-- Common hypotheses satisfied separately by widening viability and
the conditional path passes. Applying the restriction to either one
preserves the same laws. -/
structure Laws (query : Query) : Prop where
  cover : ∀ {c A π k}, Setup c A → SemanticNeeded c A π k → query c A π k
  source : ∀ {c A π k}, query c A π k → SourceDemand c A π k
  shrinks : ∀ {c t A π k}, Setup c A → Setup t A → Extends c t →
    query t A π k → query c A π k
  irrelevant : ∀ {c t A es ts e f}, Setup c A → Setup t A → TotalLaw c es → TotalLaw t ts →
    t.prog = c.prog → t.δ = c.δ → t.ann = c.ann →
    e ∈ es → f ∈ ts → e.place = f.place →
    (∀ k, query c A e.place k ∨ Known c A e.place k → t.req k = c.req k) →
    f.outcome.value? = e.outcome.value?

theorem wide : Laws WideDemand where
  cover := SemanticNeeded.wide
  source h := h.1
  shrinks := WideDemand.shrinks
  irrelevant := WideDemand.irrelevance

theorem paths (guards : Set Place) : Laws (fun c A π => PathDemand c A π guards) where
  cover := PathDemand.cover
  source := PathDemand.source
  shrinks := PathDemand.shrinks
  irrelevant := PathDemand.irrelevance

variable {c t : Ctx} {A : Annotations} {π : Place} {k : Key} {query : Query}
  {es ts : List Entry} {e f : Entry}

/-- A comparison request can change unrelated keys and row counts.
Merge its changes on the original paths, so the failure certificate
still applies and the comparison answer agrees on the value. -/
theorem Blocked.irrelevance (blocked : Blocked c e.place)
    (setup : Setup c A) (valid : Setup t A) (law : TotalLaw c es) (total : TotalLaw t ts)
    (hp : t.prog = c.prog) (hd : t.δ = c.δ) (ha : t.ann = c.ann)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (known : ∀ j, Known c A e.place j → t.req j = c.req j) :
    f.outcome.value? = e.outcome.value? := by
  have ok := WideMerge.admissible setup valid hp ha
  have ext := WideMerge.extends_left (t := t) setup
  obtain ⟨rs,h⟩ := ok.structural.total
  obtain ⟨a,mem,loc⟩ := HasEntry.extends setup ok law h ext ⟨e,entry,rfl⟩
  have same := explanation_irrelevance (WideMerge.merge c t) t A rs ts ok valid h total hp hd ha
    a mem f other (loc.trans eq) (by
      rw [loc]
      exact fun _ => WideMerge.agrees setup valid law ⟨e,entry,rfl⟩ hp ha known)
  have read := Memo.ofEntries_of_mem h.1.1 mem
  rw [loc] at read
  rw [same,FKeyed.noValue_value? ((blocked.later setup ok ext).read ok h read),
    FKeyed.noValue_value? (blocked.read setup law (Memo.ofEntries_of_mem law.1.1 entry))]

theorem Laws.restricted (base : Laws query) : Laws (restrict query) where
  cover setup relevant := by
    obtain ⟨_,w,ext,success,_⟩ := relevant.completion
    exact ⟨base.cover setup relevant,fun blocked => blocked.no_completion setup w ext success⟩
  source h := base.source h.1
  shrinks setup valid ext h :=
    ⟨base.shrinks setup valid ext h.1,fun blocked => h.2 (blocked.later setup valid ext)⟩
  irrelevant := by
    intro c t A es ts e f setup valid law total hp hd ha entry other eq agree
    by_cases blocked : Blocked c e.place
    · exact blocked.irrelevance setup valid law total hp hd ha entry other eq
        (fun j h => agree j (.inr h))
    exact base.irrelevant setup valid law total hp hd ha entry other eq
      (fun j h => agree j (h.imp_left fun hit => ⟨hit,blocked⟩))

theorem Laws.shrinking (base : Laws query) (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (later : query t A π k ∨ Known t A π k) :
    query c A π k ∨ Known c A π k ∨
      (Reach c A π k ∧ ¬ c.HasValue k ∧ t.req k ≠ none) :=
  later.imp (base.shrinks setup valid ext) (Known.earlier setup valid ext)

theorem Laws.done (base : Laws query) (setup : Setup c A) (law : TotalLaw c es)
    (entry : e ∈ es) :
    (¬ e.outcome.HasPresent → ∀ j, ¬ query c A e.place j) ∧
    ((∀ j, ¬ query c A e.place j) →
      (∀ j, ¬ SemanticNeeded c A e.place j) ∧ (e.outcome.NoValue → NoCompletion c A e.place)) := by
  refine ⟨fun final j h => (sources_complete c A es setup law e entry).mpr final j
    (base.source h),?_⟩
  intro empty
  refine ⟨fun j semantic => empty j (base.cover setup semantic),?_⟩
  rintro failed w ext ⟨valid,_,_,_,after,total,x,hx,loc,v,value⟩
  have stable := base.irrelevant setup valid law total ext.1 ext.2.1 ext.2.2.1 entry hx loc.symm
    (fun j h => (h.resolve_left (empty j)).fixed ext)
  change x.outcome = .val v at value
  rw [value,FKeyed.noValue_value? failed] at stable
  cases stable

/-- In a fragment already proved exact, restriction changes nothing. -/
theorem Laws.preserves (base : Laws query) (setup : Setup c A)
    (exactHere : query c A π k ↔ SemanticNeeded c A π k) :
    restrict query c A π k ↔ SemanticNeeded c A π k :=
  ⟨fun h => exactHere.mp h.1,base.restricted.cover setup⟩

end Lemma.Ir.ScalarRestriction
