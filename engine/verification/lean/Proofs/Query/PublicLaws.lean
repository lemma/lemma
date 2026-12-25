module
public import Proofs.Query.ConditionRequired
public import Proofs.Query.GuardedLaws
public import Specification.Ir.Answering

@[expose] public section

namespace Lemma.Ir

variable {F : Functions} {W : Works} {c t : Ctx} {A : Annotations}
  {es ts : List Entry} {e f : Entry} {g h : KeyGraph × KeyGraph} {mk : RequiredKeys}

/-- Membership includes the vacuous case where the result denotes every key. -/
def RequiredKeys.Spells : RequiredKeys → Key → Prop
  | .all, _ => True
  | .keys ks, k => k ∈ ks

theorem Answering.mandatory_bounds (a : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned es)
    (entry : e ∈ es) (required : F.required c A e.place = .returned mk) (k : Key) :
    (RequiredByForm c A e.place k → mk.Spells k) ∧ (mk.Spells k → SemanticRequired c A e.place k) := by
  have keys := (a.2.2.2.2.2 c A es e.place precision fits setup total
    ⟨e,entry,rfl⟩).2.2.sound mk required
  have eq : Required c A e.place k ↔ mk.Spells k := by
    cases mk with
    | all => exact iff_of_true (keys k) trivial
    | keys ks => exact keys.2 k
  have bounds := Required.bounds (π := e.place) (k := k) setup
  exact ⟨eq.mp ∘ bounds.1,bounds.2 ∘ eq.mpr⟩

/-- A reported key is necessary across all accepted requests with the
same program, precision and annotations, including fallback overrides. -/
theorem Answering.mandatory_unavoidable (a : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned es)
    (entry : e ∈ es) (required : F.required c A e.place = .returned mk)
    (valid : Setup t A) (law : TotalLaw t ts) (hp : t.prog = c.prog)
    (hd : t.δ = c.δ) (ha : t.ann = c.ann) (other : f ∈ ts) (same : f.place = e.place)
    {k : Key} (key : mk.Spells k) (missing : t.req k = none) : f.outcome.NoValue := by
  intro v value
  exact (a.mandatory_bounds precision fits setup total entry required k).2 key t
    ⟨valid,hp,hd,ha,ts,law,f,other,same,v,value⟩ missing

/-- Refinement on the keys clients actually receive, for arbitrary places
and requests. A missing explanation source need not be a relevant input. -/
theorem Answering.dependency_bounds (a : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned es)
    (entry : e ∈ es) (query : F.query c A e.place = .returned g)
    (required : F.required c A e.place = .returned mk) (k : Key) :
    (SemanticOpen c A e.place k → g.1.Spells k) ∧
    (g.1.Spells k → SourceDemand c A e.place k) ∧
    (RequiredByForm c A e.place k → mk.Spells k) ∧
    (mk.Spells k → SemanticRequired c A e.place k) := by
  have needle := ((a.2.2.2.2.2 c A es e.place precision fits setup total
    ⟨e,entry,rfl⟩).2.1.sound g query).1 k
  exact ⟨fun h => needle.mp (GuardedDemand.cover setup h),fun h => (needle.mpr h).source,
    a.mandatory_bounds precision fits setup total entry required k⟩

theorem Answering.graph_done (a : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned es)
    (entry : e ∈ es) (query : F.query c A e.place = .returned g) :
    (¬ e.outcome.HasPresent → ∀ k, ¬ g.1.Spells k) ∧
    ((∀ k, ¬ g.1.Spells k) → ∀ k, ¬ SemanticOpen c A e.place k) := by
  obtain ⟨_,_,contract⟩ := (a.2.2.2.2.1 c A precision fits setup).2.2.1
  have law := contract.sound es total
  have paths := ((a.2.2.2.2.2 c A es e.place precision fits setup total
    ⟨e,entry,rfl⟩).2.1.sound g query).1
  have done := GuardedDemand.done (guards := Set.univ) setup law entry
  exact ⟨fun no k spelled => done.1 no k ((paths k).mpr spelled),
    fun empty => done.2 (fun k demand => empty k ((paths k).mp demand))⟩

theorem Answering.graph_shrinking (a : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (fits' : t.Representable) (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (total : F.total c A = .returned es) (later : F.total t A = .returned ts)
    {π : Place} (entry : HasEntry es π) (other : HasEntry ts π)
    (query : F.query c A π = .returned g) (next : F.query t A π = .returned h) (k : Key) :
    (h.1.Spells k → g.1.Spells k) ∧
    (h.1.Spells k ∨ h.2.Spells k → g.1.Spells k ∨ g.2.Spells k ∨
      (Reach c A π k ∧ ¬ c.HasValue k ∧ t.req k ≠ none)) := by
  obtain ⟨needed,known⟩ := (a.2.2.2.2.2 c A es π precision fits setup total entry).2.1.sound g query
  obtain ⟨needs,knows⟩ := (a.2.2.2.2.2 t A ts π (ext.2.1.trans precision) fits' valid later
    other).2.1.sound h next
  rw [← needed,← known,← needs,← knows]
  exact ⟨GuardedDemand.shrinks setup valid ext,GuardedDemand.shrinking setup valid ext⟩

theorem Answering.graph_irrelevance (a : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned es)
    (entry : e ∈ es) (query : F.query c A e.place = .returned g)
    (valid : Setup t A) (law : TotalLaw t ts) (hp : t.prog = c.prog)
    (hd : t.δ = c.δ) (ha : t.ann = c.ann) (other : f ∈ ts) (same : e.place = f.place)
    (agree : ∀ k, g.1.Spells k ∨ g.2.Spells k → t.req k = c.req k) :
    f.outcome.value? = e.outcome.value? := by
  obtain ⟨_,_,contract⟩ := (a.2.2.2.2.1 c A precision fits setup).2.2.1
  have original := contract.sound es total
  obtain ⟨needed,known⟩ := (a.2.2.2.2.2 c A es e.place precision fits setup total
    ⟨e,entry,rfl⟩).2.1.sound g query
  exact GuardedDemand.irrelevance (guards := Set.univ) setup valid original law hp hd ha entry other same
    fun k reads => agree k (reads.imp (needed k).mp (known k).mp)

theorem Answering.graph_permanent_failure (a : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned es)
    (entry : e ∈ es) (query : F.query c A e.place = .returned g)
    (failed : e.outcome.NoValue) (empty : ∀ k, ¬ g.1.Spells k) : NoCompletion c A e.place := by
  obtain ⟨_,_,contract⟩ := (a.2.2.2.2.1 c A precision fits setup).2.2.1
  have paths := ((a.2.2.2.2.2 c A es e.place precision fits setup total
    ⟨e,entry,rfl⟩).2.1.sound g query).1
  exact GuardedDemand.permanent_failure (guards := Set.univ) setup (contract.sound es total)
    entry failed (fun k hit => empty k ((paths k).mp hit))

end Lemma.Ir
