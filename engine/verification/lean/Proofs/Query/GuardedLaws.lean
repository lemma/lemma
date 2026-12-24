module
public import Proofs.Query.LabelFree

/-! Guard checks may discard widening candidates while retaining every
    input that can change the answer. Known keys remain unchanged. -/

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π : Place} {k : Key} {guards : Set Place}
  {es ts : List Entry} {e f : Entry}

theorem GuardedDemand.source (hit : GuardedDemand c A π guards k) : SourceDemand c A π k :=
  hit.1.1

theorem GuardedDemand.bounds (setup : Setup c A) :
    (SemanticNeeded c A π k → GuardedDemand c A π guards k) ∧
    (GuardedDemand c A π guards k → SourceDemand c A π k) :=
  ⟨cover setup,source⟩

theorem GuardedDemand.shrinking (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (later : GuardedDemand t A π guards k ∨ Known t A π k) :
    GuardedDemand c A π guards k ∨ Known c A π k ∨
      (Reach c A π k ∧ ¬ c.HasValue k ∧ t.req k ≠ none) :=
  later.imp (shrinks setup valid ext) (Known.earlier setup valid ext)

theorem GuardedDemand.done (setup : Setup c A) (law : TotalLaw c es) (entry : e ∈ es) :
    (¬ e.outcome.HasPresent → ∀ k, ¬ GuardedDemand c A e.place guards k) ∧
    ((∀ k, ¬ GuardedDemand c A e.place guards k) → ∀ k, ¬ SemanticNeeded c A e.place k) :=
  ⟨fun final k hit => (WideDemand.done setup law entry).1 final k hit.1,
    fun empty k relevant => empty k (cover setup relevant)⟩

theorem GuardedDemand.fixed (setup : Setup c A) (valid : Setup t A)
    (law : TotalLaw c es) (total : TotalLaw t ts) (ext : Extends c t)
    (entry : e ∈ es) (other : f ∈ ts) (eq : e.place = f.place)
    (empty : ∀ j, ¬ GuardedDemand c A e.place guards j) :
    f.outcome.value? = e.outcome.value? :=
  irrelevance (guards := guards) setup valid law total ext.1 ext.2.1 ext.2.2.1 entry other eq
    (fun key h => (h.resolve_left (empty key)).fixed ext)

theorem GuardedDemand.permanent_failure (setup : Setup c A)
    (law : TotalLaw c es) (entry : e ∈ es) (failed : e.outcome.NoValue)
    (empty : ∀ j, ¬ GuardedDemand c A e.place guards j) : NoCompletion c A e.place := by
  rintro w ext ⟨valid,_,_,_,after,total,x,hx,loc,v,value⟩
  have stable := fixed setup valid law total ext entry hx loc.symm empty
  change x.outcome = .val v at value
  rw [value,FKeyed.noValue_value? failed] at stable
  cases stable

/-- Exact widening fragments remain exact under every guard schedule. -/
theorem GuardedDemand.preserves {p : Prop} (setup : Setup c A)
    (wide : WideDemand c A π k ↔ p) (exactHere : SemanticNeeded c A π k ↔ p) :
    GuardedDemand c A π guards k ↔ p :=
  ⟨fun hit => wide.mp hit.1,fun relevant => cover setup (exactHere.mpr relevant)⟩

end Lemma.Ir
