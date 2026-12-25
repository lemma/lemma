module
public import Specification.Ir.ViableDemand
public import Proofs.QueryNoCompletion
public import Proofs.RequiredInputs

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π : Place} {k : Key}

/-- Every supplied key ends in a member label. -/
theorem Setup.empty_path (valid : Setup c A) : c.req [] = none := by
  by_contra supplied
  obtain ⟨p,l,d,D,m,eq,_⟩ := valid.intake.legal [] supplied
  simp at eq

/-- If the form cannot have a value, even the empty path would be
mandatory. No accepted request supplies that path. -/
theorem noCompletion_of_impossible
    (impossible : ¬ CanValue (c.accepting A).ctx A π) : NoCompletion c A π := by
  intro w ext success
  have required : RequiredByForm (c.accepting A).ctx A π [] := .never impossible
  have supplied := required.required w
    ⟨success.1, ext.1, ext.2.1, ext.2.2.1, success.2.2.2.2⟩
  exact supplied success.1.empty_path

theorem SemanticOpen.viable (setup : Setup c A)
    (need : SemanticOpen c A π k) : ViableDemand c A π k := by
  obtain ⟨_,w,ext,success,_⟩ := need.completion
  refine ⟨covering c A setup π k need, Classical.byContradiction
    (fun h => noCompletion_of_impossible h w ext success), ?_⟩
  rintro Φ d test body ty rfl
  exact (need.choose setup).imp_right fun arms =>
    arms.imp (fun h => ⟨h.1, Classical.byContradiction (fun n => h.2
      (noCompletion_of_impossible n))⟩)
      (fun h => ⟨h.1, Classical.byContradiction (fun n => h.2
      (noCompletion_of_impossible n))⟩)

theorem ViableDemand.shrinks (setup : Setup c A) (valid : Setup t A)
    (ext : Extends c t) (need : ViableDemand t A π k) : ViableDemand c A π k := by
  unfold ViableDemand ViableSources at need
  rw [Ctx.accepting_congr ext.1 ext.2.1 ext.2.2.1] at need
  have shrink := fun p => QueryTheorems.demand_shrinks setup valid ext p k
  refine ⟨shrink π need.1, need.2.1, ?_⟩
  intro Φ d test body ty eq
  exact (need.2.2 Φ d test body ty eq).imp (shrink _) fun arms =>
    arms.imp (And.imp_left (shrink _)) (And.imp_left (shrink _))

theorem ViableDemand.done {es : List Entry} {e : Entry} (setup : Setup c A)
    (law : TotalLaw c es) (entry : e ∈ es) :
    (¬ e.outcome.HasPresent → ∀ k, ¬ ViableDemand c A e.place k) ∧
    ((∀ k, ¬ ViableDemand c A e.place k) → ∀ k, ¬ SemanticOpen c A e.place k) :=
  ⟨fun complete k h => (Lemma.Ir.done c A es setup law e entry).1 complete k h.1,
   fun empty k h => empty k (h.viable setup)⟩

end Lemma.Ir
