module
public import Proofs.Query.ConditionalRegions

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {π g : Place} {k : Key} {r s : GuardResult}

/-- If a run did not decide a condition, neither arm of a choice
reading that condition can have delivered a value. A successful answer
that did not need the choice is compatible with either decision. -/
theorem GuardResult.compatible (s : GuardResult) :
    ∃ b, ∀ v, s = .decision v → GuardResult.decision b = .decision v := by
  cases s with
  | decision b => exact ⟨b,fun _ h => h⟩
  | _ => exact ⟨false,fun _ h => by cases h⟩

theorem SplitRequired.restrict (required : SplitRequired c A g r π k)
    (compatible : ∀ b, s = .decision b → r = .decision b) :
    SplitRequired c A g s π k := by
  induction required with
  | base h => exact .base h
  | strict part _ ih => exact .strict part ih
  | «name» definition member _ ih => exact .name definition member ih
  | inspect h => exact .inspect h
  | guard _ ih => exact .guard ih
  | ways _ _ yes no => exact .ways yes no
  | branch same _ _ yes no =>
    exact .branch same (fun h => yes (compatible _ h)) (fun h => no (compatible _ h))

theorem SplitExclusion.restrict (drop : SplitExclusion c A g r k π)
    (compatible : ∀ b, s = .decision b → r = .decision b) :
    SplitExclusion c A g s k π := by
  induction drop with
  | absent h => exact .absent h
  | blocked h => exact .blocked (h.restrict compatible)
  | prim _ ih => exact .prim ih
  | «name» definition member _ ih => exact .name definition member ih
  | branch guard _ _ yes no =>
    exact .branch guard (fun h => yes (fun same => compatible _ (h same)))
      (fun h => no (fun same => compatible _ (h same)))

/-- The non-decision outcomes remain in the semantics. Intersecting the
two mandatory sets already accounts for all of them. -/
theorem SplitRequired.both :
    (∀ result, SplitRequired c A g result π k) ↔
      SplitRequired c A g (.decision false) π k ∧ SplitRequired c A g (.decision true) π k := by
  refine ⟨fun h => ⟨h _,h _⟩,?_⟩
  rintro ⟨no,yes⟩ result
  obtain ⟨b,compat⟩ := result.compatible
  cases b
  · exact no.restrict compat
  · exact yes.restrict compat

/-- Either decision can witness a surviving key. This concerns the
restricted computation, not the guard value in the partial request. -/
theorem SplitExclusion.either :
    (∃ result, ¬ SplitExclusion c A g result k π) ↔
      ¬ SplitExclusion c A g (.decision false) k π ∨
      ¬ SplitExclusion c A g (.decision true) k π := by
  constructor
  · rintro ⟨result,keep⟩
    obtain ⟨b,compat⟩ := result.compatible
    cases b
    · exact .inl fun h => keep (h.restrict compat)
    · exact .inr fun h => keep (h.restrict compat)
  · exact fun h => h.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)

theorem RefinedRequired.decisions {guards : Set Place} :
    RefinedRequired c A π guards k ↔ RequiredByForm c A π k ∨ ∃ guard ∈ insert π guards,
      SplitRequired c A guard (.decision false) π k ∧
      SplitRequired c A guard (.decision true) π k := by
  unfold RefinedRequired QuerySplit.requires splitQuery
  simp only [SplitRequired.both]

theorem PatternOpen.decisions {guards : Set Place} {p : Key} :
    PatternOpen c A π guards p ↔
      ∀ guard ∈ insert π guards, ∃ j, Key.Matches p j ∧ ViableDemand c A π j ∧
        (¬ SplitExclusion c A guard (.decision false) j π ∨
         ¬ SplitExclusion c A guard (.decision true) j π) := by
  unfold PatternOpen QuerySplit.needs splitQuery
  simp only [Set.mem_singleton_iff, forall_eq, SplitExclusion.either]

end Lemma.Ir
