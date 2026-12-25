module
public import Proofs.Query.PatternIndex
public import Proofs.Bounds.WideGuard

/-! Outside the settled region the stop bit is true. Every rule that
propagates exclusion into a settled row reads only settled operands.
Thus the unconditional worklist still decides the unrestricted predicate
at each settled place, including the root. -/

@[expose] public section

namespace Lemma.Ir

open Execution.Conditions PatternWitness PatternWitness.Work

variable {c : Ctx} {es : List Entry} {g π : Place} {r : GuardResult}
    {src stop : Place → Prop}

theorem SourceExclusion.region_iff (d : Region c) :
    SourceExclusion c (fun y => d.active y → stop y) g r src π ↔
      (d.active π → SourceExclusion c stop g r src π) := by
  constructor
  · intro cut inside
    induction cut with
    | absent h => exact .absent h
    | blocked h => exact .blocked (h inside)
    | prim _ ih => exact .prim fun p hp => ih p hp (d.closed inside (.strict hp))
    | «name» definition member _ ih =>
      exact .name definition member (ih (d.closed inside (.name definition member)))
    | branch guard _ _ yes no =>
      exact .branch guard (fun h => yes h (d.closed inside (.choose (by simp))))
        (fun h => no h (d.closed inside (.choose (.inl rfl))))
  · intro cut
    by_cases inside : d.active π
    · exact (cut inside).pull rfl (fun _ blocked _ => blocked) (fun _ h => h) (fun _ h => h)
    · exact .blocked (fun active => absurd active inside)

namespace Execution.Conditions

open Lemma.eval

variable [DecidableEq Place] {nodes : List ir.program.Node}
    {W : query.world.World} {h : heap.Heap} {ms : query.machine.Requireds}
    {ps : List Place} {has : Place → Bool} {facts : Facts} {b : Bool}

theorem WideRows.exclusion_closure (rows : WideRows c nodes W h ms ps)
    (law : TotalLaw c es)
    (detects : ∀ {y}, HasEntry es y → (has y = true ↔ src y))
    (blocked : ∀ {y}, HasEntry es y → (facts.blocked g b y = true ↔ (rows.region.active y → stop y)))
    (aligned : ∀ {y}, HasEntry es y → (facts.aligned g y = true ↔ ConditionAt c.prog g y)) :
    Closure es (facts.requires c.prog g b has) (fun _ => 0)
      (fun y => rows.region.active y → SourceExclusion c stop g (.decision b) src y) := by
  have input : ExclusionInputs c es g b src (fun y => rows.region.active y → stop y) has facts :=
    ⟨law,detects,blocked,aligned⟩
  have eq : SourceExclusion c (fun y => rows.region.active y → stop y) g (.decision b) src =
      (fun y => rows.region.active y → SourceExclusion c stop g (.decision b) src y) :=
    funext fun _ => propext (SourceExclusion.region_iff rows.region)
  rw [← eq]
  exact input.closure

theorem WideRows.exclusion_run (rows : WideRows c nodes W h ms ps)
    (law : TotalLaw c es)
    (detects : ∀ {y}, HasEntry es y → (has y = true ↔ src y))
    (blocked : ∀ {y}, HasEntry es y → (facts.blocked g b y = true ↔ (rows.region.active y → stop y)))
    (aligned : ∀ {y}, HasEntry es y → (facts.aligned g y = true ↔ ConditionAt c.prog g y))
    (inside : rows.region.active π) (entry : HasEntry es π) :
    π ∈ run (facts.requires c.prog g b has) (es.map Entry.place) ↔
      SourceExclusion c stop g (.decision b) src π :=
  ((rows.exclusion_closure law detects blocked aligned).run_iff law.1.1 entry).trans
    ⟨fun result => result inside,fun result _ => result⟩

end Execution.Conditions
end Lemma.Ir
