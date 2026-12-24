module
public import Proofs.Bounds.WideStorageChecked
import Proofs.Encode.IntakeOrder

/-! Pair each decision slot of the checked filter with its semantic
charge. Keep occurrences separate even when labels or indices coincide. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Classical Lemma.eval query.conditions query.machine PatternWitness PatternWitness.Work

variable {c : Ctx} {es : List Entry} {d : Region c} {π : Place} {ids : Indices}
  {guards : List Place} {target : Usize}

/-- The slots in the order of the field loop, then the target and
guard loop, then the two calls in Candidate.possible. -/
def fieldSlots (gs : List GivenAt) (target : Usize) (ids : Indices) :=
  gs.flatMap fun row => (target :: ids.val).flatMap fun i => [(row,i,false),(row,i,true)]

def Charges (es : List Entry) (slot : GivenAt × Usize × Bool) (p : FieldVisit) :=
  fieldOf slot.1 = p.1 ∧ (es.map Entry.place)[slot.2.1.val]? = some p.2.1 ∧ slot.2.2 = p.2.2

theorem fieldSlots_charged (gs : List GivenAt)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (mapped : Row (es.map Entry.place) ids.val guards) :
    List.Forall₂ (Charges es) (fieldSlots gs target ids) (fieldSchedule gs π guards) := by
  refine Encode.forall₂_flatMap (R := Eq) (by rw [List.forall₂_eq_eq_eq]) ?_
  rintro row _ _ _ rfl
  rw [DecisionSchedule.passes,List.map_flatMap]
  have all : Row (es.map Entry.place) (target :: ids.val) (π :: guards) := .cons atTarget mapped
  refine Encode.forall₂_flatMap all ?_
  intro i _ g _ key
  exact .cons ⟨rfl,key,rfl⟩ (.cons ⟨rfl,key,rfl⟩ .nil)

/-- The blockage mark on an inactive entry is true, as in the result of
checked_restrict_wide. Exclusion uses the negated label bitmap and these
marks. Its requires function reads only the blocked and aligned fields. -/
noncomputable def fieldFacts (d : Region c) (p : FieldVisit) : Facts :=
  ⟨fun q => if labelBit c.prog p.1 q then [] else [[.label p.1.1]],
    fun q => decide (WideCan c c.ann q),
    fun guard value q => decide (d.active q → WideSplit c c.ann guard (.decision value) q),
    fun guard q => decide (ConditionAt c.prog guard q)⟩

theorem fieldFacts_active (d : Region c) (p : FieldVisit) (y : Place)
    (off : early (fieldFacts d p) p.2.1 p.2.2 (fun q => !labelBit c.prog p.1 q) y = false) :
    d.active y := by
  by_contra absent
  simp [fieldFacts,early,absent] at off

/-- Connect the charged exclusion edges to the exact slices consumed by
exclude. All three are results of the existing label, guard and
restriction calls. -/
theorem fieldFacts_flags (d : Region c) (p : FieldVisit)
    {free same : Slice Bool} {blocked : Indices}
    (initial : FlagsFor (es.map Entry.place) free.val (labelBit c.prog p.1))
    (length : same.val.length = es.length) (marks : Aligned c.prog es p.2.1 same.val)
    (decided : Decides es (fun q => d.active q → WideSplit c c.ann p.2.1 (.decision p.2.2) q) blocked) :
    ExclusionFlags es ⟨free,blocked.deref,same,p.2.2⟩ (fieldFacts d p) p.2.1
      (fun q => !labelBit c.prog p.1 q) := by
  refine ⟨?_,aligned_inputs (c := c) length marks (fun _ _ => decide_eq_true_iff),?_⟩
  · intro j q key
    simpa using initial j q key
  · intro i y key
    obtain ⟨n,get,iff⟩ := decided.read key
    exact ⟨n,by simpa only [deref_val] using get,iff.trans decide_eq_true_iff.symm⟩

end Lemma.Ir.Execution.Conditions
