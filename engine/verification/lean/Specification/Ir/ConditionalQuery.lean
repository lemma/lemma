module
public import Specification.Ir.SplitExclusion
public import Specification.Ir.ViableDemand

@[expose] public section

namespace Lemma.Ir

/-- The target supplies one common pass even in the absence
of repeated guards. All other restrictions concern one guard at a time.
The same target and guards are used across request extensions. -/
def RefinedOpen (c : Ctx) (A : Annotations) (π : Place) (guards : Set Place) : Key → Prop :=
  (splitQuery c A π (insert π guards)).needs (ViableDemand c A π)

/-- The accepting world is independent of the current supplied data. -/
def RefinedRequired (c : Ctx) (A : Annotations) (π : Place) (guards : Set Place) : Key → Prop :=
  (splitQuery c A π (insert π guards)).requires (RequiredByForm c A π)

/-- All independent one-condition deductions, including the target pass.
The implementation only schedules distinct repeated terminal guards. -/
def Required (c : Ctx) (A : Annotations) (π : Place) : Key → Prop :=
  RefinedRequired c A π Set.univ

/-- Each independent pass needs a witness somewhere in the pattern.
These witnesses can differ for unknown rows. For a concrete path there
is only one possible witness. This permits one mask per pending path
without intersecting result graphs or enumerating row positions. -/
def PatternOpen (c : Ctx) (A : Annotations) (π : Place) (guards : Set Place) (p : Key) : Prop :=
  ∀ g ∈ insert π guards, ∃ j, Key.Matches p j ∧
    (splitQuery c A π {g}).needs (ViableDemand c A π) j

def RegionOpen (c : Ctx) (A : Annotations) (π : Place) (guards : Set Place) (k : Key) : Prop :=
  ∃ Φ l, Pending (c.widening A) π ⟨Φ,.given l none⟩ ∧ Φ.instance.argument l = none ∧
    Key.Matches (Φ.keyOf l) k ∧ c.req k = none ∧ c.RowsSited k ∧
    PatternOpen c A π guards (Φ.keyOf l)

end Lemma.Ir
