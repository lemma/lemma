import Specification.Frames

/-! The owners of values, and the instance that a path denotes (`CORE.md` 3.3, 7.9). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Specification

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout

/-- The value is a measure with the owner, or a range with an end that is one. -/
inductive HasOwner : Val → Option Usize → Prop
  | measure {q F owner} : HasOwner (.measure q F owner) owner
  | lower {a b owner} : HasOwner a owner → HasOwner (.range a b) owner
  | upper {a b owner} : HasOwner b owner → HasOwner (.range a b) owner

/-- The entry of the place has the instance as its value. -/
def InstanceAt (answer : Answer) (pl : Place) (w : Usize) : Prop :=
  ∃ e ∈ answer.entries.val, e.place = pl ∧ out e.analysis.outcome = .value (.instance w)

/-- The instance that the root of a path denotes in a frame. -/
inductive RootAt (p : Program) (answer : Answer) (φ : Usize) : Root → Usize → Prop
  /-- The instance of the frame. -/
  | own {f} : answer.frames.val[φ.val]? = some f → RootAt p answer φ .Own f.instance
  /-- A field of the instance of the frame. -/
  | field {f definition l x w} : answer.frames.val[φ.val]? = some f →
      definitionAt p answer.frames.val f.instance = some definition →
      (fields definition)[l.val]? = some x → InstanceAt answer ⟨f.instance, x.2.2⟩ w →
      RootAt p answer φ (.Field l) w
  /-- A variable that is bound to a value. -/
  | ready {f k b w} : answer.frames.val[φ.val]? = some f → f.variables.val[k.val]? = some b →
      bound b = .ready (.instance w) → RootAt p answer φ (.Variable k) w
  /-- A variable that is bound to a place. -/
  | place {f k b pl w} : answer.frames.val[φ.val]? = some f → f.variables.val[k.val]? = some b →
      bound b = .place pl → InstanceAt answer pl w → RootAt p answer φ (.Variable k) w

/-- The instance that a root followed by labels denotes in a frame: every label is of a field of the
instance so far. -/
inductive LabelsAt (p : Program) (answer : Answer) (φ : Usize) (root : Root) :
    List Usize → Usize → Prop
  | root {w} : RootAt p answer φ root w → LabelsAt p answer φ root [] w
  | field {labels v definition label x w} : LabelsAt p answer φ root labels v →
      definitionAt p answer.frames.val v = some definition →
      fieldOf definition label = some x → InstanceAt answer ⟨v, x.2.2⟩ w →
      LabelsAt p answer φ root (labels ++ [label]) w

/-- The instance that a path denotes in a frame. -/
def PathAt (p : Program) (answer : Answer) (φ : Usize) (path : Path) (w : Usize) : Prop :=
  LabelsAt p answer φ path.root path.labels.val w

/-- The place is of the scale that a definition gives a dynamic unit of the family, in an instance
of that definition. -/
def ScaleIn (p : Program) (answer : Answer) (family : Usize) (units : List Usize) (pl : Place) :
    Prop :=
  ∃ f d u unit declarers, answer.frames.val[pl.frame.val]? = some f ∧
    scopeAt p f = some (.Definition d) ∧ u ∈ units ∧ unitOf p family u = some unit ∧
    unit.scale = .Dynamic declarers ∧ declarerOf declarers.val d = some pl.term

end Lemma.Specification
