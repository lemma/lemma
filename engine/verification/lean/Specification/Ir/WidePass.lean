module
public import Specification.Ir.WideSplit
public import Specification.Ir.SplitExclusion

@[expose] public section

namespace Lemma.Ir

/-- Each guard can rule out a source only if both decisions exclude
it. A split uses the receivers of the original widening pass. -/
def WidePass (c : Ctx) (A : Annotations) (π : Place) (guards : Set Place)
    (source : Place → Prop) : Prop :=
  ∀ g ∈ insert π guards, ∃ b, ¬ SourceExclusion c (WideSplit c A g (.decision b))
    g (.decision b) source π

/-- The selected widening traversal supplies candidates. Guard decisions
can remove a candidate, but cannot introduce one from an unread arm. -/
def WideKey (c : Ctx) (A : Annotations) (π : Place) (guards : Set Place) (k : Key) : Prop :=
  WideDemand c A π k ∧ WidePass c A π guards (fun q => SourceDemand c A q k)

end Lemma.Ir
