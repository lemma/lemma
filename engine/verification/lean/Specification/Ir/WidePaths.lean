module
public import Specification.Ir.WidePass
public import Specification.Ir.PathDemand

@[expose] public section

namespace Lemma.Ir

/-- The selected widening traversal starts at the query, or at a
viable immediate read for a singleton choice. Once selected, the
entire pending closure of that starting place is visited. -/
def WideVisited (c : Ctx) (A : Annotations) (π ρ : Place) : Prop :=
  let single := ∃ Φ d test body ty, π = ⟨Φ,.choose d [(test,body)] ty⟩
  ∃ σ, (MayBePresent (c.widening A) π ∧ WideCan c A π ∧
    ((¬ single ∧ π = σ) ∨ (single ∧ MayRead' (c.widening A) π σ ∧ WideCan c A σ))) ∧
    Pending (c.widening A) σ ρ

/-- A decision may retain a wildcard for any matching key. Every
emitted key must still match an original selected widening path. -/
def WidePaths (c : Ctx) (A : Annotations) (π : Place) (guards : Set Place) (k : Key) : Prop :=
  ∃ Φ l, WideVisited c A π ⟨Φ,.given l none⟩ ∧ Φ.instance.argument l = none ∧
    Key.Matches (Φ.keyOf l) k ∧ c.req k = none ∧ c.RowsSited k ∧
    WidePass c A π guards (PathSource c A (Φ.keyOf l))

end Lemma.Ir
