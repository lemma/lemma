module
public import Specification.Ir.Query

@[expose] public section

namespace Lemma.Ir

/-- Check viability in the accepting world. Its empty request keeps the
test independent of which keys a later request supplies. The widening
world still determines which branches the current request can reach. -/
def ViableSources (c : Ctx) (A : Annotations) (π : Place) (source : Place → Prop) : Prop :=
  source π ∧ CanValue (c.accepting A).ctx A π ∧
  ∀ Φ d test body ty, π = ⟨Φ, .choose d [(test, body)] ty⟩ →
    source ⟨Φ, test⟩ ∨
    (source ⟨Φ, body⟩ ∧ CanValue (c.accepting A).ctx A ⟨Φ, body⟩) ∨
    (source ⟨Φ, d⟩ ∧ CanValue (c.accepting A).ctx A ⟨Φ, d⟩)

def ViableDemand (c : Ctx) (A : Annotations) (π : Place) (k : Key) : Prop :=
  ViableSources c A π fun ρ => SourceDemand c A ρ k

/-- A conditional must be able to read the very arm justifying the key.
    A key reachable in a blocked arm does not become relevant just because
    an unreachable arm mentions the same key. -/
def SelectedDemand (c : Ctx) (A : Annotations) (π : Place) (k : Key) : Prop :=
  ViableSources c A π fun ρ =>
    SourceDemand c A ρ k ∧ (ρ = π ∨ MayRead' (c.widening A) π ρ)

abbrev WideReceiver (c : Ctx) (A : Annotations) (π : Place) (i : Instance) :=
  MayOut (c.widening A) π (.val (.inst i))

abbrev WideCan (c : Ctx) (A : Annotations) := CanValueFor c (WideReceiver c A)

/-- A pending source is retained only when the root can return and, for
a single choice, a viable immediate read can lead to this source. -/
def WideDemand (c : Ctx) (A : Annotations) (π : Place) (k : Key) : Prop :=
  SourceDemand c A π k ∧ WideCan c A π ∧
  ((∃ Φ d test body ty, π = ⟨Φ,.choose d [(test,body)] ty⟩) → ∃ ρ, MayRead' (c.widening A) π ρ ∧
    WideCan c A ρ ∧ SourceDemand c A ρ k)

end Lemma.Ir
