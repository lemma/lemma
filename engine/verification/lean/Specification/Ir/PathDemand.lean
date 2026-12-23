module
public import Specification.Ir.ConditionalQuery

@[expose] public section

namespace Lemma.Ir

/-- At each place retain the existence of a source matching the candidate
path. Different places may see different concrete rows of a wildcard. -/
def PathSource (c : Ctx) (A : Annotations) (p : Key) (ρ : Place) : Prop :=
  ∃ k, Key.Matches p k ∧ SourceDemand c A ρ k

/-- A single pass per decision can work on whole paths. This checks
viability and excludes impossible branches before emitting a pattern. -/
def PathActive (c : Ctx) (A : Annotations) (π : Place) (guards : Set Place) (p : Key) : Prop :=
  ViableSources c A π (PathSource c A p) ∧
  ∀ g ∈ insert π guards, ∃ b, ¬ ExcludesSources c A g (.decision b) (PathSource c A p) π

def PathDemand (c : Ctx) (A : Annotations) (π : Place) (guards : Set Place) (k : Key) : Prop :=
  ∃ Φ l, Pending (c.widening A) π ⟨Φ,.given l none⟩ ∧ Φ.instance.argument l = none ∧
    Key.Matches (Φ.keyOf l) k ∧ c.req k = none ∧ c.RowsSited k ∧
    PathActive c A π guards (Φ.keyOf l)

end Lemma.Ir
