module
public import Proofs.Query.RustCloseNode

/-! Part C10a of goal 5: `Machine::node_of`, the node of the region entered at a canonical place. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Closure Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld

/-! ## `Machine::node_of` -/

/-- The root of a node with an entry is the innermost root of the path of its entry, which has
one. -/
def EntryBase (a : AClosed) : Prop :=
  ∀ n π, n < a.nodes → a.entry n = some π →
    Innermost π.frame.instance.path (a.base n).length ∧ (a.base n).length ≠ 0 ∧
      a.base n = π.frame.instance.path.take (a.base n).length

theorem entryBase_meet {a : AClosed} (h : EntryBase a) (n : Nat) (π : Place) :
    EntryBase (cMeet a n π) := h

end Lemma.Link.QueryClose
