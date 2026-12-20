module
public import Proofs.KeyGraphChain

/-! The closure of the query (`Closed` of `machine.rs`) and the key graph built from it: node 0 holds the places with no root on the
path of their instance, every other node is a region whose canonical root is `base n`, entered at
the canonical place `entry n` (none for node 0 and for the node of the first root of a class met in
the global reads); an edge `(from, path, to)` is a region entered from a node, its root the root of
`from` followed by `path`; the `given`s met (`GivenAt`) carry the path of their instance below the
root of their node.

The graph of `contexts`, `own_parts` and `needed_graph` of `graph.rs` (and the
reach graph when the selection takes every `given`) has a node per context, the end node `nodes`, a
chain for each edge between the nodes of its contexts, and a chain for each `given` selected from
the node of its context to the end. It spells exactly the keys that a walk of
edges from node 0 to the node of a selected `given`, followed by the parts of its key below the
root, matches. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Closure

/-! ## The graph -/

end Closure

namespace Closure

variable {C : Nat} {cs : List (Nat × Key × Nat)}

/-- A key spelled from a node: none at an end, or a part along an edge and a key from its end. -/
theorem from_iff (g : KeyGraph) (x : Nat) (k : Key) :
    g.From x k ↔ (x ∈ g.ends ∧ k = []) ∨
      ∃ p y s k', (x, p, y) ∈ g.edges ∧ k = s :: k' ∧ p.Spells s ∧ g.From y k' := by
  constructor
  · intro h
    cases h with
    | stop h => exact Or.inl ⟨h, rfl⟩
    | edge he hs hk => exact Or.inr ⟨_, _, _, _, he, rfl, hs, hk⟩
  · rintro (⟨h, rfl⟩ | ⟨p, y, s, k', he, rfl, hs, hk⟩)
    · exact .stop h
    · exact .edge he hs hk

end Closure

open Closure

end Lemma.Ir
