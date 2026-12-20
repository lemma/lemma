module

public import Proofs.Query.RustSearchTree
public import Proofs.Query.RustSearchRank

/-! **The search by its real tree**.

`RustSearchRank.lean` places a node of the search at its preorder position in the full tree of
branching `B` and height `h` (`rankAux`, `treeSize B h` nodes). That is the measure of the loop, and
a bound on the nodes the loop visits that is exponential in `h` whatever the tree. The loop visits
the nodes of the tree of `K` itself, so here:

- `tsize K pre h`: the nodes of the tree of `K` below the node `pre`, down to `h` more frames;
- `rankR K pre h fs`: the preorder position of the node `pre ++ fs` among the nodes below `pre`
  (each earlier sibling counts the real size of its subtree, not `treeSize B (h - 1)`). -/

@[expose] public section

namespace Lemma.Link.QuerySearch

variable {P X L : Type}

variable {K : List (TFrame P X) → TNode P X L}

/-- A node that ends with a frame: the node before it is one, and a branch with that frame's
witnesses. -/
theorem reachFrom_snoc_inv {q : List (TFrame P X)} : ∀ {pre : List (TFrame P X)} {f : TFrame P X},
    ReachFrom K q (pre ++ [f]) →
      ReachFrom K q pre ∧ K (q ++ pre) = .branch f.p f.ws ∧ f.t < f.ws.length
  | [], f, h => by
    cases h with
    | cons h1 h2 _ => exact ⟨.nil _, by simpa using h1, h2⟩
  | g :: pre, f, h => by
    cases h with
    | cons h1 h2 h3 =>
      obtain ⟨a, b, c⟩ := reachFrom_snoc_inv h3
      exact ⟨.cons h1 h2 a, by simpa using b, c⟩

end Lemma.Link.QuerySearch
