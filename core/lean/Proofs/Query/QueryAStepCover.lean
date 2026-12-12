module

public import Proofs.Query.QueryAStepAdd
public import Proofs.Query.QueryAStepCover0

/-! sl-run-4: **the coverage of the full-tree charge by `Occ.cells` is false** (job 3 of sl-run-4).
sl-run-10 introduced the real tree of the search (`searchDr`, `asT`). The counterexample
below is about the charge of sl-run-3 to sl-run-9 by the full tree of the counts (`searchDrTree`),
which bounds `searchDr` (`searchDr_le_tree`). At a `violate`, `foldNodes` now charges zero search
visits. `RoomLedgerFold` proves coverage for the scan at both public entries.

At a `violate g es ty` whose operands are `k` distinct number literals, in any world and any frame:
- the place demands its `k` operands and nothing else (`demands_violate_iff`), so `asDem = k` and
  `asWitMax ≥ 3` (`asWit ≥ 3` at every place);
- `searchDrTree` is at least `5 * treeSize 3 k + k`, for every `Cr`, `Cost`
  (`searchDrTree_violate_ge`), and at least `21 * treeSize 3 k + k` when `Cost ≥ 16` (which
  `FoldStatic` asks, `hCostN`);
- the planner's cells of an occurrence of it with `F` frames, no operator around it and no abstract
  frame are `48 F + 19 k F + 4 total` (`cells_violate`), linear in `k`.
So `searchDrTree ≤ Occ.cells o` fails at `k = 4`, `F = 1`, `total = 0` (`coverTree_fails`:
`609 > 124`), and at every `F`, `total` for `k` large enough. The Rust adds no cell there at all:
`strict_fold` of a `violate` whose operands are values gives `Plain(true, ∅)` without a search
(astep.rs:575). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryAStep

open Lemma.Ir Lemma.Ir.Demand Lemma.Link.QuerySearch

/-- **Coverage of the full-tree charge fails (concrete)**: a `violate` of the four literals
`1, 2, 3, 4`, in any world and any frame, against the planner's cells of its occurrence at one
frame, total `0`, no list operator around it: `searchDrTree ≥ 609 > 124 = Occ.cells`, whatever
`Cr`, `Cost`. -/
theorem coverTree_fails (w : World) (A : Annotations) (N : Nat) (Cr Cost : Nat)
    (Φ : Ir.Frame) (g : Nat) (ty : Ty) (P : Program) (d : Nat) (W C : Room.Env) (pr : Bool)
    (hW : W.ops = []) :
    Room.Occ.cells P A N false
        ⟨d, W, C, .violate g (([1, 2, 3, 4] : List ℚ).map Expr.number) ty, .node 0 0 0 0 [], 1, [], pr⟩
      < searchDrTree w ⟨Φ, .violate g (([1, 2, 3, 4] : List ℚ).map Expr.number) ty⟩ Cr Cost := by
  have h := searchDrTree_violate_ge w Φ g [1, 2, 3, 4] ty Cr Cost (by decide) (by simp)
  rw [cells_violate P A N d W C g _ ty _ 1 pr hW]
  simp only [List.length_map, List.length_cons, List.length_nil, Ann.total] at h ⊢
  have ht : treeSize 3 4 = 121 := rfl
  rw [ht] at h
  omega

/-- **Coverage holds at `and`/`or`**: `drAS = |es| + 1` is within the planner's cells of any
occurrence of it with a frame. -/
theorem cover_junction (w : World) (A : Annotations) (N : Nat) (Cr Cost Dx Ck : Place → Nat)
    (Φ : Ir.Frame) (P : Program) (reg : Bool) (o : Room.Occ) (x : Expr) (es : List Expr)
    (hx : x = .and es ∨ x = .or es) (he : o.e = x) (hF : 1 ≤ o.F) :
    drAS w Cr Cost Dx Ck ⟨Φ, x⟩ ≤ Room.Occ.cells P A N reg o := by
  have hc := cells_junction_ge P A N reg o es (he ▸ hx) hF
  rcases hx with rfl | rfl <;> exact hc

end Lemma.Link.QueryAStep
