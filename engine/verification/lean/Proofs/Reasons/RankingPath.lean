module
public import Proofs.Plan.RankingFinal
public import Proofs.Reports.ScopeOf
public import Proofs.Plan.ScopeBase
public import Proofs.Reasons.RankingKids

/-! The items of the walk of `rank_paths` (`engine/src/core/plan/ranking_reasons.rs`):
the node of the walk that stands for a position `RPos`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The node of the walk stands for the position of the Lean: its item for the expression, the
evidence, and a tree of its shape, the scope and the operands; its path and its bit of the names. The positions
have at most `nodeLimit` nodes and binders and operands and path together. -/
def WRep (P : Program) (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (w : plan.ranking_reasons.Walked) (p : RPos) : Prop :=
  RkItemRep P rp ra w.item ⟨p.e, p.Γ, p.ops, p.a, p.t⟩ ∧ w.path.val.map (·.val) = p.path ∧
    w.named = p.named

/-- The binders, the operands and the path of the position, with the nodes of its evidence, are at
most `S`. -/
def RPos.Within (S : Nat) (p : RPos) : Prop :=
  p.Γ.binders.length + p.t.size ≤ S ∧ p.ops.length + p.t.size ≤ S ∧ p.path.length + p.t.size ≤ S

end Lemma.Link
