module
public import Proofs.Plan.ResolutionWrites
public import Proofs.Reasons.RankOperands

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.DiscoveryWriter

open plan.reports

abbrev RankItems := alloc.vec.Vec plan.ranking.Item

/-- Borrow the root and reserve one slot per descendant. The queue
retains consumed slots, so its growth depends on the full prefix. -/
theorem Checks.rankItem (queue : RankItems) (item : plan.ranking.Item)
    (room : queue.val.length < Usize.max) (bound : queue.val.length < nodeLimit) :
    ∃ out, Checks (fun inst state => inst.rank_item state queue item) out ∧
      out.val = queue.val ++ [item] := by
  exact Checks.enqueue queue item room bound _ InferenceLayout.rankingQueue InferenceLayout.rankingItem
    (fun _ fits => fits.rankingSize) (by simp) rfl (by intros; rfl) (fun physical h => physical.rankingQueue queue h)
    (fun physical h => physical.rankingQueue queue h)

/-- The child inherits its parent's operand ranks. The body of a list
operator additionally owns the pair for its operand. -/
theorem Checks.rankOps (source target : RankPairs) (head : Option (Usize × Usize))
    (copied : plan.ranking.copy_ops (alloc.vec.Vec.new _) source.deref head = ok target)
    (contents : target.val = head.toList ++ source.val)
    (bound : target.val.length ≤ nodeLimit) :
    Checks (fun inst state => inst.rank_ops state source.deref head) target := by
  refine Checks.fixed ?_ (fun layout => ⟨layout.rankOperands target.val.length,?_,?_⟩)
  · simp [plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.rank_ops,copied]
  · refine ⟨?_,by simp⟩
    intro fits
    exact BinderLayout.fresh (bound.trans (min_le_left _ _)) (fits.pairSize.trans (by decide))
  · intro M host m live state prior physical here passed
    exact checked_rank_ops (storage := host) (bytes := layout.rankPair.val) source target head
      copied contents (fun _ => ⟨_,rfl,physical.operandsCopy⟩) here passed physical.width

end Lemma.Link.SC.DiscoveryWriter
