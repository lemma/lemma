module

public import Proofs.QueryOutcomeChainReachHold
public import Proofs.QueryOutcomeChainBelow

/-! Part OE of goal 5, run 18: **`ChainSlots` and `WorldDepth` from Claim B alone**
(`chainSlots_of_frames`, `worldDepth_of_frames`).

The reached frames satisfy `provCheckW` (`reachedHoldW`); the elements of good places nest only frames
whose levels are below them, in every ranked world (`elemsBelow_of_ranked`, run 15b), so in the world
of a reached place and in the widening world of every setup (`elemsBelowWiden`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeReach

open OutcomeChain

variable {w : World} {A : Annotations}

/-- **`ElemsBelowWiden` holds**: `ElemsBelow` at the good places of the widening world of every
setup (`elemsBelow_of_ranked` in that world). -/
theorem elemsBelowWiden : ElemsBelowWiden w A :=
  fun c' L' hS' _ κ hg => elemsBelow_of_ranked (QueryDepthW.Rank.ranked_widening hS' (chOf c' A L')) κ hg

/-- **Part 2 of `ChainSlots`, with no premise.** -/
theorem chainNoFork_reached : ChainNoFork w A := by
  intro π M rs o hπ hel hch hs hv
  obtain ⟨L, H⟩ := RankPrefix.reached_hyp hπ
  exact chainNoFork_ofW (chainProvW_of_hold reachedHoldW)
    (elemsBelow_of_ranked (QueryDepthW.Rank.ranked_world H)) elemsBelowWiden π M rs o hπ hel hch hs hv

/-- **`ChainSlots` from Claim B** (`ChainFrames`) alone. -/
theorem chainSlots_of_frames (hB : ChainFrames w A) : ChainSlots w A :=
  chainSlots_of chainNoFork_reached hB

/-- **`WorldDepth` from Claim B** (`ChainFrames`) alone. -/
theorem worldDepth_of_frames (hB : ChainFrames w A) : WorldDepth w A :=
  worldDepth_of_chainSlots (chainSlots_of_frames hB)

end OutcomeReach

end Lemma.Ir
