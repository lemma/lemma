module

public import Proofs.QueryOutcomeRankPrefix
public import Proofs.QueryDemand

/-! Part OE of goal 5, run 9: **every place that the query reaches is good** (`reached_good`), and
from it `ReadsGood` (`readsGood`, the premise `hRG` of OE run 8's `reached_made`) and `ReadsBelow`
(`readsBelow`, a premise of `reachedThrough_of`).

By induction on `Reaching`, as `OutcomeChain.reaching_made` without the frames: the entry
(`answer_good_*`); what a place demands (`demands_props`); a read after outcomes of the world
(`RankPrefix.readsAfter_rank`, the prefix form of `RankedWorld.step`); a canonical place
(`canon_props`); a walk to a root (`walk_props`); what `must` needs (`mustNeeds_props`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeReach

open Demand QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-- The places reached from a good place are good. -/
theorem reaching_good (E : Env w A L) {π₀ π : Place} (h0 : GoodP w A π₀)
    (h : Reaching w π₀ π) : GoodP w A π := by
  induction h with
  | entry => exact h0
  | demand _ hd ih => exact (demands_props E ih hd).1
  | reads _ hr ih => exact (RankPrefix.readsAfter_rank E.hyp ih hr).1
  | canon hch _ hc ih => exact (canon_props E hch hc).1.mpr ih
  | walk hch _ hm hw _ =>
    exact (walk_props E (toRoot_keys (meets_props E hch hm).1) hw).1
  | must _ hn ih => exact (mustNeeds_props E ih hn).1

/-- **Every place that the query reaches is good.** -/
theorem reached_good {π : Place} (h : Reached w A π) : GoodP w A π := by
  obtain ⟨c, L', es, e, hS, hw, hT, he, hr⟩ := h
  rcases hw with rfl | rfl
  · exact reaching_good (env_widening hS) (answer_good_widening hS _ hT e he) hr
  · exact reaching_good (env_accepting hS) (answer_good_accepting hS _ hT e he) hr

/-- **The reads after outcomes of the world at a reached place are good** (`ReadsGood` of
`QueryOutcomeChainReach.lean`, stated here as its body). -/
theorem readsGood : ∀ π σ, Reached w A π → ReadsAfter w π σ → GoodP w A σ :=
  fun _ _ hπ hr => (RankPrefix.readsAfter_rank_reached hπ (reached_good hπ) hr).1

/-- **`ReadsBelow` holds** in every world. -/
theorem readsBelow : ReadsBelow w A :=
  RankPrefix.readsBelow_of_good fun _ h => reached_good h

end OutcomeReach

end Lemma.Ir
