module
public import Proofs.Query.Contract

/-! The graph `⟨2, [], [1]⟩` of the review of the theorems: two nodes, no edge, and the node `1`
as an end. Its end is between its nodes and it spells no key (`isolated_spells_nothing`), so a
test for "no key is needed" that reads the ends answers wrongly on it. The contract of `query`
(`QueryGood`) excludes it as the needed graph: no pair of graphs whose needed graph stands for it
meets the contract (`isolated_not_needed`), because the needed graph of the contract has no end
when it spells no key. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Review

open Lemma.Ir Lemma.Link

/-- The graph of the review: two nodes, no edge, the node `1` as an end. -/
def isolated : KeyGraph := ⟨2, [], [1]⟩

/-- The graph of the review spells no key. -/
theorem isolated_spells_nothing : ∀ k, ¬ isolated.Spells k := by
  intro k hit
  cases hit with
  | stop h => simp [isolated] at h
  | edge h _ _ => simp [isolated] at h

/-- No pair of graphs whose needed graph stands for the graph of the review meets the contract of
`query`. -/
theorem isolated_not_needed {c : Ctx} {π : Place}
    {g : eval.query.graph.KeyGraph × eval.query.graph.KeyGraph}
    (h : decodeGraph g.1 = isolated) : ¬ QueryGood c π g := by
  intro good
  have hnil : g.1.ends.val = [] := good.2.2.2.2.mpr fun k hk => by
    rw [h] at hk
    exact isolated_spells_nothing k hk
  have hends : (decodeGraph g.1).ends = [] := by simp [decodeGraph, hnil]
  rw [h] at hends
  exact absurd hends (by decide)

end Lemma.Review
