module
public import Proofs.Query.DirectOperators
public import Proofs.Query.SizeKeyRows
public import Proofs.Query.DirectAndOr

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.eval Lemma.eval.query.astep Lemma.Link.QueryTable
open Lemma.plan.occurrences.Direct.Insts

def readTop (p : outcome.Place) (ps : Slice outcome.Place) : Result AResult := do
  let g ← Lemma.Link.QueryLists.directNew
  let r ← directTop
  let joined ← Lemma.Link.QueryLists.directJoinRep g r
  let first ← Lemma.Link.QueryLists.directRead joined p
  let out ← directReadPlaces first ps
  out.into_result

theorem direct_read_top (p : outcome.Place) (ps : Slice outcome.Place) :
    lists.top_reading directIds (Lemma_irPlanTypingSlot outcome.Place) p ps () = (do
      let out ← readTop p ps
      ok (.Ok out,())) := by
  unfold lists.top_reading readTop
  simp only [direct_gather,direct_violation,blankViolation,direct_join,direct_read,
    Lemma.Size.direct_body_reads,Std.bind_assoc,uncurry,bind_ok,lists.allocated,
    core.result.Result.Insts.CoreOpsTry.branch,↓reduceIte]

end Lemma.Link.QueryLists
