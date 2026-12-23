module

public import Proofs.Query.BodyMerge

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {a : ARep} {rs πs : List Place}
    {any : Bool} {v : Slice outcome.Place} {g : Gathered}

variable {post : BodyPostcondition} {more : MorePlaces} {rho : outcome.Place} {π : Place}

open WorldEnsure

/-- After a value search the decision to read the list also accounts for a
    final source that was joined before the search. -/
def bodyValue (host : storage.Storage M) (h : heap.Heap) (rho : outcome.Place)
    (ps : Slice outcome.Place) (g : Gathered) (fin : Bool) (hits : Gathered)
    (more : MorePlaces) (state : M) : Result (BodyReturn M) := do
  if hits.any then
    let (r,out,t) ← g.try_join_rep (table.IndexBuffer.Blanket host) hits.rep state
    match r with
    | .Err reason => ok (.Err (.Stop reason),h,out,more,t)
    | .Ok _ => bodyFinish host h rho ps out more t
  else if fin then bodyFinish host h rho ps g more state
  else ok (.Ok (),h,g,more,state)

theorem MergeHost.body_value (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (hr : PlaceRep nodes h rho π)
    (hp : List.Forall₂ (PlaceRep nodes h) v.val πs)
    (hg : GatheredRep nodes h g a rs any)
    {hits : Gathered} {B : ARep} (valid : RepRep nodes h hits.rep B)
    (space : 6 * h.cells.val.length ≤ bound)
    (few : rs.length + πs.length + 1 ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) (fin : Bool)
    (ordinary : (do
      let (joined,gives) ← if hits.any then do
          let merged ← Lemma.Link.QueryLists.directJoinRep g hits.rep
          ok (merged,true)
        else ok (g,fin)
      if gives then
        let first ← Lemma.Link.QueryLists.directRead joined rho
        let out ← Lemma.Link.QueryLists.directReadPlaces first v
        ok (core.result.Result.Ok (),h,out,more)
      else ok (core.result.Result.Ok (),h,joined,more)) ⦃ post ⦄) :
    bodyValue host h rho v g fin hits more state ⦃ BodyEnded m live prior post ⦄ := by
  unfold bodyValue
  cases flag : hits.any
  · cases fin <;> simp only [flag,Bool.false_eq_true,↓reduceIte,bind_ok,uncurry,spec_ok] at ordinary ⊢
    · exact BodyEnded.now here paid ordinary
    · exact b.body_finish slots width here paid hn hw hr hp hg few room cells start bytes ordinary
  · simp only [↓reduceIte]
    refine b.body_join (more := more) width here paid hw hg valid space room cells start
      (by intros; rfl) ?_
    intro out t xs C active grants rep join
    simp only [flag,↓reduceIte,join,bind_ok,uncurry] at ordinary
    exact b.body_finish slots width active grants hn hw hr hp rep few room cells start bytes ordinary

end Lemma.Ir.Execution
