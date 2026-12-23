module

public import Proofs.Query.BodyBranch
public import Proofs.Query.SearchChecked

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

open WorldEnsure QueryDepthW

variable {w : Late.World} {A : Annotations} {look : Look} {target : outcome.Place}
    {seen : List Place} {R : Place → ARec} {τ : Place} {fixed : List outcome.Entry} {F : List Entry}

theorem MergeHost.body_next (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (site : lists.At) (id : Usize) (hn : WfExprs nodes) (hr : PlaceRep nodes h site.rho π)
    (hp : List.Forall₂ (PlaceRep nodes h) v.val πs)
    (hg : GatheredRep nodes h g a rs any)
    (few : rs.length + πs.length + 1 ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1)) (fin values : Bool)
    (hw : WfHeap nodes h)
    (S : SearchAt w A site.look h seen R site.place τ .Values (bodyFixed site id).val F)
    (same : nodes = site.look.ctx.program.exprs.nodes.val)
    (space : ∀ dst, (∀ κ, Lemma.Size.NodeGrow S.loop site.look site.place κ →
        Lemma.Size.Grew S.loop.heap0 (Lemma.Size.treeCost S.loop κ) dst) →
        6 * dst.cells.val.length ≤ bound)
    (search : values = true → try_search (SearchBuffer.Blanket host) (SearchStep.Blanket host)
        h site.look site.place .Values (bodyFixed site id) (alloc.vec.Vec.new outcome.Place) state
        ⦃ MatchedSearch m live prior S.loop site.look site.place (alloc.vec.Vec.new outcome.Place) .Values (bodyFixed site id) ⦄)
    (ordinary : values = true → ∀ r dst ms,
        directSearch h site.look site.place .Values (bodyFixed site id)
          (alloc.vec.Vec.new outcome.Place) = ok (r,dst,ms) →
        SearchPost S.loop (alloc.vec.Vec.new outcome.Place)
        (r,dst,ms) → bodyAnswer site.rho v g fin more r dst ⦃ post ⦄)
    (skip : values = false → (do
      if fin then
        let first ← Lemma.Link.QueryLists.directRead g site.rho
        let out ← Lemma.Link.QueryLists.directReadPlaces first v
        ok (core.result.Result.Ok (),h,out,more)
      else ok (core.result.Result.Ok (),h,g,more)) ⦃ post ⦄) :
    bodyNext host h site id v g more fin values state ⦃ BodyEnded m live prior post ⦄ := by
  cases values
  · specialize skip rfl
    cases fin
    · exact (spec_ok _).mpr (BodyEnded.now here paid ((spec_ok _).mp skip))
    · exact b.body_finish slots width here paid hn hw hr hp hg few room cells start bytes skip
  · exact b.body_run slots width paid hn hr hp hg few room cells start bytes fin S same
      space _ (search rfl) (ordinary rfl)

end Lemma.Ir.Execution
