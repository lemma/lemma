module

public import Proofs.Query.BodyPayment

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

/-- The two writes common to all nonempty results, with the list read first. -/
def bodyFinish (host : storage.Storage M) (h : heap.Heap) (rho : outcome.Place)
    (ps : Slice outcome.Place) (g : Gathered) (more : MorePlaces) (state : M) :
    Result (BodyReturn M) := do
  let (r,first,t) ← g.try_read (table.IndexBuffer.Blanket host)
    (plan.typing.Slot.Blanket outcome.Place host) rho state
  match r with
  | .Err reason => ok (.Err (.Stop reason),h,first,more,t)
  | .Ok _ =>
    let (r,out,u) ← lists.try_read_places (table.IndexBuffer.Blanket host)
      (plan.typing.Slot.Blanket outcome.Place host) first ps t
    match r with
    | .Err reason => ok (.Err (.Stop reason),h,out,more,u)
    | .Ok _ => ok (.Ok (),h,out,more,u)

theorem MergeHost.body_finish (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (hr : PlaceRep nodes h rho π)
    (hp : List.Forall₂ (PlaceRep nodes h) v.val πs)
    (hg : GatheredRep nodes h g a rs any)
    (few : rs.length + πs.length + 1 ≤ bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (bytes : bound * place.val < 2 ^ (m.bits - 1))
    (ordinary : (do
      let first ← Lemma.Link.QueryLists.directRead g rho
      let out ← Lemma.Link.QueryLists.directReadPlaces first v
      ok (core.result.Result.Ok (),h,out,more)) ⦃ post ⦄) :
    bodyFinish host h rho v g more state ⦃ BodyEnded m live prior post ⦄ := by
  unfold bodyFinish
  refine GatherResult.then_body (h := h) (more := more)
    (b.gather_read slots width here paid hn hw hg hr (by omega) room cells start bytes)
    paid (by intros; rfl) ?_
  intro first t xs active pass read
  have sem := gathered_read_spec hn hw hg hr (by omega)
  rw [read,spec_ok] at sem
  refine GatherResult.then_body (h := h) (more := more)
    (b.read_bodies slots width active pass hn hw hp sem.1 (by split <;> simp_all only [List.length_append,List.length_cons,List.length_nil] <;> omega)
      room cells start bytes) pass (by intros; rfl) ?_
  intro out u ys active' pass' reads
  rw [read,bind_ok,reads,bind_ok,spec_ok] at ordinary
  exact (spec_ok _).mpr (BodyEnded.now active' pass' ordinary)

end Lemma.Ir.Execution
