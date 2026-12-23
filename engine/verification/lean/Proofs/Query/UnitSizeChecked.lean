module
public import Proofs.Query.DirectChildren
public import Proofs.Query.RuleUnits
public import Proofs.Query.WalkRowChecked
public import Proofs.Query.WalkInstanceWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists Lemma.Ir.QuerySimGiven Lemma.Link.WorldSupplies

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-- A unit read reserves a root frame before interning the size place.
    Both operations use the history of the same host. -/
theorem RecordHost.checked_size_read (b : RecordHost host m live word entry place flag record slot)
    (runtime : StrictHost host m live)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    {i e : Usize} {I : Instance} (hI : InstanceRep nodes heap i.val I)
    {measure u : Nat} (he : ExprRep nodes e.val (.sizeOf measure u))
    {own : IdSet} {T : Place → Prop} (ho : PlacesOf ps own T)
    (few : ps.length < bound) (space : heap.cells.val.length ≤ bound)
    (layout : RecordLayout m place flag record slot bound) (items : 65536 * 8 < 2 ^ (m.bits - 1)) :
    W.try_size_read (RecordBuffer.Blanket host) (eval.cells.FrameBuffer.Blanket host)
        heap i e own state ⦃ r =>
      WorldEnded m live prior Halt.Stop (Lemma.Link.WorldStorage.directSize W heap i e own)
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  obtain ⟨r,room,hr⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len heap.cells))
  unfold Lemma.Link.WorldStorage.directSize eval.query.world.World.try_size_read
  cases r with
  | Err reason =>
    simp only [room,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | Ok _ =>
  have hbig := usize_big
  have hlen : heap.cells.val.length ≤ heapRoom := by simpa using hr
  obtain ⟨⟨f,h1⟩,make,hg,hf⟩ := spec_imp_exists
    (kd_make_frame_spec heap i none I none A.known.wf (by omega) hI trivial)
  dsimp only at hg hf
  obtain ⟨xs,cx,next,frame⟩ := runtime.collect.single (length := 0)
    (d := .FrameRoot i none) b.width here paid trivial (by have := layout.room; omega) space make
  have fits := cx.layout layout.cells items
  rcases frame with ⟨write,active,pass⟩ | ⟨reason,write,stop⟩
  case inr =>
    simp only [room,eval.cells.FrameBuffer.Blanket.frame,eval.heap.Heap.try_frame,write,uncurry,
      query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact WorldEnded.stopped paid fits stop rfl
  simp only [room,eval.cells.FrameBuffer.Blanket.frame,eval.heap.Heap.try_frame,write,uncurry,
    Lemma_irEvalCellsFrameBuffer.frame,make,query.astep.lists.allocated,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨_,A1⟩ := A.grew hg
  have hp : PlaceRep nodes h1 {frame := f,expr := e} ⟨I.sizeFrame,.sizeOf measure u⟩ := ⟨hf,he⟩
  refine spec_bind (b.checked_insert_id active pass A1.known.core hp ho few layout) ?_
  rintro ⟨out,t,s,last⟩ ⟨ys,addresses,answer⟩
  dsimp only at answer
  simp only [uncurry,spec_ok]
  refine WorldEnded.prepend ?_ fits paid
  rcases answer with ⟨ready,granted,same⟩ | ⟨reason,rfl,stop,_⟩
  · refine .granted addresses ready granted ?_
    obtain ⟨⟨answer,v,j⟩,call,_⟩ := spec_imp_exists (insert_id_spec A1 hp ho)
    simp only [try_insert_eq,call,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    simp only [try_insert_eq,call,bind_ok,uncurry]
  · exact WorldEnded.stopped pass addresses stop rfl

end Lemma.Ir.Execution
