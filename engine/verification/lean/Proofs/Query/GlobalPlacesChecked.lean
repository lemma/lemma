module
public import Proofs.Query.GlobalDirect
public import Proofs.Query.GlobalStartChecked
public import Proofs.Query.GlobalCollect
public import Proofs.Query.GlobalSiteChecked
public import Proofs.Query.SizeGlobalWalk
public import Proofs.Query.GlobalReads

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure WorldStorage
open plan.occurrences.Direct.Insts QuerySearch Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride pair way : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec}
    {id : Usize} {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Link.PathsSpec

open Globals

open Aeneas.Std.ControlFlow

variable {C : Caps} {ctx : context.Ctx} {S : Start} {P fee g : Nat} {rt : Rate}

variable {setSize edgeSize : Usize}

open Lemma.Link.Lists TableSpec
set_option maxHeartbeats 6000000 in
theorem WalkHost.unit_places {header edge : Usize} (sites : SiteHost host m live word entry header edge)
   (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (sets : SlotsAt IdSet host m live setSize) (edges : SlotsAt StepE host m live edgeSize)
    (setBytes : bound * setSize.val < 2 ^ (m.bits - 1))
    (edgeBytes : bound * edgeSize.val < 2 ^ (m.bits - 1))
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    (hm : Late.MadeP (wide c) c.ann S π) (hnl : ¬ LeafW (c.widening c.ann) π)
    {d l : Nat} {units : Slice (Usize × Usize × Usize)}
    (hu : UnitsOk c d l units.val)
    (hg : globalChildren C units.val.length ≤ g)
    (capacity : C.walk + g ≤ bound) (allEdges : C.walk * g ≤ bound)
    {state : M} {prior : List Event} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    (R : Rest C ctx nodes c S W heap ps) (hπ : ps[id.val]? = some π) (hpi : PlaceRep nodes heap pi π)
    (kind : W.kind = .Widening)
    (space : 18 * (owed c S P rt (fee + g) W heap ps + unitAdds C g + 1) + 1 ≤ bound) :
    W.try_unit_places (RoundBuffer.Blanket host) (query.graph.UnitSites.Blanket host)
        (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) heap units state ⦃ r =>
      WorldEnded m live prior _root_.id (WorldStorage.unitPlaces W heap units)
        (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  obtain ⟨es,t0,t1,leads,e1,e2,e3,e4,hL⟩ :=
    unit_leads V.setup V.rep R.rep.ctx R.rep.wfCtx hu
  have env := RoomUnit.vEnv_of_rep R.rep.ctx R.rep.wfCtx V.rep V.setup.planned.hshaped
  obtain ⟨ws,fit,v0,status⟩ :=
    sites.unit_sites here paid env V.rep.2.1 V.setup.planned.hshaped e1 e2
  unfold WorldStorage.unitPlaces eval.query.world.World.try_unit_places
  rcases status with ⟨start,live0,pass0⟩ | ⟨start,denied⟩
  case inr =>
    simp only [start,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid fit (reason := .Refused) denied rfl
  refine WorldEnded.after_writes fit paid ?_
  simp only [start,Lemma_irEvalQueryGraphUnitSites.unit_sites,e1,e2,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,alloc.vec.Vec.deref_mut,lift,e3]
  rw [show ({ slice := t1.slice } : alloc.vec.Vec Bool) = t1 from rfl]
  obtain ⟨check,test,room⟩ := spec_imp_exists (Lemma.Machine.room_spec heap.cells.len)
  simp only [e4,bind_ok,test]
  cases check with
  | Err reason =>
    simp only [WorldId.from_err,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using live0)
      (by simpa using pass0) rfl
  | Ok _ =>
  have cells : heap.cells.val.length ≤ heapRoom := by simpa using room
  have small := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := fee + g) W heap ps
  have few : heap.cells.val.length < bound := by unfold held at small; omega
  have big := usize_big
  have wf : WfExprs nodes := by rw [← R.rep.nodesEq]; exact R.rep.wfCtx.1.1
  obtain ⟨root,h1,made,ext,len,valid,rep,compact⟩ := Lemma.Machine.make_instance_small
    (Lemma.Machine.gvInternAt_of wf) R.wf (by omega) R.rep.small env.prog.2.2
    (show PathRep heap (0#usize).val [] from .nil R.wf.1)
  have built := made
  unfold eval.cells.make_instance at built
  obtain ⟨xs,bill,u,result⟩ := b.runtime.arguments.complete (bound := bound) (length := 0)
    b.records.width live0 pass0 (by omega) (by omega) R.wf.inv.few.2.2.2.2.1
    (by simp [deref_val]) (instance_payload _ 0#usize (alloc.vec.Vec.new eval.heap.Arg).deref) built
  have argBytes : 65536 * 16 < 2 ^ (m.bits - 1) := by
    rw [b.records.width]
    rcases System.Platform.numBits_eq with t | t <;> simp [Usize.numBits,t]
  have ax := bill.layout layout.arrays.cells (by simpa using argBytes)
  rcases result with ⟨made1,active,pass⟩ | ⟨reason,call,stop⟩
  case inr =>
    simp only [eval.steps.ApplicationBuffer.Blanket.instance,eval.heap.Heap.try_instance,
      call,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped pass0 ax stop rfl
  simp only [eval.steps.ApplicationBuffer.Blanket.instance,eval.heap.Heap.try_instance,
    Lemma_irEvalStepsApplicationBuffer.instance,made,made1,uncurry,bind_ok,Std.bind_assoc]
  refine WorldEnded.after_writes ax pass0 ?_
  obtain ⟨kt,init,empty,wfkt⟩ := spec_imp_exists TableSpec.new_spec
  have indexFit := (MergeWrites.start (bound := bound) b.records.merge.wordSize).layout
    layout.arrays.cells layout.arrays.start
  obtain ⟨u1,⟨idx,active1,pass1⟩ | ⟨reason,idx,bytes,denied⟩⟩ :=
    checked_new_index b.records.merge.slots active pass b.records.width init
  case inr =>
    simp only [table.IndexBuffer.Blanket.index,idx,uncurry,bind_ok,WorldId.from_err,spec_ok]
    refine WorldEnded.stopped pass indexFit (reason := reason) ?_ rfl
    rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  simp only [table.IndexBuffer.Blanket.index,Lemma_irEvalTableIndexBuffer.index,idx,init,uncurry,bind_ok]
  refine WorldEnded.after_writes indexFit pass ?_
  obtain ⟨ys,ay,u2,⟨v,set,push,one,active2,pass2⟩ | ⟨reason,set,stop⟩⟩ :=
    b.records.root_word layout.arrays active1 pass1 (by omega) root
  case inr =>
    simp only [set,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped pass1 ay stop rfl
  simp only [set,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok]
  refine WorldEnded.after_writes ay pass1 ?_
  have ix : Indexed kt [] := ⟨wfkt,by simp [empty],by simp [empty]⟩
  let blank : GlobalWalk := ⟨alloc.vec.Vec.new _,kt,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩
  obtain ⟨zs,az,u3,added⟩ := b.records.child_index layout.arrays active2 pass2 blank root ix
    (by simp [blank,alloc.vec.Vec.new]) (by simp [blank,alloc.vec.Vec.new]; omega)
  rcases added with ⟨ok1,t,insert,call,active3,pass3,single⟩ | ⟨reason,call,stop⟩
  case inr =>
    change kt.try_insert host (root,0#usize,0#usize) 0#usize u2 = _ at call
    simp only [table.IndexBuffer.Blanket.remember,call,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped pass2 az stop rfl
  change kt.try_insert host (root,0#usize,0#usize) 0#usize u2 = _ at call
  change kt.insert (root,0#usize,0#usize) 0#usize = _ at insert
  simp only [table.IndexBuffer.Blanket.remember,Lemma_irEvalTableIndexBuffer.remember,
    call,insert,uncurry,bind_ok]
  refine WorldEnded.after_writes az pass2 ?_
  have R1 := R.longer ext valid compact
  have first : owed c S P rt (fee + g) W h1 ps ≤ owed c S P rt (fee + g) W heap ps + 1 := by
    unfold owed wideDue held; omega
  have startInv := root_queue (d := d) (l := l) (ps := ps) (c := c) (root := root) single one rep
  refine spec_bind (b.global_walk layout sets edges setBytes edgeBytes V visit hm hnl hu hL hg capacity allEdges
    active3 pass3 R1 hπ (heapExtends_place ext hpi) _ startInv.index startInv.insts rfl rfl
    (by unfold unitAdds at space; omega)) ?_
  rintro ⟨r,W2,h2,gw,u4⟩ ⟨us,au,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active4,pass4,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,_root_.id,WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.stopped pass3 au stop rfl
  obtain ⟨⟨_,_,_,_,⟨⟩⟩,run,last⟩ := (bind_eq_ok ..).mp same
  cases ok_injective last
  simp only [run,uncurry,bind_ok]
  cases r with
  | Err reason =>
    simp only [WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.granted au active4 pass4 rfl
  | Ok _ =>
  refine WorldEnded.after_writes au pass3 ?_
  have walk := global_walk_spec V.setup V.rep V.step R1.rep kind valid hπ
    (heapExtends_place ext hpi) (Late.goodP_whole.mp hm.1) hnl hu hL startInv
  rw [run,spec_ok] at walk
  obtain ⟨ps2,rep2,-,inv⟩ := walk
  dsimp only at rep2 inv
  have estimate := post_iff.mp (global_walk_owed V R1 hπ (heapExtends_place ext hpi)
    hm hnl hu hL hg startInv.index startInv.insts rfl) _ run
  obtain ⟨ps3,R3,remaining,-⟩ := estimate.2 _ rfl
  dsimp only at R3 remaining
  have low := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := fee + g) W2 h2 ps3
  have size : 2 * ps2.length ≤ bound := by
    have length := rep2.table.1.length_eq
    unfold unitAdds at space
    unfold held at low
    omega
  have members := met_length V R3.wf hm inv.index.nodup inv.insts
  have seed := (MergeWrites.empty (bound := bound)).layout layout.arrays.cells layout.arrays.start
  obtain ⟨u5,⟨s0,new,active5,pass5,empty0⟩ | ⟨reason,new,stop⟩⟩ :=
    b.records.merge.empty_decision b.records.width active4 pass4
  case inr =>
    simp only [new,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped pass4 seed stop rfl
  have blank0 := idSet_new_spec
  rw [empty0,spec_ok] at blank0
  simp only [new,direct_new_ids,empty0,uncurry,bind_ok,Std.bind_assoc]
  refine WorldEnded.after_writes seed pass4 ?_
  obtain ⟨reads,marks,dst,wanted,gather,kept,parents,steps,targets⟩ :=
    collection_inputs inv rep2.placesRoom (PlacesOf.empty blank0)
  refine spec_bind (b.records.own_places layout.arrays active5 pass5 gw.own.deref s0
    (alloc.vec.Vec.new Bool) 0#usize reads (by simp [deref_val,alloc.vec.Vec.new,inv.done]; omega)
    ⟨_,PlacesOf.empty blank0⟩ size rep2.placesRoom) ?_
  rintro ⟨r6,t6,u6⟩ ⟨vs,av,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active6,pass6,eq⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,_root_.id,WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.stopped pass5 av stop rfl
  unfold try_own_reads at gather
  rw [gather,bind_ok] at eq
  cases ok_injective eq
  simp only [try_own_reads,gather,uncurry,bind_ok,parents]
  refine WorldEnded.after_writes av pass5 ?_
  have targetVal : (alloc.vec.Vec.deref { slice := wanted }).val = wanted.val := by
    simp [alloc.vec.Vec.deref]
    rfl
  refine spec_bind (b.records.edge_reads layout.arrays active6 pass6 gw.steps.deref
    (alloc.vec.Vec.deref {slice := wanted}) dst 0#usize steps (by rw [targetVal]; exact targets) kept size rep2.placesRoom) ?_
  rintro ⟨r7,t7,u7⟩ ⟨ts,atEnd,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active7,pass7,eq⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,_root_.id,WorldId.from_err,bind_ok,spec_ok]
    exact WorldEnded.stopped pass6 atEnd stop rfl
  obtain ⟨⟨_,_,⟨⟩⟩,read,last⟩ := (bind_eq_ok ..).mp eq
  cases ok_injective last
  cases r7 <;> simp only [try_step_reads,read,WorldId.from_err,uncurry,bind_ok,spec_ok] <;>
    exact WorldEnded.granted atEnd active7 pass7 rfl

end Lemma.Ir.Execution
