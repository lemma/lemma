module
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

set_option maxHeartbeats 1600000 in
/-- Growing a frame, recalling an application, extending its path and
    publishing matching children form one sequence of reservations. -/
theorem RecordHost.walk_app_children (b : RecordHost host m live word entry place flag record slot)
    (runtime : StrictHost host m live) (slots : SlotsAt eval.query.world.Reached host m live stride)
    (here : live state prior) (paid : Passed m prior)
    (hS : Setup c c.ann) (hrep : c.Fits)
    (A : WorldEnsure.At nodes c (wide c) R E id.val π pi W heap ps)
    (hfit : WorldEnsure.Fit heap 64) (hnl : ¬ LeafW (c.widening c.ann) π)
    {P : Key} {I : Instance} {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs)
    {s : eval.query.world.Reached} (hs : InstanceRep nodes heap s.«instance».val I)
    {S0 : Place → Prop} (hr : PlacesOf ps s.reads S0) {n : Usize} {nl : Nat} (hn : NatRep n nl)
    (few : ps.length + 1 < bound) (space : heap.cells.val.length + 2 ≤ bound)
    (layout : RecordLayout m place flag record slot bound) (budget : ReadBudget W ps R bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1)) (bytes : bound * stride.val < 2 ^ (m.bits - 1)) :
    try_app_children (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      (steps.ApplicationBuffer.Blanket host) (eval.cells.FrameBuffer.Blanket host)
      (plan.typing.Slot.Blanket _ host) W heap s n state ⦃ r => ReadEnded m live prior
        (try_app_children Lemma_irEvalQueryWorldRecordBuffer directIds
          Lemma_irEvalStepsApplicationBuffer Lemma_irEvalCellsFrameBuffer
          (Lemma_irPlanTypingSlot _) W heap s n ()) r ⦄ := by
  obtain ⟨d,definition,hd⟩ := spec_imp_exists (gv_instance_definition hs)
  obtain ⟨o,lookup,ho⟩ := spec_imp_exists (application_at_spec hS hrep A d n)
  rw [hd.1,hn.1] at ho
  unfold ReadEnded try_app_children
  simp only [definition,lookup,bind_ok]
  cases o with
  | none =>
    simp only [uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | some oe =>
  obtain ⟨o,e⟩ := oe
  obtain ⟨l,x,hol,hex,hev⟩ := ho
  obtain ⟨⟨f,h1⟩,make,hg1,hf⟩ := spec_imp_exists
    (kd_make_frame_spec heap _ o I l A.known.wf (hfit.room (by omega)) hs hol)
  dsimp only at hg1 hf ⊢
  obtain ⟨xs,cx,u,frame⟩ := runtime.collect.single (length := 0)
    (d := .FrameRoot s.«instance» o) b.width here paid trivial (by have := layout.room; omega)
    (show heap.cells.val.length ≤ bound by omega) make
  have a := cx.layout layout.cells items
  rcases frame with ⟨write,active,pass⟩ | ⟨reason,write,stop⟩
  case inr =>
    simp only [eval.cells.FrameBuffer.Blanket.frame,eval.heap.Heap.try_frame,write,uncurry,
      query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,from_halt,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  simp only [eval.cells.FrameBuffer.Blanket.frame,eval.heap.Heap.try_frame,write,uncurry,
    Lemma_irEvalCellsFrameBuffer.frame,make,query.astep.lists.allocated,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨M1,A1⟩ := A.grew hg1
  have hp : PlaceRep nodes h1 {frame := f,expr := e} ⟨I.frameOf l,x⟩ := ⟨hf,hex⟩
  have hleaf := app_leaf hS hi hev
  refine spec_bind (b.checked_recall active pass A1.known.toOpen hp (by omega) layout
    (fun j => budget j _)) ?_
  rintro ⟨decision,W1,u1⟩ ⟨ys,cy,read⟩
  dsimp only at read ⊢
  rcases read with ⟨active1,pass1,same1⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.prepend (.stopped pass cy stop rfl) a paid
  have first := recall_spec A1 hp (below_leaf hnl (Late.goodP_whole.mpr hleaf.1) hleaf.2
    (reach_within hS hi _ _ _))
  rw [same1,spec_ok] at first
  simp only [try_recall_eq,same1,uncurry,bind_ok]
  cases decision with
  | Err err =>
    simp only [from_halt,uncurry,bind_ok,spec_ok]
    exact WorldEnded.prepend (.granted cy active1 pass1 rfl) a paid
  | Ok val =>
  obtain ⟨ps1,n1,M2,K2,hrec⟩ := first
  dsimp only at M2 K2 hrec
  have grow1 := recall_growth A1.known.core hp same1
  rw [K2.core.finishedLen] at grow1
  obtain ⟨base,baseRun,hbase⟩ := spec_imp_exists (gv_instance_path (heapExtends_instance hg1.1 hs))
  obtain ⟨⟨path,h2⟩,push,hg2,hkey⟩ := spec_imp_exists
    (Apply.path_push_grew (Machine.gvInternAt_of A.exprs) (s := .Application n) (g := .application nl)
      hg1.2.1 ((hfit.grew hg1).room (by omega)) hbase hn)
  dsimp only at hg2 hkey
  have size := hg1.2.2.1
  obtain ⟨zs,cz,u2,extended⟩ := runtime.collect.single (length := 0)
    (d := .PathPush base (.Application n)) b.width active1 pass1 trivial
      (by have := layout.room; omega) (show h1.cells.val.length ≤ bound by omega) push
  have bill := cz.layout layout.cells items
  rcases extended with ⟨extend,active2,pass2⟩ | ⟨reason,extend,stop⟩
  case inr =>
    simp only [bind_ok,baseRun,steps.ApplicationBuffer.Blanket.extend,eval.heap.Heap.try_path_push,
      extend,uncurry,from_halt,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend (.stopped pass1 bill stop rfl) cy pass) a paid
  simp only [bind_ok,baseRun,steps.ApplicationBuffer.Blanket.extend,eval.heap.Heap.try_path_push,
    extend,uncurry,Lemma_irEvalStepsApplicationBuffer.extend,push]
  obtain ⟨M3,A3⟩ := (A1.next M2 K2).grew hg2
  have rep := WorldMono.repRep_mono hg2.1 hrec.1.1
  have large := hg2.2.2.1
  refine spec_bind (b.merge.walk_instances b.width active2 pass2 hg2.2.1 rep
    (by omega) layout.cells) ?_
  rintro ⟨decision,u3⟩ (⟨js,rfl,⟨ws,cw,active3,pass3⟩,direct,paths,limit⟩ |
    ⟨reason,rfl,ws,cw,stop⟩)
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend (WorldEnded.prepend
      (.stopped pass2 cw stop rfl) bill pass1) cy pass) a paid
  simp only [uncurry,bind_ok,direct]
  refine spec_bind (b.checked_rule_id active3 pass3 A3.known.core (heapExtends_place hg2.1 hp)
    (by omega) layout) ?_
  rintro ⟨decision,W2,u4⟩ ⟨vs,cv,ruled⟩
  dsimp only at ruled ⊢
  rcases ruled with ⟨active4,pass4,same2⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend (WorldEnded.prepend (WorldEnded.prepend
      (.stopped pass3 cv stop rfl) cw pass2) bill pass1) cy pass) a paid
  simp only [try_rule_eq,same2,uncurry,bind_ok]
  cases decision with
  | Err err =>
    simp only [from_halt,uncurry,bind_ok,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend (WorldEnded.prepend (WorldEnded.prepend
      (.granted cv active4 pass4 rfl) cw pass2) bill pass1) cy pass) a paid
  | Ok pid =>
  obtain ⟨ids,idsRep,valid,-⟩ := hr
  have count := (nodup_lt_length idsRep.2.1 valid).trans_lt (show ps.length < bound by omega)
  simp only [matching_applications,bind_ok]
  refine spec_bind (b.merge.walk_matches slots b.width active4 pass4 (s := s) idsRep pid path
    (js := alloc.vec.Vec.deref js) (by rwa [deref_val]) (by simp; omega) count layout.room
    layout.cells layout.start bytes) ?_
  rintro ⟨decision,out,u5⟩ ⟨bs,cb,result⟩
  dsimp only at result ⊢
  rcases result with ⟨ready,through,same⟩ | ⟨reason,rfl,stop,-⟩
  · obtain ⟨⟨r,dst,⟨⟩⟩,run,last⟩ := (bind_eq_ok ..).mp same
    cases ok_injective last
    cases decision <;> simp only [run,uncurry,bind_ok,from_halt,spec_ok] <;>
      exact WorldEnded.prepend (WorldEnded.prepend (WorldEnded.prepend (WorldEnded.prepend
        (WorldEnded.prepend (WorldEnded.granted cb ready through rfl) cv pass3) cw pass2) bill pass1) cy pass) a paid
  · simp only [uncurry,bind_ok,from_halt,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend (WorldEnded.prepend (WorldEnded.prepend
      (WorldEnded.prepend (WorldEnded.stopped pass4 cb stop rfl) cv pass3) cw pass2) bill pass1) cy pass) a paid

end Lemma.Ir.Execution
