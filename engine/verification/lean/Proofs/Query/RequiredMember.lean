module
public import Proofs.Query.RequiredHost
public import Proofs.Query.RequiredSets
public import Proofs.Query.WalkAppChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row stride : Usize}
    {bound : Nat} {ms : Requireds} {Z : Option Sizes} {nodes : List ir.program.Node}
    {c : Ctx} {dp : Option Nat} {S : Place → Set Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

open Lemma.Link.Lists WorldEnsure

/-- Adding a member may first intern a frame and then append its place.
    Both writes use the same host and denial at either point ends the call. -/
theorem RequiredHost.add_member_run (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1)) (hW : WState Z nodes c dp W heap ps)
    {out : alloc.vec.Vec eval.outcome.Place} {j l : Usize} {J : Instance} {ln : Nat}
    (hJ : InstanceRep nodes heap j.val J) (hl : NatRep l ln)
    (cells : heap.cells.val.length ≤ bound) (space : out.val.length < bound)
    (here : live state prior) (paid : Passed m prior) :
    add_member (RequiredBuffer.Blanket host) W.ctx heap out j l state ⦃ r =>
      WorldEnded m live prior id
        (do let (a,t,v,_) ← add_member Lemma_irEvalQueryMachineRequiredBuffer W.ctx heap out j l ()
            ok (a,t,v)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ∧ r.2.1.cells.val.length ≤ heap.cells.val.length + 1 ⦄ := by
  obtain ⟨d,definition,-⟩ := spec_imp_exists (gv_instance_definition hJ)
  obtain ⟨o,member_call,-⟩ := spec_imp_exists
    (Lemma.Link.given_member hW.env.agree.prog hW.env.agree.tables d l)
  simp only [add_member,definition,member_call,bind_ok]
  cases o with
  | none =>
    simp only [uncurry,bind_ok,spec_ok]
    refine ⟨?_,Nat.le_succ _⟩
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | some member =>
  have room := b.layout.room
  obtain ⟨f,heap1,frame,ext,len,-⟩ :=
    Machine.make_frame_small (Machine.gvInternAt_of hW.exprs) hW.wf (by omega) hW.small
      hJ (o := some l) (ol := some ln) hl
  obtain ⟨xs,cx,u,step⟩ := runtime.collect.single (length := 0)
    (d := .FrameRoot j (some l)) b.records.width here paid trivial (by omega) cells frame
  have a := cx.layout b.layout.cells items
  rcases step with ⟨write,active,pass⟩ | ⟨reason,write,stop⟩
  case inr =>
    simp only [eval.cells.FrameBuffer.Blanket.frame,eval.heap.Heap.try_frame,write,uncurry,
      bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    refine ⟨?_,Nat.le_succ _⟩
    exact WorldEnded.stopped paid a stop rfl
  simp only [eval.cells.FrameBuffer.Blanket.frame,eval.heap.Heap.try_frame,write,uncurry,
    Lemma_irEvalCellsFrameBuffer.frame,frame,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨ys,ay,next,pushed⟩ := SlotsAt.write_bounded b.records.places b.records.width active pass
    ⟨f,member.expr⟩ space room b.layout.places
  rcases pushed with ⟨dst,store,push,active1,pass1⟩ | ⟨reason,store,stop⟩
  · simp only [store,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,spec_ok]
    refine ⟨?_,len⟩
    exact WorldEnded.prepend (.granted ay active1 pass1 rfl) a paid
  · simp only [store,uncurry,bind_ok,WorldId.from_err,spec_ok]
    refine ⟨?_,len⟩
    exact WorldEnded.prepend (.stopped pass ay stop rfl) a paid


open ControlFlow
variable {js : Slice Usize} {l : Usize} {ln : Nat} {Js : List Instance}

set_option maxHeartbeats 1500000 in
theorem RequiredHost.member_loop (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (hl : NatRep l ln) {heap : eval.heap.Heap} {state : M} {prior : List Event}
    {out : alloc.vec.Vec eval.outcome.Place} {ρs : List Place} (i : Usize)
    (hW : WState Z nodes c dp W heap ps)
    (hjs : List.Forall₂ (fun (y : Usize) J => InstanceRep nodes heap y.val J) js.val Js)
    (hρ : List.Forall₂ (PlaceRep nodes heap) out.val ρs)
    (cells : heap.cells.val.length + (js.val.length - i.val) ≤ bound)
    (space : out.val.length + (js.val.length - i.val) ≤ bound)
    (here : live state prior) (paid : Passed m prior) :
    member_places_loop (RequiredBuffer.Blanket host) W.ctx.program W.ctx.annotations W.ctx.tables
      W.ctx.request heap js l state out i ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (a,t,_) ← member_places_loop Lemma_irEvalQueryMachineRequiredBuffer W.ctx.program
            W.ctx.annotations W.ctx.tables W.ctx.request heap js l () out i
          ok (a,t)) r ⦄ := by
  unfold member_places_loop
  rw [loop.eq_1,loop.eq_1]
  by_cases lt : i < Slice.len js
  case neg =>
    simp only [member_places_loop.body,lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
  obtain ⟨r,roomCall,-⟩ := spec_imp_exists (table_room_spec (alloc.vec.Vec.len heap.cells))
  simp only [member_places_loop.body,lt,↓reduceIte,roomCall,bind_ok]
  cases r
  case Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,from_halt,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here) (by simpa using paid) rfl
  have inside : i.val < js.val.length := lt
  have elem : i.val < Js.length := by rwa [← hjs.length_eq]
  obtain ⟨u,hu,hJ⟩ := Lemma.Link.forall₂_getElem?' hjs (List.getElem?_eq_getElem elem)
  obtain ⟨⟨a,t,v,next⟩,run,⟨xs,ax,step⟩,len⟩ := spec_imp_exists
    (b.add_member_run runtime items hW (out := out) hJ hl (by omega) (by omega) here paid)
  dsimp only at len
  simp only [core.result.Result.Insts.CoreOpsTry.branch,slice_index_ok hu,run,uncurry,bind_ok]
  rcases step with ⟨active,pass,same⟩ | ⟨reason,err,stop,_⟩
  case inr =>
    change a = .Err reason at err
    subst a
    simp only [query.astep.lists.allocated,from_halt,bind_ok,spec_ok]
    exact .stopped paid ax stop rfl
  have room := b.layout.room
  obtain ⟨⟨status,h2,out1,⟨⟩⟩,raw,eq,ext,wf,small,le,σs,rep,-⟩ :=
    spec_imp_exists (add_member_spec hW (by omega) hρ (by omega) hJ hl)
  dsimp only at eq ext wf small le rep
  subst status
  simp only [raw,uncurry,bind_ok,Result.ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  obtain ⟨k,inc,kv⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
  have succ : k.val = i.val + 1 := by simpa using kv
  simp only [raw,query.astep.lists.allocated,uncurry,bind_ok,inc]
  refine WorldEnded.after_writes ax paid ?_
  exact b.member_loop runtime items hl k (hW.grow ext wf small).1
    (hjs.imp fun _ _ h => heapExtends_instance ext h) rep (by omega) (by omega) active pass
termination_by js.val.length - i.val
decreasing_by omega


theorem RequiredHost.member_places_run (b : RequiredHost host m live word entry place flag record row stride bound)
    (runtime : StrictHost host m live) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (hW : WState Z nodes c dp W heap ps)
    (hjs : List.Forall₂ (fun (y : Usize) J => InstanceRep nodes heap y.val J) js.val Js)
    (hl : NatRep l ln) (cells : heap.cells.val.length + js.val.length ≤ bound)
    (here : live state prior) (paid : Passed m prior) :
    member_places (RequiredBuffer.Blanket host) W.ctx heap js l state ⦃ r =>
      WorldEnded m live prior Halt.Stop
        (do let (a,t,_) ← member_places Lemma_irEvalQueryMachineRequiredBuffer W.ctx heap js l ()
            ok (a,t)) r ⦄ :=
  b.member_loop runtime items hl (out := alloc.vec.Vec.new _) 0#usize hW hjs .nil
    (by simpa using cells) (by simp; omega) here paid

end Lemma.Ir.Execution
