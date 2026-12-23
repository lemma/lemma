module
public import Proofs.Query.GlobalVisitBudget
public import Proofs.Query.GlobalIndexChecked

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

set_option maxHeartbeats 4500000 in
/-- Each iteration spends one global child allowance and adds one entry to
    the ordered vector of local reads. Instance and edge writes share its host. -/
theorem WalkHost.global_queue (b : WalkHost host m live word entry place flag record slot stride pair way)
    (layout : WalkLayout m place flag record slot stride pair way bound)
    (sets : SlotsAt IdSet host m live setSize) (edges : SlotsAt StepE host m live edgeSize)
    (setBytes : bound * setSize.val < 2 ^ (m.bits - 1))
    (edgeBytes : bound * edgeSize.val < 2 ^ (m.bits - 1))
    (V : WideEnv C ctx nodes c S P rt fee) (visit : VisitCalls host m live C ctx nodes c S P rt bound)
    (hm : Late.MadeP (wide c) c.ann S π) (hnl : ¬ LeafW (c.widening c.ann) π)
    {d l : Nat} {units : Slice (Usize × Usize × Usize)}
    (hu : UnitsOk c d l units.val) {leads : Slice Bool} (hL : LeadsOk c d l leads.val)
    (hg : globalChildren C units.val.length ≤ g)
    (capacity : C.walk + g ≤ bound) (allEdges : C.walk * g ≤ bound)
    {state : M} {prior : List Event} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    (R : Rest C ctx nodes c S W heap ps) (hπ : ps[id.val]? = some π) (hpi : PlaceRep nodes heap pi π)
    (gw : GlobalWalk) (k : Usize) (ix : Indexed gw.index gw.insts.val)
    (members : ∀ x ∈ gw.insts.val, ∃ κ I rs, AInstanceAt (c.widening c.ann) κ I rs ∧
        InstanceRep nodes heap x.val I)
    (hlen : gw.own.val.length = k.val) (used : gw.steps.val.length ≤ k.val * g)
    (space : 18 * (owed c S P rt (fee + g) W heap ps + (C.walk - k.val) * g + 1) + 1 ≤ bound) :
    W.try_global_walk_loop (RoundBuffer.Blanket host) (plan.typing.Slot.Blanket _ host)
      (plan.typing.Slot.Blanket _ host) heap units leads gw state k ⦃ r =>
      WorldEnded m live prior _root_.id (do
        let (res,w,h,acc,_) ← W.try_global_walk_loop Lemma_irEvalQueryWorldRoundBuffer
          (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) heap units leads gw () k
        ok (res,w,h,acc)) (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.try_global_walk_loop
  rw [loop.eq_1]
  conv in (loop _ (W,heap,gw,(),k)) => rw [loop.eq_1]
  simp only [eval.query.world.World.try_global_walk_loop.body,Std.bind_assoc]
  by_cases lt : k < gw.insts.len
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have inside : k.val < gw.insts.val.length := by simpa using lt
  have met := met_length V R.wf hm ix.nodup members
  have credit : (C.walk - k.val) * g = (C.walk - (k.val + 1)) * g + g := by
    rw [← Nat.succ_mul,show (C.walk - (k.val + 1)).succ = C.walk - k.val by omega]
  obtain ⟨r0,check,safe⟩ := spec_imp_exists (Lemma.Machine.room_spec gw.steps.len)
  simp only [lt,↓reduceIte,check,bind_ok]
  cases r0 with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WorldId.from_err,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | Ok _ =>
  have priorSteps : gw.steps.val.length ≤ heapRoom := by simpa using safe
  obtain ⟨x,hx⟩ : ∃ x, gw.insts.val[k.val]? = some x := ⟨_,List.getElem?_eq_getElem inside⟩
  obtain ⟨κ,I,rs,hi,hI⟩ := members x (List.mem_of_getElem? hx)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,Std.bind_assoc,bind_ok,HeapSpec.vec_index_ok hx]
  refine spec_bind (b.global_step layout V visit hm hnl hi hu hL hg here paid R hπ hpi hI (by omega)) ?_
  rintro ⟨res,W2,h2,u2⟩ ⟨xs,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid ax stop rfl
  obtain ⟨⟨r1,t,h,⟨⟩⟩,run,last⟩ := (bind_eq_ok ..).mp same
  cases ok_injective last
  simp only [run,uncurry,bind_ok]
  cases res with
  | Err reason =>
    simp only [bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.granted ax active pass rfl
  | Ok pairResult =>
  obtain ⟨children,mine⟩ := pairResult
  have cost := post_iff.mp (global_step_owed V R hπ hpi hm hnl hi hI hu hL hg) _ run
  obtain ⟨ps2,R2,debit,step,⟨-,kids,lim⟩,childLen⟩ := cost.2 _ rfl
  dsimp only at R2 debit step kids lim childLen
  have room := layout.arrays.room
  obtain ⟨ys,ay,u3,stored⟩ := sets.write_bounded b.records.width active pass (v := gw.own)
    mine (by omega) room setBytes
  rcases stored with ⟨v,store,push,active3,pass3⟩ | ⟨reason,store,stop⟩
  case inr =>
    simp only [bind_ok,store,uncurry,WorldId.from_err,spec_ok]
    exact WorldEnded.prepend (.stopped pass ay stop rfl) ax paid
  obtain ⟨_,eq,len⟩ := gv_push_ok gw.own mine (by omega)
  rw [push,ok.injEq] at eq
  cases eq
  have length := congrArg List.length len
  rw [List.length_append,List.length_singleton] at length
  have size := held_le_owed (c := c) (S := S) (P := P) (rt := rt) (b := fee + g) W2 h2 ps2
  have few : ps2.length ≤ bound := by
    have plen := R2.rep.table.1.length_eq
    have sm : held W2 h2 ≤ bound := by omega
    unfold held at sm
    omega
  have roomKids : children.val.length ≤ g := by unfold globalChildren at hg; omega
  have reads : ∀ a ∈ (alloc.vec.Vec.deref children).val, ReadsOk ps2 a.reads := by
    rw [deref_val]
    intro a ha
    obtain ⟨_,_,-,-,h⟩ := kids.1 a ha
    exact ⟨_,h⟩
  have hcell : ∀ {i : Nat} {J : Instance}, InstanceRep nodes h2 i J → i < h2.cells.val.length := by
    intro i J h
    cases h
    exact (List.getElem?_eq_some_iff.mp (by assumption)).1
  have big := usize_big
  have initial := global_steps_spec R2.rep.placesRoom k (alloc.vec.Vec.deref children)
    {gw with own := v} (alloc.vec.Vec.len_ineq h2.cells) ix (fun y hy => by
      obtain ⟨_,_,_,-,repr⟩ := members y hy
      exact hcell (heapExtends_instance step.heap repr)) (by
        rw [deref_val]
        intro a ha
        obtain ⟨_,_,-,repr,h⟩ := kids.1 a ha
        exact ⟨hcell repr,_,h⟩) (by rw [deref_val]; dsimp only; omega)
  obtain ⟨⟨answer,g2,⟨⟩⟩,direct,valid⟩ := spec_imp_exists initial
  obtain ⟨okResult,own,ix2,pre,fromKids,new,steps,rel⟩ := valid
  dsimp only at okResult own ix2 pre fromKids steps rel
  subst answer
  have offset : gw.steps.val.length + children.val.length ≤ bound := by
    have total : k.val * g + (C.walk - k.val) * g = C.walk * g := by
      rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    omega
  simp only [bind_ok,store,uncurry,Lemma_irPlanTypingSlot.store,push,direct,Std.bind_assoc]
  refine spec_bind (b.records.global_edges edges layout.arrays edgeBytes active3 pass3 k
    (alloc.vec.Vec.deref children) {gw with own := v} 0#usize
    (fun a ha => (reads a ha).places.length.trans few) ix
    (by rw [deref_val]; dsimp only; omega) (by rw [deref_val]; dsimp only; omega)) ?_
  rintro ⟨ans,dst,u4⟩ ⟨zs,az,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active4,pass4,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.prepend (WorldEnded.prepend (.stopped pass3 az stop rfl) ay pass) ax paid
  change (do
    let (a,t,_) ← try_global_steps directIds (Lemma_irPlanTypingSlot _) k
      (alloc.vec.Vec.deref children) {gw with own := v} ()
    ok (a,t)) = ok (ans,dst) at same
  rw [direct,bind_ok] at same
  cases ok_injective same
  have max := alloc.vec.Vec.len_ineq gw.insts
  obtain ⟨k2,inc,stepK⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
  have succ : k2.val = k.val + 1 := by simpa using stepK
  rw [deref_val] at fromKids rel
  have members2 : ∀ y ∈ g2.insts.val, ∃ κ I rs, AInstanceAt (c.widening c.ann) κ I rs ∧
        InstanceRep nodes h2 y.val I := by
    intro y hy
    rcases fromKids y hy with h | ⟨a,ha,rfl⟩
    · obtain ⟨κ',J,rs',reach,repr⟩ := members y h
      exact ⟨κ',J,rs',reach,heapExtends_instance step.heap repr⟩
    · obtain ⟨J,ρ,reach,repr,-⟩ := kids.1 a ha
      exact ⟨_,J,_,reach.reach (planned_of V.setup) V.setup.intake hi,repr⟩
  have used2 : g2.steps.val.length ≤ k2.val * g := by
    have count := rel.length_eq
    rw [steps,List.length_append,succ,Nat.succ_mul]
    omega
  have nextSpace : 18 * (owed c S P rt (fee + g) W2 h2 ps2 + (C.walk - k2.val) * g + 1) + 1 ≤ bound := by
    rw [succ]; omega
  simp only [inc,bind_ok]
  refine WorldEnded.after_writes ax paid (WorldEnded.after_writes ay pass
    (WorldEnded.after_writes az pass3 ?_))
  have next := b.global_queue layout sets edges setBytes edgeBytes V visit hm hnl hu hL hg capacity allEdges
    active4 pass4 R2 (QueryWays.pre_get step.places hπ) (heapExtends_place step.heap hpi)
    g2 k2 ix2 members2 (by rw [own]; omega) used2 nextSpace
  simpa only [eval.query.world.World.try_global_walk_loop,eval.query.world.World.try_global_walk_loop.body,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,Lemma_irPlanTypingSlot.store] using next
termination_by Usize.max - k.val
decreasing_by omega

end Lemma.Ir.Execution
