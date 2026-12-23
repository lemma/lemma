module
public import Proofs.Query.MemberElementChecked
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lemma.Machine Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {bound : Nat} {nodes : List ir.program.Node}
    {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
    {pi : outcome.Place} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
open QueryTable Lemma.Link.WorldStorage eval.query.world QueryDepthW QueryDepthW.Rank

variable {word entry place flag record row : Usize}

open Lemma.Size eval.query.table

set_option maxHeartbeats 1400000 in
theorem RecordHost.member_loop (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place} {h : heap.Heap}
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {reads : IdSet} {rd : List Place} (hr : PlacesOf ps reads (· ∈ rd))
    (below : ∀ ρ ∈ rd, Late.MayRead' w π ρ)
    {l : Usize} {ln : Nat} {js : alloc.vec.Vec Usize} {instances : List Instance}
    (hjs : List.Forall₂ (fun x J => InstanceRep nodes h x.val J) js.val instances)
    (hl : NatRep l ln)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    {k : Usize} (space : 2 * (held W h + 2 * (js.val.length - k.val)) ≤ bound) :
    W.member_elements_loop (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        (cells.FrameBuffer.Blanket host) h reads el state l js k ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.member_elements_loop Lemma_irEvalQueryWorldRecordBuffer directIds
              Lemma_irEvalCellsFrameBuffer h reads el () l js k
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.member_elements_loop
  conv in (loop _ (W,h,el,(),k)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [eval.query.world.World.member_elements_loop.body]
  by_cases lt : k < alloc.vec.Vec.len js
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have inside : k.val < js.val.length := by simpa using lt
  obtain ⟨j,hx⟩ : ∃ j, js.val[k.val]? = some j := ⟨_,List.getElem?_eq_getElem inside⟩
  obtain ⟨J,-,hJ⟩ := Lemma.Ir.forall₂_getElem? hjs hx
  obtain ⟨k1,inc,atNext⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
  have succ : k1.val = k.val + 1 := by simpa using atNext
  simp only [lt,↓reduceIte,vec_index_ok hx,uncurry,bind_ok,Std.bind_assoc]
  refine spec_bind (b.member_element strict here paid hS A layout items budget caps hr below hJ hl
    hel (by omega)) ?_
  rintro ⟨result,t,g,d,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨r,t',g',d',⟨⟩⟩,call,post⟩ := spec_imp_exists (member_element_spec hS A hr below hJ hl hel)
  rw [call,bind_ok] at same
  cases ok_injective same
  simp only [call,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok _ =>
    obtain ⟨ps1,n,move,known,-,added,-⟩ := post
    have cap := (eval_query_world_World_member_element caps _ _ _ _).out call
    have size := cap.2.size
    dsimp only at size move known added
    simp only [inc,bind_ok]
    refine WorldEnded.after_writes ax paid ?_
    exact b.member_loop strict active pass hS (A.next move known) layout items
      (budget.move A.known.core move) cap.2.caps (hr.mono move.step.places) below
      (hjs.imp fun _ _ inst => heapExtends_instance move.step.heap inst) hl added (k := k1) (by omega)
termination_by js.val.length - k.val

end Lemma.Ir.Execution
