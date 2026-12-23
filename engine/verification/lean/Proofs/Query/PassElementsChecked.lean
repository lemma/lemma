module
public import Proofs.Query.AddFromChecked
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

set_option maxHeartbeats 1000000 in
theorem RecordHost.pass_loop (b : RecordHost host m live word entry place flag record row)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (fit : WorldEnsure.Fit h 1024) (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    (below : ∀ ρ, S ρ → Late.MayRead' w π ρ)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    {k : Usize} (space : 2 * (held W h + (reads.items.val.length - k.val)) ≤ bound) :
    W.pass_elements_loop (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h pi reads el state W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request k ⦃ r =>
      ReadEnded m live prior
        (W.pass_elements_loop Lemma_irEvalQueryWorldRecordBuffer directIds h pi reads el ()
          W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request k) r ⦄ := by
  unfold ReadEnded eval.query.world.World.pass_elements_loop
  conv in (loop _ (W,el,(),k)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [eval.query.world.World.pass_elements_loop.body]
  by_cases lt : k < alloc.vec.Vec.len reads.items
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have inside : k.val < reads.items.val.length := by simpa using lt
  obtain ⟨i,hx⟩ : ∃ i, reads.items.val[k.val]? = some i := ⟨_,List.getElem?_eq_getElem inside⟩
  have ⟨xs,hxs,len,seen⟩ := hr
  have get : xs[k.val]? = some i.val := by rw [← hxs.1,List.getElem?_map,hx]; rfl
  have mem := List.mem_of_getElem? get
  obtain ⟨ρ,hρ⟩ : ∃ ρ, ps[i.val]? = some ρ := ⟨_,List.getElem?_eq_getElem (len _ mem)⟩
  obtain ⟨k1,inc,atNext⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
  have succ : k1.val = k.val + 1 := by simpa using atNext
  simp only [lt,↓reduceIte,vec_index_ok hx,bind_ok,Std.bind_assoc]
  obtain ⟨rho,read,hp,-⟩ := spec_imp_exists (placeTable_place_spec A.known.core.table hρ)
  obtain ⟨flag,test,-⟩ := spec_imp_exists (flows_spec A.exprs A.known.core.nodesEq A.known.wf A.rep hp)
  simp only [read,test,bind_ok]
  cases flag
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte,inc,bind_ok]
    exact b.pass_loop here paid hS A fit layout budget caps hr below hel (k := k1) (by omega)
  simp only [↓reduceIte,Std.bind_assoc]
  have low := below_read hS.fam.ranked A.good (below ρ ((seen ρ).mpr ⟨_,mem,hρ⟩))
  refine spec_bind (b.add_from here paid layout caps (by omega) budget A hp low hel) ?_
  rintro ⟨result,t,d,s1⟩ ⟨xs1,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨r,t',d',⟨⟩⟩,call,post⟩ := spec_imp_exists (add_from_direct A hp low fit hel)
  rw [call,bind_ok] at same
  cases ok_injective same
  simp only [uncurry,call,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok _ =>
    obtain ⟨ps1,n,move,known,added⟩ := post
    have cap := (eval_query_world_World_add_from caps _ _).out call
    have size := cap.2.size
    dsimp only at size move known added
    simp only [inc,bind_ok]
    refine WorldEnded.after_writes ax paid ?_
    have next := b.pass_loop active pass hS (A.next move known) fit layout
      (budget.move A.known.core move) cap.2.caps (hr.mono move.step.places) below
      added (k := k1) (by omega)
    rw [move.step.ctx] at next
    exact next
termination_by reads.items.val.length - k.val

theorem RecordHost.pass_elements (b : RecordHost host m live word entry place flag record row)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    (hS : Stage c w) (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (fit : WorldEnsure.Fit h 1024) (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    (below : ∀ ρ, S ρ → Late.MayRead' w π ρ)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    (space : 2 * (held W h + reads.items.val.length) ≤ bound) :
    W.pass_elements (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h pi reads el state ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.pass_elements Lemma_irEvalQueryWorldRecordBuffer directIds
              h pi reads el ()
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.pass_elements
  refine spec_bind (b.pass_loop here paid hS A fit layout budget caps hr below hel
    (k := 0#usize) (by simpa using space)) ?_
  rintro ⟨result,t,d,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  · have eq := restore_three (W.pass_elements_loop Lemma_irEvalQueryWorldRecordBuffer directIds
      h pi reads el () W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request 0#usize)
    rw [same,bind_ok] at eq
    simp only [eq,uncurry,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  · simp only [uncurry,spec_ok]
    exact .stopped paid ax stop rfl

end Lemma.Ir.Execution
