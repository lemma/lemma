module
public import Proofs.Query.LateAddChecked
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
theorem RecordHost.late_pending_loop (b : RecordHost host m live word entry place flag record row)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (cut : w.cut) (fit : WorldEnsure.Fit h 1024) (layout : RecordLayout m place flag record row bound)
    (budget : LateBudget W E (Near w c.ann π) bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {s : IdSet} {ts : List Thunk}
    (hts : List.Forall₂ (fun i t => ThunkRep nodes h i t) (s.items.val.map (·.val)) ts)
    (below : ∀ e Ψ, Thunk.pending e Ψ ∈ ts → Near w c.ann π ⟨Ψ,e⟩)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    {k : Usize} (space : 2 * (held W h + (s.items.val.length - k.val)) ≤ bound) :
    W.late_pending_loop (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h s el state k ⦃ r =>
      ReadEnded m live prior
        (W.late_pending_loop Lemma_irEvalQueryWorldRecordBuffer directIds h s el () k) r ⦄ := by
  unfold ReadEnded eval.query.world.World.late_pending_loop
  conv in (loop _ (W,el,(),k)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [eval.query.world.World.late_pending_loop.body]
  by_cases lt : k < alloc.vec.Vec.len s.items
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have inside : k.val < s.items.val.length := by simpa using lt
  obtain ⟨i,hx⟩ : ∃ i, s.items.val[k.val]? = some i := ⟨_,List.getElem?_eq_getElem inside⟩
  have get : (s.items.val.map (·.val))[k.val]? = some i.val := by rw [List.getElem?_map,hx]; rfl
  obtain ⟨τ,hτ,hi⟩ := Lemma.Ir.forall₂_getElem? hts get
  obtain ⟨k1,inc,atNext⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
  have succ : k1.val = k.val + 1 := by simpa using atNext
  obtain ⟨o,call,ready,pending⟩ := spec_imp_exists (pending_place_spec hi)
  simp only [lt,↓reduceIte,vec_index_ok hx,call,bind_ok]
  cases τ with
  | ready v =>
    simp only [ready v rfl,inc,bind_ok]
    exact b.late_pending_loop here paid A cut fit layout budget caps hts below hel (k := k1) (by omega)
  | pending e Ψ =>
  obtain ⟨rho,rfl,hp⟩ := pending e Ψ rfl
  simp only [Std.bind_assoc]
  have low := below e Ψ (List.mem_of_getElem? hτ)
  refine spec_bind (b.late_add here paid A cut layout budget hp low hel (by
    have := A.known.core.table.1.length_eq
    unfold held at space
    omega) (by unfold held at space; omega)) ?_
  rintro ⟨result,t,d,s1⟩ ⟨xs1,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨r,t',d',⟨⟩⟩,call,post⟩ := spec_imp_exists (late_add_spec A cut fit hp low hel)
  rw [call,bind_ok] at same
  cases ok_injective same
  simp only [uncurry,call,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok _ =>
    obtain ⟨ps1,n,move,known,added,-⟩ := post
    have cap := (eval_query_world_World_late_add caps _ _).out call
    have size := cap.2.size
    dsimp only at size move known added
    simp only [inc,bind_ok]
    refine WorldEnded.after_writes ax paid ?_
    exact b.late_pending_loop active pass (A.next move known) cut fit layout
      (budget.move move) cap.2.caps hts below added (k := k1) (by omega)
termination_by s.items.val.length - k.val

end Lemma.Ir.Execution
