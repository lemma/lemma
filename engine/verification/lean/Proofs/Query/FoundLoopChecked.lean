module
public import Proofs.Query.RuleFind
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
theorem RecordHost.found_loop (b : RecordHost host m live word entry place flag record row)
    {state : M} {prior : List Event} {W : eval.query.world.World} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (fit : WorldEnsure.Fit h 1024) (layout : RecordLayout m place flag record row bound)
    (budget : ReadBudget W ps R bound)
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {us : alloc.vec.Vec Usize} {rs : alloc.vec.Vec Rep} {fs : alloc.vec.Vec Bool}
    {ts : List Thunk} (hts : List.Forall₂ (fun i t => ThunkRep nodes h i.val t) us.val ts)
    (len : us.val.length = rs.val.length) {reads : Usize}
    (decideAt : ∀ k, ∃ hit, eval.query.decide.found_at h (alloc.vec.Vec.deref rs)
      (alloc.vec.Vec.deref fs) reads k = ok hit)
    (below : ∀ e Ψ, Thunk.pending e Ψ ∈ ts → Below w c.ann π ⟨Ψ,e⟩)
    {el : Elems} {T : Thunk → Prop} {F : Place → Prop} (hel : ElemsOf nodes h ps el T F)
    {k : Usize} (space : 2 * (held W h + (rs.val.length - k.val)) ≤ bound) :
    W.found_elements_loop (RecordBuffer.Blanket host) (table.IndexBuffer.Blanket host)
        h el state us rs fs reads k ⦃ r =>
      ReadEnded m live prior
        (W.found_elements_loop Lemma_irEvalQueryWorldRecordBuffer directIds h el () us rs fs reads k) r ⦄ := by
  unfold ReadEnded eval.query.world.World.found_elements_loop
  conv in (loop _ (W,el,(),k)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [eval.query.world.World.found_elements_loop.body]
  by_cases lt : k < alloc.vec.Vec.len rs
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have inside : k.val < rs.val.length := by simpa using lt
  obtain ⟨i,hx⟩ : ∃ i, us.val[k.val]? = some i := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨τ,hτ,hi⟩ := Lemma.Ir.forall₂_getElem? hts hx
  obtain ⟨k1,inc,atNext⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
  have succ : k1.val = k.val + 1 := by simpa using atNext
  obtain ⟨o,call,ready,pending⟩ := spec_imp_exists (pending_place_spec hi)
  simp only [lt,↓reduceIte,vec_index_ok hx,call,bind_ok]
  cases τ with
  | ready v =>
    simp only [ready v rfl,inc,bind_ok]
    exact b.found_loop here paid A fit layout budget caps hts len decideAt below hel (k := k1) (by omega)
  | pending e Ψ =>
  obtain ⟨rho,rfl,hp⟩ := pending e Ψ rfl
  obtain ⟨hit,test⟩ := decideAt k
  simp only [test,bind_ok]
  cases hit
  case false =>
    simp only [Bool.false_eq_true,↓reduceIte,inc,bind_ok]
    exact b.found_loop here paid A fit layout budget caps hts len decideAt below hel (k := k1) (by omega)
  simp only [↓reduceIte,Std.bind_assoc]
  have low := below e Ψ (List.mem_of_getElem? hτ)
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
    exact b.found_loop active pass (A.next move known) fit layout
      (budget.move A.known.core move) cap.2.caps hts len decideAt below added (k := k1) (by omega)
termination_by rs.val.length - k.val

end Lemma.Ir.Execution
