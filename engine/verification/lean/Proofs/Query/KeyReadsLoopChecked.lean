module
public import Proofs.Query.KeyPlacesChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world WorldStorage QueryTable WorldEnsure

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {h : heap.Heap} {ps : List Place} {p pi : outcome.Place} {π ρ : Place}
    {R E : Place → ARec} {index : Nat}

open eval.query.astep plan.occurrences.Direct.Insts Lemma.Size RecordJoin

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family Record

open Lists
variable {cell item header stride : Usize} {dst : heap.Heap} {t e f : Usize}

theorem RecordHost.pending_read (b : RecordHost host m live word entry place flag record row)
    (here : live state prior) (paid : Passed m prior)
    (A : WorldEnsure.At nodes c w R E index π pi W h ps)
    (layout : RecordLayout m place flag record row bound) (few : ps.length < bound)
    {τ : Thunk} (ht : ThunkRep nodes h t.val τ)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S) :
    W.pending_read (RecordBuffer.Blanket host) h t reads state ⦃ r =>
      ReadEnded m live prior
        (W.pending_read Lemma_irEvalQueryWorldRecordBuffer h t reads ()) r ⦄ := by
  obtain ⟨o,call,ready,pending⟩ := spec_imp_exists (pending_place_spec ht)
  simp only [eval.query.world.World.pending_read,call,bind_ok]
  cases τ with
  | ready v =>
    simp only [ready v rfl,ReadEnded,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | pending e Ψ =>
    obtain ⟨p,rfl,hp⟩ := pending e Ψ rfl
    exact b.checked_insert_id here paid A.known.core hp hr few layout

set_option maxHeartbeats 1300000 in
theorem RecordHost.key_reads_loop (b : RecordHost host m live word entry place flag record row)
    (strict : StrictHost host m live)
    {state : M} {prior : List Event} {W : eval.query.world.World} {h : heap.Heap} {ps : List Place}
    (here : live state prior) (paid : Passed m prior)
    {id : Usize} (A : WorldEnsure.At nodes c w R E id.val π pi W h ps)
    (layout : RecordLayout m place flag record row bound)
    (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {C : Caps} {ctx : context.Ctx} (caps : Held C ctx W h)
    {fs : alloc.vec.Vec (Usize × Option outcome.Place)} {js : List Instance}
    (insts : List.Forall₂ (fun x J => InstanceRep nodes h x.1.val J) fs.val js)
    (key : ∀ J ∈ js, ∃ qs, keyPlaces w.ctx.prog J = some qs)
    {reads : IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S)
    {j : Usize} (space : held W h + (fs.val.length - j.val) * (2 * C.keys) ≤ bound) :
    W.key_reads_loop (RecordBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
        h reads state fs j ⦃ r => WorldEnded m live prior Halt.Stop
        (do let (out,t,g,d,_) ← W.key_reads_loop Lemma_irEvalQueryWorldRecordBuffer
              Lemma_irEvalCellsFrameBuffer h reads () fs j
            ok (out,t,g,d))
        (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  unfold eval.query.world.World.key_reads_loop
  conv in (loop _ (W,h,reads,(),j)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  simp only [eval.query.world.World.key_reads_loop.body]
  by_cases lt : j < alloc.vec.Vec.len fs
  case neg =>
    simp only [lt,↓reduceIte,uncurry,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have inside : j.val < fs.val.length := lt
  obtain ⟨⟨i,o⟩,hx⟩ : ∃ x, fs.val[j.val]? = some x := ⟨_,List.getElem?_eq_getElem inside⟩
  obtain ⟨J,hJ,hi⟩ := Lemma.Ir.forall₂_getElem? insts hx
  obtain ⟨qs,hqs⟩ := key J (List.mem_of_getElem? hJ)
  obtain ⟨j1,inc,atNext⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
  have succ : j1.val = j.val + 1 := by simpa using atNext
  rw [show fs.val.length - j.val = fs.val.length - j1.val + 1 by omega,Nat.succ_mul] at space
  simp only [lt,↓reduceIte,vec_index_ok hx,uncurry,bind_ok,Std.bind_assoc]
  refine spec_bind (b.key_places strict here paid A layout items caps hi hqs hr (by omega)) ?_
  rintro ⟨result,t,g,d,s1⟩ ⟨xs,ax,answer⟩
  dsimp only at answer ⊢
  rcases answer with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨r,t',g',d',⟨⟩⟩,call,post⟩ := spec_imp_exists (key_places_spec A hi hqs hr)
  rw [call,bind_ok] at same
  cases ok_injective same
  simp only [call,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases result with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok _ =>
    obtain ⟨ps1,n,move,known,seen⟩ := post
    have cap := (eval_query_world_World_key_places caps _ _).out call
    have size := cap.1.2.size
    dsimp only at size move known seen
    simp only [inc,bind_ok]
    refine WorldEnded.after_writes ax paid ?_
    exact b.key_reads_loop strict active pass (A.next move known) layout items cap.1.2.caps
      (insts.imp fun _ _ inst => gv_instanceRep_ext move.step.heap inst) key seen
      (j := j1) (by omega)
termination_by fs.val.length - j.val

end Lemma.Ir.Execution
