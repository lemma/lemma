module
public import Proofs.Query.FallbackChecked
public import Proofs.Query.GatherWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lists QueryTable eval.query.table Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {bound n : Nat} {nodes : List ir.program.Node} {word entry cell item header size : Usize}

open RecordJoin Record

set_option maxHeartbeats 2100000 in
theorem MergeHost.supply_loop (b : MergeHost host m live word entry)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (width : m.bits = Usize.numBits) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {h : heap.Heap} {el : query.world.Elems} {E : Thunk → Prop}
    {state : M} {prior : List Event} {j : Usize}
    (here : live state prior) (paid : Passed m prior)
    (hw : WfHeap nodes h) (thunks : ThunksOf nodes h el.elems E)
    {outs : alloc.vec.Vec outcome.Outcome} {os : List Outcome}
    (hos : List.Forall₂ (OutcomeRep nodes h) outs.val os)
    (limits : OutsIn 1 h.cells.val outs.val)
    {rep : Rep} {A : ARep} (current : RepRep nodes h rep A)
    (space : 3 * (h.cells.val.length + 2 * (outs.val.length - j.val)) + 1 ≤ bound) :
    query.world.World.supplied_rules_loop (eval.cells.RowBuffer.Blanket host)
      (table.IndexBuffer.Blanket host) h rep el state outs j ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (out,g,a,d,_) ← query.world.World.supplied_rules_loop Lemma_irEvalCellsRowBuffer
            directIds h rep el () outs j
          ok (out,g,a,d)) (r.1,(r.2.1,r.2.2.1,r.2.2.2.1),r.2.2.2.2) ⦄ := by
  have count := repRep_size current
  have start : 16 * 8 < 2 ^ (m.bits - 1) := by omega
  unfold query.world.World.supplied_rules_loop
  conv in (loop _ (h,rep,el,(),j)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  conv in (query.world.World.supplied_rules_loop.body _ _ outs h rep el () j) =>
    unfold query.world.World.supplied_rules_loop.body
  conv in (query.world.World.supplied_rules_loop.body _ _ outs h rep el state j) =>
    unfold query.world.World.supplied_rules_loop.body
  by_cases done : j ≥ alloc.vec.Vec.len outs
  · simp only [done,↓reduceIte]
    obtain ⟨xs,charge,t,result⟩ := b.empty_parts_checked width here paid
    have ax := charge.layout (by omega) start
    rcases result with ⟨parts,call,active,pass,direct⟩ | ⟨reason,call,stop⟩
    case inr =>
      simp only [call,uncurry,query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok,from_halt,spec_ok]
      exact .stopped paid ax stop rfl
    have spec := parts_empty_spec nodes h
    rw [direct,spec_ok] at spec
    have top : RepRep nodes h (.Top parts) topR := spec
    have sz : topR.size = 0 := rfl
    simp only [call,direct_empty_parts,direct,uncurry,query.astep.lists.allocated,
      core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    refine WorldEnded.after_writes ax paid ?_
    obtain ⟨ys,bill,t1,result⟩ := b.join_reps width current top (by omega) room active pass
    have ay := bill.layout cells start
    rcases result with ⟨dst,write,ready,through,same⟩ | ⟨reason,write,stop⟩
    · simp only [write,same,uncurry,bind_ok,spec_ok]
      exact .granted ay ready through rfl
    · simp only [write,uncurry,bind_ok,from_halt,spec_ok]
      exact .stopped pass ay stop rfl
  have lt : j.val < outs.val.length := lt_of_not_ge done
  have len := hos.length_eq
  have ho := (List.forall₂_iff_get.mp hos).2 j.val lt (by omega)
  simp only [List.get_eq_getElem] at ho
  simp only [done,↓reduceIte,vec_index_ok (List.getElem?_eq_getElem lt),bind_ok]
  have mem := List.getElem_mem lt
  generalize outs.val[j.val] = o at ho mem ⊢
  obtain ⟨xs,charge,t,result⟩ := b.add_outcome width hw ho current (by omega) (by omega) room here paid
  have ax := charge.layout cells start
  rcases result with ⟨dst,call,active,pass,direct⟩ | ⟨reason,call,stop⟩
  case inr =>
    simp only [call,uncurry,query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨dst',ordinary,D,meaning,-⟩ := spec_imp_exists
    (rep_add_spec hw eqvV (eqvV_iff hw) current ho (by omega))
  have same := direct_copy_result (call := Rep.try_add directIds h rep o ()) ordinary
  rw [direct] at same
  cases ok_injective same
  obtain ⟨j1,inc,atNext⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
  have succ : j1.val = j.val + 1 := by simpa using atNext
  simp only [call,direct,uncurry,query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine WorldEnded.after_writes ax paid ?_
  generalize os[j.val] = O at ho
  cases ho with
  | violation hne hs =>
    simp only [inc,bind_ok]
    exact b.supply_loop rows width room cells items active pass hw thunks hos limits meaning
      (j := j1) (by omega)
  | @val v x hx =>
    have cap := limits v mem
    have few := valEls_le hx cap.2
    simp only [Std.bind_assoc]
    refine spec_bind (b.add_elements rows width room cells items active pass hw hx thunks (by omega)) ?_
    rintro ⟨out,g,d,t1⟩ ⟨ys,ay,result⟩
    dsimp only at result ⊢
    rcases result with ⟨ready,through,same⟩ | ⟨reason,rfl,stop,-⟩
    case inr =>
      simp only [uncurry,bind_ok,from_halt,spec_ok]
      exact .stopped pass ay stop rfl
    obtain ⟨⟨r,g',d',⟨⟩⟩,base,post⟩ := spec_imp_exists (add_elements_spec hw hx thunks)
    rw [base,bind_ok] at same
    cases ok_injective same
    simp only [base,uncurry,bind_ok]
    cases out with
    | Err err =>
      simp only [from_halt,bind_ok,spec_ok]
      exact .granted ay ready through rfl
    | Ok u =>
      obtain ⟨ext,wf,_,_,_,next⟩ := post
      dsimp only at ext wf next
      have cost := (post_iff.mp (eval_query_world_add_elements h _ el cap.2) _ base).2.size
      dsimp only at cost
      simp only [inc,bind_ok]
      refine WorldEnded.after_writes ay pass ?_
      exact b.supply_loop rows width room cells items ready through wf next
        (hos.imp fun _ _ h => heapExtends_outcome ext h)
        (fun v mem => ⟨(limits v mem).1.trans_le ext.1.length_le,limits.at ext.1 mem⟩)
        (WorldMono.repRep_mono ext meaning) (j := j1) (by omega)
termination_by outs.val.length - j.val

end Lemma.Ir.Execution
