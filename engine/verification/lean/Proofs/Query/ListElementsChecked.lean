module
public import Proofs.Query.ElementsChecked
public import Proofs.Query.SizeGiven

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lists QueryTable eval.query.table Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {bound n : Nat} {nodes : List ir.program.Node} {word entry cell item header size : Usize}

theorem valEls_le {h : heap.Heap} {v : Usize} {x : Value} (hx : ValueRep nodes h v.val x)
    (len : listLen h.cells.val v.val ≤ n) : (valEls x).length ≤ n := by
  obtain ⟨o,k,read,count,length,_⟩ := element_count hx
  have size := post_iff.mp (eval_cells_list_len h v) _ read
  rw [← length,← count]
  cases o with
  | none => simp
  | some a => simpa [size a rfl] using len

set_option maxHeartbeats 1500000 in
theorem MergeHost.add_list_loop (b : MergeHost host m live word entry)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (width : m.bits = Usize.numBits) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {h : heap.Heap} {el : query.world.Elems} {E : Thunk → Prop}
    {state : M} {prior : List Event} {j : Usize}
    (here : live state prior) (paid : Passed m prior)
    (hw : WfHeap nodes h) (thunks : ThunksOf nodes h el.elems E)
    {ls : Slice Usize} {vs : List Value}
    (hls : List.Forall₂ (fun (i : Usize) x => ValueRep nodes h i.val x) ls.val vs)
    (limits : ListsIn n h.cells.val ls.val)
    (space : h.cells.val.length + (ls.val.length - j.val) * (2 * n) ≤ bound) :
    query.world.add_list_elements_loop (eval.cells.RowBuffer.Blanket host)
      (table.IndexBuffer.Blanket host) h el state ls j ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (out,g,d,_) ← query.world.add_list_elements_loop Lemma_irEvalCellsRowBuffer
            directIds h el () ls j
          ok (out,g,d)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  unfold query.world.add_list_elements_loop
  conv in (loop _ (h,el,(),j)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  conv in (query.world.add_list_elements_loop.body _ _ ls h el () j) =>
    unfold query.world.add_list_elements_loop.body
  conv in (query.world.add_list_elements_loop.body _ _ ls h el state j) =>
    unfold query.world.add_list_elements_loop.body
  by_cases done : j ≥ Slice.len ls
  · simp only [done,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have lt : j.val < ls.val.length := lt_of_not_ge done
  have size := hls.length_eq
  have hx := (List.forall₂_iff_get.mp hls).2 j.val lt (by omega)
  simp only [List.get_eq_getElem] at hx
  have read : Slice.index_usize ls j = ok ls.val[j.val] := by
    simp [Slice.index_usize,List.getElem?_eq_getElem lt]
  have len := (limits _ (List.getElem_mem lt)).2
  have count := valEls_le hx len
  have rem : ls.val.length - j.val = ls.val.length - (j.val + 1) + 1 := by omega
  rw [rem,Nat.succ_mul] at space
  simp only [done,↓reduceIte,read,bind_ok,Std.bind_assoc]
  refine spec_bind (b.add_elements rows width room cells items here paid hw hx thunks (by omega)) ?_
  rintro ⟨out,h1,el1,s1⟩ ⟨xs,ax,result⟩
  dsimp only at result ⊢
  rcases result with ⟨active,pass,same⟩ | ⟨reason,rfl,stop,-⟩
  case inr =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  obtain ⟨⟨r,g,d,⟨⟩⟩,direct,post⟩ := spec_imp_exists (add_elements_spec hw hx thunks)
  rw [direct,bind_ok] at same
  cases ok_injective same
  simp only [direct,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  cases out with
  | Err err =>
    simp only [from_halt,bind_ok,spec_ok]
    exact .granted ax active pass rfl
  | Ok u =>
  obtain ⟨ext,wf,_,_,_,next⟩ := post
  dsimp only at ext wf next
  have cost := (post_iff.mp (eval_query_world_add_elements h _ el len) _ direct).2.size
  dsimp only at cost
  obtain ⟨j1,add,hj1⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
  have succ : j1.val = j.val + 1 := by simpa using hj1
  simp only [add,bind_ok]
  refine WorldEnded.after_writes ax paid ?_
  exact b.add_list_loop rows width room cells items active pass wf next
    (hls.imp fun _ _ h => heapExtends_value ext h)
    (fun v mem => ⟨(limits v mem).1.trans_le ext.1.length_le,limits.at ext.1 mem⟩)
    (j := j1) (by rw [succ]; omega)
termination_by ls.val.length - j.val
decreasing_by omega

theorem MergeHost.add_list_elements (b : MergeHost host m live word entry)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (width : m.bits = Usize.numBits) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {h : heap.Heap} {el : query.world.Elems} {E : Thunk → Prop}
    {state : M} {prior : List Event}
    (here : live state prior) (paid : Passed m prior)
    (hw : WfHeap nodes h) (thunks : ThunksOf nodes h el.elems E)
    {rep : Rep} {a : ARep} {i k : Nat} (meaning : RepRep nodes h rep a)
    (limits : RepIn n h.cells.val i k rep) (space : h.cells.val.length + k * (2 * n) ≤ bound) :
    query.world.add_list_elements (eval.cells.RowBuffer.Blanket host)
      (table.IndexBuffer.Blanket host) h rep el state ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (out,g,d,_) ← query.world.add_list_elements Lemma_irEvalCellsRowBuffer
            directIds h rep el ()
          ok (out,g,d)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  obtain ⟨ls,read,hls⟩ := spec_imp_exists (lists_of_spec meaning)
  obtain ⟨len,cap⟩ := post_iff.mp (eval_query_table_Rep_lists rep limits) _ read
  simp only [query.world.add_list_elements,read,bind_ok]
  exact b.add_list_loop rows width room cells items here paid hw thunks hls cap
    (by simpa using (Nat.add_le_add_left (Nat.mul_le_mul_right (2 * n) len) h.cells.val.length).trans space)

end Lemma.Ir.Execution
