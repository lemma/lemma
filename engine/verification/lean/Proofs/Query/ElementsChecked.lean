module
public import Proofs.Query.RuleElems
public import Proofs.Query.DecisionWrites
public import Proofs.Query.UnitLoopChecked
public import Proofs.ExecutionRow

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.plan.occurrences.Direct.Insts

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval WorldEnsure Lists QueryTable eval.query.table

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {bound : Nat} {nodes : List ir.program.Node} {word entry cell item header size : Usize}
    {v n : Usize} {x : Value}

set_option maxHeartbeats 1500000 in
/-- Each keyed row may intern a value and a thunk. Insertion into the
element set happens after these writes and retains the first occurrence. -/
theorem MergeHost.add_elements_loop (b : MergeHost host m live word entry)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (width : m.bits = Usize.numBits) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {h : heap.Heap} {el : query.world.Elems} {E : Thunk → Prop}
    {state : M} {prior : List Event} {j : Usize}
    (here : live state prior) (paid : Passed m prior)
    (hw : WfHeap nodes h) (hx : ValueRep nodes h v.val x)
    (thunks : ThunksOf nodes h el.elems E)
    (length : n.val = (valEls x).length) (list : 0 < n.val → x.asList? = some (valEls x))
    (space : h.cells.val.length + 2 * (n.val - j.val) ≤ bound) :
    query.world.add_elements_loop (eval.cells.RowBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      h v el state n j ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (out,g,d,_) ← query.world.add_elements_loop Lemma_irEvalCellsRowBuffer directIds
            h v el () n j
          ok (out,g,d)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  unfold query.world.add_elements_loop
  conv in (loop _ (h,el,(),j)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  conv in (query.world.add_elements_loop.body _ _ v n h el () j) =>
    unfold query.world.add_elements_loop.body
  conv in (query.world.add_elements_loop.body _ _ v n h el state j) =>
    unfold query.world.add_elements_loop.body
  by_cases done : j ≥ n
  · simp only [done,↓reduceIte,bind_ok,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  have lt : j.val < n.val := lt_of_not_ge done
  obtain ⟨status,check,_⟩ := spec_imp_exists (Lemma.Machine.room_spec (alloc.vec.Vec.len h.cells))
  simp only [done,↓reduceIte,query.table.room,check,Std.bind_assoc,bind_ok]
  cases status with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,from_halt,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa using here)
      (by simpa using paid) rfl
  | Ok u =>
  have has := list (by omega)
  have idx : j.val < (valEls x).length := by omega
  obtain ⟨⟨t,h1⟩,read,grow,rep⟩ := spec_imp_exists
    (element_spec h v j x (valEls x) hw (by omega) hx has idx)
  dsimp only at grow rep
  obtain ⟨xs,charge,mid,run⟩ := rows.element (length := 0) width here paid hw (by omega)
    (show h.cells.val.length + 1 ≤ bound by omega) hx has idx read
  have ax := charge.layout cells items
  have direct := Lists.direct_element read
  unfold Lists.directRows at direct
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,direct,
    uncurry,query.astep.lists.allocated]
  rcases run with ⟨got,active,pass⟩ | ⟨reason,part,got,_,_,stop⟩
  case inr =>
    simp only [got,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped paid ax stop rfl
  refine WorldEnded.after_writes ax paid ?_
  have before := thunks.length
  have repr := thunks.choose_spec.1
  rw [idSetRep_length repr] at before
  obtain ⟨ys,bill,next,⟨added,dst,ins,ready,through,ord⟩ | ⟨reason,dst,ins,stop⟩⟩ :=
    b.decision_insert width active pass repr (bound := bound) (by omega) (by omega) t
  all_goals have ay := bill.layout cells (by omega) (bits := m.bits)
  case inr =>
    simp only [got,ins,uncurry,bind_ok,from_halt,spec_ok]
    exact .stopped pass ay stop rfl
  have size1 := grow.2.2.1
  have seen := (thunks.mono grow.1).insert rep (by omega)
  rw [ord,spec_ok] at seen
  obtain ⟨j1,add,hj1⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
  have succ : j1.val = j.val + 1 := by simpa using hj1
  simp only [got,ins,direct_insert_id,ord,uncurry,add,bind_ok]
  refine WorldEnded.after_writes ay pass ?_
  exact b.add_elements_loop (el := { el with elems := dst }) rows width room cells items ready through grow.2.1
    (heapExtends_value grow.1 hx) seen length list (j := j1) (by omega)
termination_by n.val - j.val
decreasing_by omega

theorem MergeHost.add_elements (b : MergeHost host m live word entry)
    (rows : Collector Usize host m live heap.Heap.ids cell item header size 8)
    (width : m.bits = Usize.numBits) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    {h : heap.Heap} {el : query.world.Elems} {E : Thunk → Prop}
    {state : M} {prior : List Event}
    (here : live state prior) (paid : Passed m prior)
    (hw : WfHeap nodes h) (hx : ValueRep nodes h v.val x)
    (thunks : ThunksOf nodes h el.elems E)
    (space : h.cells.val.length + 2 * (valEls x).length ≤ bound) :
    query.world.add_elements (eval.cells.RowBuffer.Blanket host) (table.IndexBuffer.Blanket host)
      h v el state ⦃ r => WorldEnded m live prior Halt.Stop
      (do let (out,g,d,_) ← query.world.add_elements Lemma_irEvalCellsRowBuffer directIds
            h v el ()
          ok (out,g,d)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  obtain ⟨o,k,read,count,length,list⟩ := element_count hx
  simp only [query.world.add_elements,read,bind_ok,lift,count]
  exact b.add_elements_loop rows width room cells items here paid hw hx thunks length list
    (by simpa [length] using space)

end Lemma.Ir.Execution
