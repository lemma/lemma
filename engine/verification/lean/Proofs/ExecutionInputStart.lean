module
public import Proofs.ExecutionInputMeaning
public import Proofs.ExecutionHeap

/-! Initial path storage and heap creation. Only a request with more
than 32 paths uses a dynamically allocated vector for the IDs. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {cell word entry : Usize}

structure DeliveryHost (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (cell word entry : Usize) : Prop where
  cells : FreshHost heap.Cell host m live cell
  words : FreshHost Usize host m live word
  entries : FreshHost (Usize × Usize) host m live entry
  paths : PathHost host m live cell word
  bindings : BindingHost host m live entry word

/-- An empty buffer, with no restriction on the capacity returned by
a successful allocation. -/
theorem reserve_input {T : Type} {stride : Usize} (fresh : FreshHost T host m live stride)
    (here : live state prior) (paid : Passed m prior) (width : m.bits = Usize.numBits)
    (n : Usize) :
    let events := prior ++ freshEvents n.val stride.val
    storage.reserve host state (alloc.vec.Vec.new T) n ⦃ r =>
      r.2.2 = alloc.vec.Vec.new T ∧ match r.1 with
      | .Err reason => GrowthStop m events reason
      | .Ok _ => live r.2.1 events ∧ Passed m events ∧
          Backed host state r.2.1 (alloc.vec.Vec.new T) n.val 0#usize ⦄ := by
  refine spec_mono (fresh_reserve_checked fresh n here paid width) ?_
  rintro ⟨decision,next,v⟩ ⟨same,result⟩
  refine ⟨same,?_⟩
  cases decision with
  | Ok => exact result
  | Err reason =>
    have fail := result.2 []
    rw [List.append_nil] at fail
    exact growthStop_of result.1 fail

/-- The two control paths of Input.finish_on, before the call
to Heap.try_new. No heap storage is needed for the inline array. -/
def pathBuffer (host : storage.Storage M) (n : Usize) (s : M) :
    Result (core.result.Result Unit storage.Stop × M) :=
  if n.val ≤ 32 then ok (.Ok (),s)
  else do
    let (decision,t,_) ← storage.reserve host s (alloc.vec.Vec.new Usize) n
    ok (decision,t)

theorem path_buffer (fresh : FreshHost Usize host m live word)
    (here : live state prior) (paid : Passed m prior) (width : m.bits = Usize.numBits)
    (n : Usize) :
    let events := prior ++ inputPathStorage n.val word.val
    pathBuffer host n state ⦃ r => match r.1 with
      | .Err reason => GrowthStop m events reason
      | .Ok _ => live r.2 events ∧ Passed m events ∧
        (32 < n.val → Backed host state r.2 (alloc.vec.Vec.new Usize) n.val 0#usize) ⦄ := by
  by_cases small : n.val ≤ 32
  · simp [pathBuffer,small,inputPathStorage,here,paid,Nat.not_lt.mpr small]
  obtain ⟨⟨decision,t,v⟩,call,_,post⟩ :=
    spec_imp_exists (reserve_input fresh here paid width n)
  have eq : inputPathStorage n.val word.val = freshEvents n.val word.val := by
    have pos : 0 < n.val := by omega
    simp [inputPathStorage,bufferEvents,freshEvents,small,pos,Nat.ne_of_gt pos]
  simp only [eq,pathBuffer,small,ite_false,call,bind_ok,uncurry,spec_ok]
  cases decision with
  | Err reason => exact post
  | Ok => exact ⟨post.1,post.2.1,fun _ => post.2.2⟩

theorem input_start {h : heap.Heap} (width : m.bits = Usize.numBits)
    (fresh : heap.Heap.new = ok h) (paths : RequestPaths h) :
    InputHeap m.bits h ∧ h.cells.val.length = 1 := by
  obtain ⟨a,call,cells,root,_⟩ := heap_new_spec
  rw [fresh,ok.injEq] at call
  subst a
  have length : h.cells.val.length = 1 := by simp [cells]
  refine ⟨⟨paths,root,?_⟩,length⟩
  rw [width,length,Usize.numBits,UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with eq | eq <;> rw [eq] <;> decide

end Lemma.Ir.Execution
