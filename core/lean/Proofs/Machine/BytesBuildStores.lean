module
public import Proofs.Machine.BytesKeyTable
public import Proofs.Machine.BytesPathStores

/-! A memo insertion records the operation that produced its value.
The next cursor supplies the exact post-heap, including a new lookup
registry when a renamed table is fresh. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryCanon Lemma.Proofs
open Lemma.eval.heap Lemma.eval.query.canon

namespace Lemma.Machine.GlobalBytes

def SwapWrites (h : Heap) (s : Swap) (id x : Usize) (hv : Heap) :=
  ∃ v a b, eval.cells.path_segments h id = ok v ∧ eval.cells.path_segments h s.a = ok a ∧
    eval.cells.path_segments h s.b = ok b ∧
    ((starts_with a.deref v.deref = ok true ∧ ∃ out,
        swap_path_loop0 v b a.len = ok out ∧ PathBuilt h out.deref x hv) ∨
      (starts_with a.deref v.deref = ok false ∧
        ((starts_with b.deref v.deref = ok true ∧ ∃ out,
          swap_path_loop1 v a b.len = ok out ∧ PathBuilt h out.deref x hv) ∨
        (starts_with b.deref v.deref = ok false ∧ x = id ∧ hv = h))))

theorem swapWrites {h s id x hv} (call : swap_path h s id = ok (x,hv))
    (cap : hv.cells.val.length ≤ 2^55) : SwapWrites h s id x hv := by
  unfold swap_path at call
  obtain ⟨v,read,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨a,left,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨b,right,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨first,test,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨v,a,b,read,left,right,?_⟩
  cases first with
  | true =>
    obtain ⟨out,copy,call⟩ := (bind_eq_ok ..).mp call
    exact .inl ⟨test,out,copy,pathBuilt call cap⟩
  | false =>
    obtain ⟨second,other,call⟩ := (bind_eq_ok ..).mp call
    refine .inr ⟨test,?_⟩
    cases second with
    | true =>
      obtain ⟨out,copy,call⟩ := (bind_eq_ok ..).mp call
      exact .inl ⟨other,out,copy,pathBuilt call cap⟩
    | false =>
      cases Result.ok_injective call
      exact .inr ⟨other,rfl,rfl⟩

def BuildWrites (h : Heap) (s : Swap) (id x : Usize) (hv : Heap) : BuildOp → Prop
  | .keep => x = id ∧ hv = h
  | .swap => SwapWrites h s id x hv
  | .draft d => DraftCall h d x hv
  | .table rows values => TablePath h rows values x hv

theorem buildWrites {nodes h s id x hv op} (word : Usize.max = 2^64-1)
    (wf : WfHeap nodes h) (small : CellsSmall h) (after : WfHeap nodes hv)
    (bytes : HeapBytes hv) (cap : hv.cells.val.length ≤ 2^55)
    (run : BuildRun nodes h s id x hv op) : BuildWrites h s id x hv op := by
  cases op with
  | keep => exact run
  | swap => exact swapWrites run cap
  | draft d =>
    obtain ⟨call,plain⟩ := run
    exact draftCall call (storePrefix (heapExtends_refl _) bytes)
      (fun i t eq => (plain i t eq).elim)
  | table rows values =>
    obtain ⟨call,size,rl,rep,last⟩ := run
    obtain ⟨rowBound,valueBound⟩ := size small
    exact tablePath word rep valueBound rowBound last wf after bytes cap call

end Lemma.Machine.GlobalBytes
