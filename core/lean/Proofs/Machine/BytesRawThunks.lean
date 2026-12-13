module
public import Proofs.Machine.BytesRawElement

/-! A shared heap and vector builder with a concrete seed, and fresh thunk builders for requested rows and the values
of a complete second pass over supplied items. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.given

namespace Lemma.Machine.GlobalBytes

abbrev ThunkCursor := eval.heap.Heap × alloc.vec.Vec Usize × Usize
abbrev ThunkResult := eval.heap.Heap × alloc.vec.Vec Usize
abbrev ThunkBody := ThunkCursor → Result (ControlFlow ThunkCursor ThunkResult)

abbrev BuilderState (α : Type) := eval.heap.Heap × alloc.vec.Vec α × Usize
abbrev Builder (α : Type) := BuilderState α → Result (ControlFlow (BuilderState α)
  (eval.heap.Heap × alloc.vec.Vec α))

/-- The second append loop continues the first vector. Its cursor restarts at zero. -/
def BuilderPath {α : Type} (body : Builder α) (n width : Nat) (h : eval.heap.Heap)
    (seed : alloc.vec.Vec α) (out : eval.heap.Heap × alloc.vec.Vec α) :=
  History body (fun z _ => z.2.2.val ≤ n ∧ z.2.1.val.length = seed.val.length + z.2.2.val ∧
    GraphRoom z.2.1.val.length width) (h,seed,0#usize) out ∧
  out.2.val.length = seed.val.length + n ∧ GraphRoom out.2.val.length width

theorem builderPath {α : Type} {body : Builder α} {n width h out} {seed : alloc.vec.Vec α}
    (le : seed.val.length + n ≤ 2^32) (item : width ≤ 40)
    (call : loop body (h,seed,0#usize) = ok out)
    (step : ∀ heap v i r, body (heap,v,i) = ok r →
      match r with
      | .cont (_,w,j) => i.val < n ∧ j.val = i.val+1 ∧ ∃ x, v.push x = ok w
      | .done (_,w) => n ≤ i.val ∧ w = v) : BuilderPath body n width h seed out := by
  refine historyOfCall (fun z => z.2.2.val ≤ n ∧ z.2.1.val.length = seed.val.length + z.2.2.val)
    (fun y => y.2.val.length = seed.val.length + n ∧ GraphRoom y.2.val.length width) call (by simp) ?_
  rintro ⟨heap,v,i⟩ ⟨lt,len⟩ r run
  dsimp only at lt len
  have room := requestRoom (show v.val.length ≤ 2^32 by omega) item
  refine ⟨⟨lt,len,room⟩,?_⟩
  have edge := step heap v i r run
  match r with
  | .cont (_,w,j) =>
    obtain ⟨more,next,x,push⟩ := edge
    simp only [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
    omega
  | .done (_,w) =>
    obtain ⟨ge,rfl⟩ := edge
    exact ⟨by dsimp only; omega,room⟩

def ThunkPath (body : ThunkBody) (n : Nat) (h : eval.heap.Heap) (out : ThunkResult) :=
  History body (fun z _ => z.2.2.val ≤ n ∧ z.2.1.val.length = z.2.2.val ∧
    GraphRoom z.2.1.val.length idBytes) (h,alloc.vec.Vec.new _,0#usize) out ∧
  out.2.val.length = n ∧ GraphRoom out.2.val.length idBytes

theorem thunkPath {body : ThunkBody} {n h out} (le : n ≤ 2^30)
    (call : loop body (h,alloc.vec.Vec.new _,0#usize) = ok out)
    (step : ∀ heap v i r, body (heap,v,i) = ok r →
      match r with
      | .cont (_,w,j) => i.val < n ∧ j.val = i.val+1 ∧ ∃ x, v.push x = ok w
      | .done (_,w) => n ≤ i.val ∧ w = v) : ThunkPath body n h out := by
  have path := builderPath (n := n) (seed := alloc.vec.Vec.new _) (by simp; omega)
    (show idBytes ≤ 40 by decide) call (fun heap v i r eq => by
      have edge := step heap v i r eq
      rcases r with ⟨_,_,_⟩ | ⟨_,_⟩ <;> exact edge)
  simpa [BuilderPath,ThunkPath] using path

abbrev rowsBody (d n path : Usize) (z : ThunkCursor) :=
  rows_list_loop.body d n path z.1 z.2.1 z.2.2

def RowsRaw (h : eval.heap.Heap) (sup : Sup) (d n : Usize) (y : SupplyResult) :=
  rows_list h sup d n = ok y ∧ n.val ≤ 2^30 ∧ ∃ base path h1 out,
    eval.cells.instance_path h sup.instance = ok base ∧
    eval.cells.path_push h base (.Label sup.label) = ok (path,h1) ∧
    ThunkPath (rowsBody d n path) n.val h1 out

theorem rowsRaw {h sup d n y} (le : (n : Usize).val ≤ 2^30)
    (call : rows_list h sup d n = ok y) : RowsRaw h sup d n y := by
  refine ⟨call,le,?_⟩
  unfold rows_list at call
  obtain ⟨base,read,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨path,h1⟩,make,call⟩ := (bind_eq_ok ..).mp call
  simp only [uncurry] at call
  obtain ⟨out,run,-⟩ := (bind_eq_ok ..).mp call
  refine ⟨base,path,h1,out,read,make,thunkPath le run ?_⟩
  intro heap v i r body
  dsimp only [rowsBody,rows_list_loop.body] at body
  split at body
  · obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨p,h2⟩,-,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨⟨row,h3⟩,-,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨⟨x,h4⟩,-,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨⟨t,h5⟩,-,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
  · cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩

abbrev readyBody (vs : alloc.vec.Vec Usize) (z : ThunkCursor) :=
  reads_top_loop0_loop1.body vs z.1 z.2.1 z.2.2

def ListFinish (h : eval.heap.Heap) (os : OutcomeVec) : Prop :=
  ∃ strict hv, eval.outcomes.strict h os.deref = ok (strict,hv) ∧ StrictSources h os.deref strict hv ∧
    ∀ vs, strict = .Values vs → ValuePath os.deref vs ∧ ∃ out,
      ThunkPath (readyBody vs) vs.val.length hv out

theorem listFinish {γ : Type} {h v os r} (le : (os : OutcomeVec).val.length ≤ 2^30)
    {nodes} (word : Usize.max = 2^64-1) (wf : WfHeap nodes h) (small : CellsSmall h) (limit : h.cells.val.length ≤ visitCells)
    (call : gvrListFin (γ := γ) h v os = ok r) : ListFinish h os := by
  unfold gvrListFin at call
  obtain ⟨⟨strict,hv⟩,test,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨strict,hv,test,strictSources word test (fun _ _ => ⟨nodes,h,heapExtends_refl _,wf,limit.trans (by decide),.inr ⟨wf,small,limit⟩⟩),?_⟩
  rintro vs rfl
  have path := valuePath (by simpa using le) test
  have len : vs.val.length = os.val.length := by simpa using path.2.1
  simp only [Std.uncurry_apply_pair] at call
  obtain ⟨out,run,-⟩ := (bind_eq_ok ..).mp call
  refine ⟨path,out,thunkPath (len.le.trans le) run ?_⟩
  intro heap u i cf body
  dsimp only [readyBody,reads_top_loop0_loop1.body] at body
  split at body
  · obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨t,h1⟩,-,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
  · cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩

end Lemma.Machine.GlobalBytes
