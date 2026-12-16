module
public import Proofs.Machine.BytesStoreRun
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

abbrev BuilderWrite (α : Type) := eval.heap.Heap → Usize → α → eval.heap.Heap → Prop

def BuilderPath {α : Type} (body : Builder α) (n width : Nat) (h : eval.heap.Heap)
    (seed : alloc.vec.Vec α) (out : eval.heap.Heap × alloc.vec.Vec α) (write : BuilderWrite α) :=
  History body (fun z r => z.2.2.val ≤ n ∧ z.2.1.val.length = seed.val.length + z.2.2.val ∧
    GraphRoom z.2.1.val.length width ∧ match r with
    | .cont (heap,w,_) => ∃ x, z.2.1.push x = ok w ∧ write z.1 z.2.2 x heap
    | .done y => y = (z.1,z.2.1)) (h,seed,0#usize) out ∧
  out.2.val.length = seed.val.length + n ∧ GraphRoom out.2.val.length width

theorem builderPath {α : Type} {body : Builder α} {n width h out} {seed : alloc.vec.Vec α}
    (write : BuilderWrite α) (le : seed.val.length + n ≤ 2^32) (item : width ≤ 40)
    (call : loop body (h,seed,0#usize) = ok out)
    (step : ∀ heap v i r, body (heap,v,i) = ok r →
      match r with
      | .cont (hv,w,j) => i.val < n ∧ j.val = i.val+1 ∧ ∃ x, v.push x = ok w ∧
          StoreRun heap hv (write heap i x hv)
      | .done y => n ≤ i.val ∧ y = (heap,v)) :
    out.2.val.length = seed.val.length + n ∧
      StoreRun h out.1 (BuilderPath body n width h seed out write) := by
  unfold BuilderPath
  suffices ∀ {P : Prop}, StoreRun h out.1 P ∧
      (out.2.val.length = seed.val.length + n ∧ GraphRoom out.2.val.length width) →
      out.2.val.length = seed.val.length + n ∧ StoreRun h out.1
        (P ∧ out.2.val.length = seed.val.length + n ∧ GraphRoom out.2.val.length width) by
    apply this
    refine StoreRun.history Prod.fst Prod.fst
      (fun z => z.2.2.val ≤ n ∧ z.2.1.val.length = seed.val.length + z.2.2.val)
      (fun y => y.2.val.length = seed.val.length + n ∧ GraphRoom y.2.val.length width) call (by simp) ?_
    rintro ⟨heap,v,i⟩ ⟨lt,len⟩ r run
    dsimp only at lt len
    have room := requestRoom (show v.val.length ≤ 2^32 by omega) item
    have edge := step heap v i r run
    match r with
    | .cont (hv,w,j) =>
      obtain ⟨more,next,x,push,paid⟩ := edge
      refine ⟨paid.map (fun path => ⟨lt,len,room,x,push,path⟩),?_⟩
      simp only [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
      omega
    | .done y =>
      obtain ⟨ge,rfl⟩ := edge
      exact ⟨.same ⟨lt,len,room,rfl⟩,by dsimp only; omega,room⟩
  exact fun ⟨run,last⟩ => ⟨last.1,run.map fun work => ⟨work,last⟩⟩

abbrev ThunkPath (body : ThunkBody) (n : Nat) (h : eval.heap.Heap) (out : ThunkResult)
    (write : BuilderWrite Usize) := BuilderPath body n idBytes h (alloc.vec.Vec.new _) out write

theorem thunkPath {body : ThunkBody} {n h out} (write : BuilderWrite Usize) (le : n ≤ 2^30)
    (call : loop body (h,alloc.vec.Vec.new _,0#usize) = ok out)
    (step : ∀ heap v i r, body (heap,v,i) = ok r →
      match r with
      | .cont (hv,w,j) => i.val < n ∧ j.val = i.val+1 ∧ ∃ x, v.push x = ok w ∧
          StoreRun heap hv (write heap i x hv)
      | .done y => n ≤ i.val ∧ y = (heap,v)) :
    out.2.val.length = n ∧ StoreRun h out.1 (ThunkPath body n h out write) := by
  obtain ⟨len,run⟩ := builderPath (body := body) (n := n) (seed := alloc.vec.Vec.new _)
    write (by simp; omega) (show idBytes ≤ 40 by decide) call (fun heap v i r eq => by
      have edge := step heap v i r eq
      rcases r with ⟨_,_,_⟩ | ⟨_,_⟩ <;> exact edge)
  exact ⟨by simpa using len,run⟩

def DoneStorage (s : eval.outcome.Stepped) (hv : eval.heap.Heap) :=
  ∀ rs o, s = .Done rs o → HeapBytes hv

def RowWrites (d path : Usize) : BuilderWrite Usize := fun h i t hv =>
  ∃ j p h1 row h2 x h3, i + 1#usize = ok j ∧ DraftCall h (.PathPush path (.Position j)) p h1 ∧
    DraftCall h1 (.Instance d p (alloc.vec.Vec.new _).deref) row h2 ∧
    DraftCall h2 (.Inst row) x h3 ∧ DraftCall h3 (.Ready x) t hv

abbrev rowsBody (d n path : Usize) (z : ThunkCursor) :=
  rows_list_loop.body d n path z.1 z.2.1 z.2.2

def RowsRaw (h : eval.heap.Heap) (sup : Sup) (d n : Usize) (y : SupplyResult) :=
  rows_list h sup d n = ok y ∧ n.val ≤ 2^30 ∧ ∃ base path h1 out id,
    eval.cells.instance_path h sup.instance = ok base ∧
    eval.cells.path_push h base (.Label sup.label) = ok (path,h1) ∧
    DraftCall h (.PathPush base (.Label sup.label)) path h1 ∧
    ThunkPath (rowsBody d n path) n.val h1 out (RowWrites d path) ∧
    DraftCall out.1 (.List out.2.deref) id y.2 ∧ y.1 = .Done (alloc.vec.Vec.new _) (.Val id)

theorem rowsRaw {h sup d n nodes} {y : SupplyResult} (le : (n : Usize).val ≤ 2^30)
    (wf : WfHeap nodes h) (spare : y.2.cells.val.length < Usize.max) (post : DoneStorage y.1 y.2)
    (call : rows_list h sup d n = ok y) : RowsRaw h sup d n y := by
  refine ⟨call,le,?_⟩
  unfold rows_list at call
  obtain ⟨base,read,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨path,h1⟩,make,call⟩ := (bind_eq_ok ..).mp call
  simp only [uncurry] at call
  obtain ⟨⟨last,ts⟩,run,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨id,hv⟩,put,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  have built : StoreRun h1 last (ThunkPath (rowsBody d n path) n.val h1 (last,ts) (RowWrites d path)) := by
    refine (thunkPath (body := rowsBody d n path) (RowWrites d path) le run ?_).2
    intro heap v i r body
    dsimp only [rowsBody,rows_list_loop.body] at body
    split at body
    · obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨p,h2⟩,pos,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨row,h3⟩,inst,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨x,h4⟩,val,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨t,h5⟩,ready,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      unfold eval.cells.path_push at pos
      unfold eval.cells.make_instance at inst
      unfold eval.cells.value_inst at val
      unfold eval.cells.thunk_ready at ready
      refine ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push,?_⟩
      exact ((StoreRun.intern pos).join (.intern inst) And.intro).join
        ((StoreRun.intern val).join (.intern ready) And.intro)
        fun a b => ⟨j,p,h2,row,h3,x,h4,inc,a.1,a.2,b⟩
    cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩
  unfold eval.cells.path_push at make
  unfold eval.cells.value_list at put
  have history := (StoreRun.intern make).join (built.join (.intern put) And.intro) And.intro
  obtain ⟨label,work,done⟩ := history.finish wf spare (post _ _ rfl)
  exact ⟨base,path,h1,(last,ts),id,read,make,label,work,done,rfl⟩

abbrev readyBody (vs : alloc.vec.Vec Usize) (z : ThunkCursor) :=
  reads_top_loop0_loop1.body vs z.1 z.2.1 z.2.2

def ReadyWrite (vs : alloc.vec.Vec Usize) : BuilderWrite Usize := fun h i t hv =>
  ∃ x, vs.val[i.val]? = some x ∧ DraftCall h (.Ready x) t hv

def ListFinish (h : eval.heap.Heap) (os : OutcomeVec) (y : SupplyResult) : Prop :=
  ∃ strict hv, eval.outcomes.strict h os.deref = ok (strict,hv) ∧ StrictSources h os.deref strict hv ∧
    ∀ vs, strict = .Values vs → ValuePath os.deref vs ∧ ∃ out id,
      ThunkPath (readyBody vs) vs.val.length hv out (ReadyWrite vs) ∧
      DraftCall out.1 (.List out.2.deref) id y.2 ∧ ∃ reads, y.1 = .Done reads (.Val id)

theorem listFinish {γ : Type} {h v os} {y : SupplyResult} (le : (os : OutcomeVec).val.length ≤ 2^30)
    {nodes} (wf : WfHeap nodes h) (limit : h.cells.val.length ≤ visitCells) (spare : y.2.cells.val.length < Usize.max) (post : DoneStorage y.1 y.2)
    (call : gvrListFin (γ := γ) h v os = ok (.done y)) : ListFinish h os y := by
  unfold gvrListFin at call
  obtain ⟨⟨strict,hv⟩,test,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨strict,hv,test,strictSources test ?_,?_⟩
  · rintro o rfl
    simp only [Std.uncurry_apply_pair] at call
    cases Result.ok_injective call
    exact ⟨nodes,h,heapExtends_refl _,wf,limit.trans (by decide),
      .inl (storePrefix (heapExtends_refl _) (post _ _ rfl))⟩
  rintro vs rfl
  have same := s1_strict_values_heap test
  subst hv
  have path := valuePath (by simpa using le) test
  have len : vs.val.length = os.val.length := by simpa using path.2.1
  simp only [Std.uncurry_apply_pair] at call
  obtain ⟨⟨last,ts⟩,run,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨id,heap⟩,put,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  unfold eval.cells.value_list at put
  refine ⟨path,(last,ts),id,?_⟩
  suffices built : StoreRun h last (ThunkPath (readyBody vs) vs.val.length h (last,ts) (ReadyWrite vs)) by
    obtain ⟨work,done⟩ := (built.join (.intern put) And.intro).finish wf spare (post _ _ rfl)
    exact ⟨work,done,v,rfl⟩
  refine (thunkPath (body := readyBody vs) (ReadyWrite vs) (len.le.trans le) run ?_).2
  intro heap u i cf body
  dsimp only [readyBody,reads_top_loop0_loop1.body] at body
  split at body
  · obtain ⟨x,idx,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨t,h1⟩,make,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    unfold eval.cells.thunk_ready at make
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push,
      (StoreRun.intern make).map fun paid => ⟨x,QueryCanon.vec_index_eq_ok idx,paid⟩⟩
  cases Result.ok_injective body
  exact ⟨by scalar_tac,rfl⟩

end Lemma.Machine.GlobalBytes
