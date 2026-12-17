module
public import Proofs.Machine.BytesBuilders

/-! Both input lengths precede the first append push. Top stops at the smaller of the requested count and the actual list length. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists Lemma.eval.steps Lemma.eval.lists

namespace Lemma.Machine.GlobalBytes

abbrev leftBody (vs : Slice Usize) (n : Usize) (z : ThunkCursor) :=
  append_out_loop0.body vs n z.1 z.2.1 z.2.2
abbrev rightBody (vs : Slice Usize) (n : Usize) (z : ThunkCursor) :=
  append_out_loop1.body vs n z.1 z.2.1 z.2.2

def AppendWrite (vs : Slice Usize) (side : Usize) : BuilderWrite Usize :=
  fun h i t hv => ∃ v, vs.index_usize side = ok v ∧ ElementWrites h v i t hv

def ListAppendPath (h : eval.heap.Heap) (vs : Slice Usize) (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  append_out h vs = ok (some o,hv) ∧ ∃ a b m n h1 u h2 w id,
    vs.index_usize 0#usize = ok a ∧ vs.index_usize 1#usize = ok b ∧
    eval.cells.list_len h a = ok (some m) ∧ eval.cells.list_len h b = ok (some n) ∧
    ThunkPath (leftBody vs m) m.val h (h1,u) (AppendWrite vs 0#usize) ∧
    BuilderPath (rightBody vs n) n.val idBytes h1 u (h2,w) (AppendWrite vs 1#usize) ∧
    w.val.length = m.val + n.val ∧ DraftCall h2 (.List w.deref) id hv ∧ o = .Val id

theorem listAppendPath {h vs o hv nodes} (wf : WfHeap nodes h) (spare : hv.cells.val.length < Usize.max)
    (small : CellsSmall h) (bytes : HeapBytes hv)
    (call : append_out h vs = ok (some o,hv)) : ListAppendPath h vs o hv := by
  refine ⟨call,?_⟩
  dsimp only [append_out] at call
  split at call
  · cases Result.ok_injective call
  obtain ⟨a,ia,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨ma,la,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨b,ib,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨nb,lb,call⟩ := (bind_eq_ok ..).mp call
  obtain _ | m := ma
  · cases Result.ok_injective call
  obtain _ | n := nb
  · cases Result.ok_injective call
  obtain ⟨⟨h1,u⟩,left,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨h2,w⟩,right,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨id,h3⟩,put,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  have lm := listSize small la
  have ln := listSize small lb
  have first : u.val.length = m.val ∧ StoreRun h h1
      (ThunkPath (leftBody vs m) m.val h (h1,u) (AppendWrite vs 0#usize)) := by
    refine thunkPath (body := leftBody vs m) (AppendWrite vs 0#usize) lm left ?_
    intro x v i r body
    dsimp only [leftBody,append_out_loop0.body] at body
    split at body
    · obtain ⟨y,get,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨t,h4⟩,elt,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨z,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push,
        (elementWrites elt).map fun paid => ⟨y,get,paid⟩⟩
    cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩
  have last : w.val.length = u.val.length + n.val ∧ StoreRun h1 h2
      (BuilderPath (rightBody vs n) n.val idBytes h1 u (h2,w) (AppendWrite vs 1#usize)) := by
    refine builderPath (body := rightBody vs n) (n := n.val) (AppendWrite vs 1#usize)
      (by rw [first.1]; omega) (by decide) right ?_
    intro x v i r body
    dsimp only [rightBody,append_out_loop1.body] at body
    split at body
    · obtain ⟨y,get,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨t,h4⟩,elt,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨z,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push,
        (elementWrites elt).map fun paid => ⟨y,get,paid⟩⟩
    cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩
  obtain ⟨one,two,done⟩ := (first.2.join (last.2.join (.intern put) And.intro) And.intro).finish wf spare bytes
  exact ⟨a,b,m,n,h1,u,h2,w,id,ia,ib,la,lb,one,two,by rw [last.1,first.1],done,rfl⟩

abbrev takeBody (v wanted n : Usize) (z : ThunkCursor) :=
  eval.cells.as_list_prefix_loop.body v wanted n z.1 z.2.1 z.2.2

def TakeWrites (v wanted n : Usize) (z : ThunkCursor)
    (r : ControlFlow ThunkCursor (alloc.vec.Vec Usize × eval.heap.Heap)) :=
  z.2.1.val.length = z.2.2.val ∧ z.2.2.val ≤ min wanted.val n.val ∧
  GraphRoom z.2.1.val.length idBytes ∧ match r with
    | .cont (heap,w,_) => ∃ t, z.2.1.push t = ok w ∧ ElementWrites z.1 v z.2.2 t heap
    | .done y => y = (z.2.1,z.1)

def TakePath (h : eval.heap.Heap) (v wanted n : Usize) (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  ∃ ts h1 id, eval.cells.as_list_prefix h v wanted = ok (ts,h1) ∧
    History (takeBody v wanted n) (TakeWrites v wanted n) (h,alloc.vec.Vec.new _,0#usize) (ts,h1) ∧
    ts.val.length = min wanted.val n.val ∧ DraftCall h1 (.List ts.deref) id hv ∧ o = .Val id

theorem takePath {h v wanted n ts h1 id hv nodes} (wf : WfHeap nodes h) (post : WfHeap nodes hv)
    (small : CellsSmall h) (bytes : HeapBytes hv)
    (len : eval.cells.list_len h v = ok (some n)) (read : eval.cells.as_list_prefix h v wanted = ok (ts,h1))
    (put : h1.intern (.List ts.deref) = ok (id,hv)) : TakePath h v wanted n (.Val id) hv := by
  have cap := listSize small len
  have run := read
  simp only [eval.cells.as_list_prefix,len,bind_ok] at run
  have path : StoreRun h h1 (History (takeBody v wanted n) (TakeWrites v wanted n)
      (h,alloc.vec.Vec.new _,0#usize) (ts,h1)) ∧ ts.val.length = min wanted.val n.val := by
    refine StoreRun.history Prod.fst Prod.snd
      (fun z => z.2.1.val.length = z.2.2.val ∧ z.2.2.val ≤ min wanted.val n.val)
      (fun y => y.1.val.length = min wanted.val n.val) run (by simp) ?_
    rintro ⟨x,u,i⟩ ⟨count,le⟩ r body
    dsimp only at count le
    have room := rawRoom (show u.val.length ≤ 2^30 by omega) (show idBytes ≤ 16 by decide)
    dsimp only [takeBody,eval.cells.as_list_prefix_loop.body] at body
    split at body
    · split at body
      · obtain ⟨⟨t,h2⟩,elt,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
        cases Result.ok_injective body
        have step : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
        refine ⟨(elementWrites elt).map fun paid => ⟨count,le,room,t,push,paid⟩,?_⟩
        simp only [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
        scalar_tac
      cases Result.ok_injective body
      exact ⟨.same ⟨count,le,room,rfl⟩,by scalar_tac⟩
    cases Result.ok_injective body
    exact ⟨.same ⟨count,le,room,rfl⟩,by scalar_tac⟩
  obtain ⟨work,done⟩ := (path.1.join (.intern put) And.intro).finish wf (Replay.wf_room post) bytes
  exact ⟨ts,h1,id,read,work,path.2,done,rfl⟩

def CountRead (h : eval.heap.Heap) (id : Usize) (c : Count) :=
  top_count h id = ok (some c) ∧
  ((∃ num q, h.cells.val[id.val]? = some (.Num num) ∧ NumberRead h num q ∧ count_of q = ok c) ∨
   ∃ b, ((∃ x d q, h.cells.val[id.val]? = some (.Radical x d) ∧ QuadraticRead h x q ∧
      math.radical_order.single q = ok b) ∨
     (∃ x d, h.cells.val[id.val]? = some (.Pair x d) ∧ PairRead h x b)) ∧
     ∃ opt, math.radical_order.as_rational b = ok opt ∧
       match opt with | none => c = .Not | some q => count_of q = ok c)

theorem countRead {h id c nodes} (wf : WfHeap nodes h) (call : top_count h id = ok (some c)) :
    CountRead h id c := by
  refine ⟨call,?_⟩
  obtain ⟨cell,get,call⟩ := (bind_eq_ok ..).mp call
  have pos := QueryCanon.vec_index_eq_ok get
  cases cell <;> try cases Result.ok_injective call
  case Num num =>
    obtain ⟨q,read,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨_,count,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact .inl ⟨num,q,pos,numberRead (wf.inv.valid _ _ pos) read,count⟩
  case' Radical x d =>
    obtain ⟨q,read,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨b,one,call⟩ := (bind_eq_ok ..).mp call
    refine .inr ⟨b,.inl ⟨x,d,q,pos,quadraticRead wf read,one⟩,?_⟩
  case' Pair x d =>
    obtain ⟨b,read,call⟩ := (bind_eq_ok ..).mp call
    refine .inr ⟨b,.inr ⟨x,d,pos,pairRead wf read⟩,?_⟩
  all_goals
    obtain ⟨opt,num,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨opt,num,?_⟩
    cases opt
    · cases Result.ok_injective call; rfl
    obtain ⟨_,count,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact count

def TopPath (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize) (vs : Slice Usize)
    (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  top_out ctx h f vs = ok (some o,hv) ∧ ∃ v id n c,
    vs.index_usize 1#usize = ok id ∧ CountRead h id c ∧
    vs.index_usize 0#usize = ok v ∧ eval.cells.list_len h v = ok (some n) ∧ match c with
    | .Not => RaisePath ctx h f (.CountWhole id) o hv
    | .Some k => TakePath h v k n o hv
    | .More => TakePath h v n n o hv

theorem topPath {ctx h f vs o hv nodes} (wf : WfHeap nodes h) (small : CellsSmall h)
    (limit : h.cells.val.length ≤ visitCells) (post : WfHeap nodes hv) (bytes : HeapBytes hv)
    (call : top_out ctx h f vs = ok (some o,hv)) : TopPath ctx h f vs o hv := by
  refine ⟨call,?_⟩
  dsimp only [top_out] at call
  split at call
  · cases Result.ok_injective call
  obtain ⟨id,idx,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨opt,get,call⟩ := (bind_eq_ok ..).mp call
  obtain _ | c := opt
  · cases Result.ok_injective call
  obtain ⟨v,atList,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨len,lc,call⟩ := (bind_eq_ok ..).mp call
  obtain _ | n := len
  · cases Result.ok_injective call
  refine ⟨v,id,n,c,idx,countRead wf get,atList,lc,?_⟩
  cases c with
  | Not =>
    obtain ⟨⟨y,h1⟩,raise,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact raisePath wf (limit.trans (by decide)) bytes (Replay.wf_room post) (by intro t eq; cases eq) raise
  | Some | More =>
    obtain ⟨⟨ts,h1⟩,take,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨x,h2⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact takePath wf post small bytes lc take put

end Lemma.Machine.GlobalBytes
