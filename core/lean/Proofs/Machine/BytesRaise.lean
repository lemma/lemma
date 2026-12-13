module
public import Proofs.Machine.BytesSources
public import Proofs.Machine.BytesChains
public import Proofs.Steps.ListsATop

/-! The two fresh subject vectors and the three drafts of a raised violation. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.outcomes Lemma.eval.given

namespace Lemma.Machine.GlobalBytes

abbrev BindCursor := alloc.vec.Vec eval.heap.Bind × Usize × Bool
abbrev bindBody (h : eval.heap.Heap) (z : BindCursor) :=
  eval.cells.frame_binds_loop.body h z.1 z.2.1 z.2.2
abbrev enclosingBody (v : alloc.vec.Vec eval.heap.Bind) (z : RawCursor eval.heap.Enclosing) :=
  eval.cells.frame_enclosing_loop.body v z.1 z.2

def EnclosingPath (h : eval.heap.Heap) (f : Usize) (en : alloc.vec.Vec eval.heap.Enclosing) :=
  ∃ v, eval.cells.frame_binds h f = ok v ∧
    History (bindBody h) (fun z _ => GraphRoom z.1.val.length bindBytes)
      (alloc.vec.Vec.new _,f,false) v ∧ GraphRoom v.val.length bindBytes ∧
    CountedPushPath (enclosingBody v) v.val.length enclosingBytes (alloc.vec.Vec.new _) en

theorem enclosingPath {h h' f en nodes} (ext : HeapExtends h h') (wf : WfHeap nodes h') (cap : h.cells.val.length ≤ 2^56)
    (call : eval.cells.frame_enclosing h f = ok en) : EnclosingPath h f en := by
  unfold eval.cells.frame_enclosing at call
  obtain ⟨v,read,build⟩ := (bind_eq_ok ..).mp call
  have limit : 2^56 ≤ graphLimit := by decide
  have chain : History (bindBody h) (fun z _ => GraphRoom z.1.val.length bindBytes)
      (alloc.vec.Vec.new _,f,false) v ∧ v.val.length ≤ 2^56 := by
    refine historyOfCall (fun z : BindCursor =>
      z.1.val.length = 0 ∨ z.1.val.length + z.2.1.val ≤ h.cells.val.length)
      (fun w => w.val.length ≤ 2^56) read (.inl rfl) ?_
    rintro ⟨w,i,b⟩ inv r body
    dsimp only at inv
    have le : w.val.length ≤ 2^56 := by omega
    refine ⟨graphRoomOf (le.trans limit) (by decide),?_⟩
    dsimp only [bindBody,eval.cells.frame_binds_loop.body] at body
    split at body
    · cases Result.ok_injective body
      exact le
    obtain ⟨c,idx,body⟩ := (bind_eq_ok ..).mp body
    have pos := QueryCanon.vec_index_eq_ok idx
    cases c <;> simp at body
    · cases body
      exact inv
    rename_i j o binder parent
    have lt := wf.2.1 _ _ (ext.cell pos) parent.val (by simp [cellParts])
    have cur := (List.getElem?_eq_some_iff.mp pos).1
    obtain ⟨u,push,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    right
    simp only [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
    omega
  refine ⟨v,read,chain.1,graphRoomOf (chain.2.trans limit) (by decide),
    pushPathBound (graphFit (by simpa using chain.2.trans limit) (by decide)) (by decide) build ?_⟩
  intro u i r body
  dsimp only [enclosingBody,eval.cells.frame_enclosing_loop.body] at body
  split at body
  · obtain ⟨b,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
  · cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩

def RaisePath (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize) (req : eval.heap.Requirement)
    (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  raise ctx h f req = ok (o,hv) ∧ ∃ path member en subjectId h1 rd src h2 id,
    subject ctx h f = ok (subjectId,h1) ∧ eval.cells.frame_enclosing h f = ok en ∧
    EnclosingPath h f en ∧ DraftCall h (.Subject path member en.deref) subjectId h1 ∧
    source ctx h f req = ok (src,h2) ∧ eval.heap.req_draft req = ok rd ∧
    DraftCall h1 (.Source subjectId rd) src h2 ∧ o = .Violation id ∧
    DraftCall h2 (.Violation (Array.to_slice (Array.make 1#usize [src]))) id hv

def ReqSpace (r : eval.heap.Requirement) := ∀ t, r = .Shape t → TypeSpace t

theorem sourceSpace {r d} (space : ReqSpace r) (draft : eval.heap.req_draft r = ok d)
    (id : Usize) : ShapeSpace (.Source id d) := by
  intro i t eq
  cases eq
  cases r <;> simp [eval.heap.req_draft,bind_eq_ok] at draft
  exact space t (by rw [draft])

def SourceCall (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize)
    (req : eval.heap.Requirement) (src : Usize) (h2 : eval.heap.Heap) :=
  ∃ path member en sub h1 rd,
    subject ctx h f = ok (sub,h1) ∧ eval.cells.frame_enclosing h f = ok en ∧
    EnclosingPath h f en ∧ DraftCall h (.Subject path member en.deref) sub h1 ∧
    source ctx h f req = ok (src,h2) ∧ eval.heap.req_draft req = ok rd ∧
    DraftCall h1 (.Source sub rd) src h2

/-- Both raise and raise_all make a subject before interning each source.
Use the eventual destination to pay for the two intermediate stores. -/
theorem sourceCall {ctx h f req src h2} (light : Replay.LightInv h)
    (room : h2.cells.val.length < Usize.max ∨ h.cells.val.length + 2 < Usize.max) (space : ReqSpace req)
    (make : source ctx h f req = ok (src,h2)) :
    h2.cells.val.length ≤ h.cells.val.length + 2 ∧ HeapExtends h h2 ∧ Replay.LightInv h2 ∧ src.val < h2.cells.val.length ∧
    ∀ {nodes h' hv}, HeapExtends h h' → WfHeap nodes h' → h.cells.val.length ≤ 2^56 →
      HeapExtends h2 hv → HeapBytes hv → SourceCall ctx h f req src h2 := by
  have mk := make
  unfold source at mk
  obtain ⟨⟨sub,h1⟩,get,mk⟩ := (bind_eq_ok ..).mp mk
  simp only [Std.uncurry_apply_pair] at mk
  obtain ⟨rd,draft,mk⟩ := (bind_eq_ok ..).mp mk
  have run := get
  unfold subject at run
  obtain ⟨inst,-,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨path,-,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨d,-,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨owner,-,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨member,-,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨en,build,run⟩ := (bind_eq_ok ..).mp run
  have upper {a b : eval.heap.Heap} {d id} (call : a.intern d = ok (id,b)) :
      b.cells.val.length ≤ a.cells.val.length + 1 := by
    rcases Replay.intern_ok_shape call with ⟨-,rfl⟩ | ⟨-,eq,-⟩
    · exact Nat.le_succ _
    exact eq.le
  have bound := (upper mk).trans (Nat.add_le_add_right (upper run) 1)
  have endRoom : h2.cells.val.length < Usize.max := by omega
  have one := Replay.intern_ok_light light run ((Replay.intern_ok_len mk).trans_lt endRoom)
  have two := Replay.intern_ok_light (Replay.lightInv_of_internLight one) mk endRoom
  obtain ⟨cell,getCell,-⟩ := two.2.2.2.2.1
  refine ⟨bound,heapExtends_trans one.1 two.1,Replay.lightInv_of_internLight two,
    (List.getElem?_eq_some_iff.mp getCell).1,?_⟩
  intro nodes h' hv ext wf cap last bytes
  exact ⟨path,member,en,sub,h1,rd,get,build,enclosingPath ext wf cap build,
    draftCall run (storePrefix (heapExtends_trans two.1 last) bytes),make,draft,
    draftCall mk (storePrefix last bytes) (sourceSpace space draft sub)⟩

theorem raisePathPrefix {finalHeap ctx h h' f req o hv nodes} (ext : HeapExtends h h') (wf : WfHeap nodes h')
    (cap : h.cells.val.length ≤ 2^56) (light : Replay.LightInv h)
    (pre : HeapExtends hv finalHeap) (bytes : HeapBytes finalHeap) (endRoom : hv.cells.val.length < Usize.max) (space : ReqSpace req)
    (call : raise ctx h f req = ok (o,hv)) :
    RaisePath ctx h f req o hv := by
  refine ⟨call,?_⟩
  unfold raise at call
  obtain ⟨⟨src,h2⟩,make,call⟩ := (bind_eq_ok ..).mp call
  simp only [Std.uncurry_apply_pair,lift,bind_ok] at call
  obtain ⟨⟨id,hv'⟩,put,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  obtain ⟨-,-,light',-,paid⟩ := sourceCall light (.inl ((Replay.intern_ok_len put).trans_lt endRoom)) space make
  have last := Replay.intern_ok_light light' put endRoom
  obtain ⟨path,member,en,sub,h1,rd,get,build,walk,one,eq,draft,two⟩ := paid ext wf cap (heapExtends_trans last.1 pre) bytes
  exact ⟨path,member,en,sub,h1,rd,src,h2,id,get,build,walk,one,eq,draft,two,rfl,
    draftCall put (storePrefix pre bytes)⟩

theorem raisePathExt {ctx h h' f req o hv nodes} (ext : HeapExtends h h') (wf : WfHeap nodes h')
    (cap : h.cells.val.length ≤ 2^56) (light : Replay.LightInv h)
    (bytes : HeapBytes hv) (endRoom : hv.cells.val.length < Usize.max) (space : ReqSpace req)
    (call : raise ctx h f req = ok (o,hv)) :
    RaisePath ctx h f req o hv :=
  raisePathPrefix ext wf cap light (heapExtends_refl _) bytes endRoom space call

theorem raisePath {ctx h f req o hv nodes} (wf : WfHeap nodes h)
    (cap : h.cells.val.length ≤ 2^56)
    (bytes : HeapBytes hv) (endRoom : hv.cells.val.length < Usize.max) (space : ReqSpace req)
    (call : raise ctx h f req = ok (o,hv)) :
    RaisePath ctx h f req o hv :=
  raisePathExt (heapExtends_refl _) wf cap (Replay.lightInv_of_wf wf) bytes endRoom space call

def WrongPath (ctx : eval.context.Ctx) (h : eval.heap.Heap) (sup : Sup)
    (y : eval.outcome.Stepped × eval.heap.Heap) :=
  wrong ctx h sup = ok y ∧ (TypeSpace sup.ty ∧ TypeCopy sup.ty) ∧ ∃ o, y.1 = .Done (alloc.vec.Vec.new _) o ∧
    RaisePath ctx h sup.frame (.Shape sup.ty) o y.2

theorem wrongPath {ctx h sup y c L m es Φ I l T} (env : StepEnvCore ctx h c L m es)
    (rep : SupRep ctx.program.exprs.nodes.val h sup Φ I l T) (small : CellsSmall h)
    (cap : h.cells.val.length ≤ visitCells) (room : h.cells.val.length + 3 < Usize.max)
    (space : TypeSpace (sup : Sup).ty) (call : wrong ctx h sup = ok y) : WrongPath ctx h sup y := by
  obtain ⟨out,last,eq,-,len,sm,wf,-⟩ := gvr_wrong Lists.gvRaise_proof env rep room small
  cases Result.ok_injective (eq.symm.trans call)
  refine ⟨call,⟨space,typeCopy space⟩,?_⟩
  unfold wrong at call
  rw [space.1,bind_ok] at call
  obtain ⟨⟨o,hv⟩,make,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  exact ⟨out,rfl,raisePath env.2.1.2.2.1 (cap.trans (by decide)) (visitBytes wf sm (by dsimp only; omega))
    (Replay.wf_room wf) (by intro t eq; cases eq; exact space) make⟩

end Lemma.Machine.GlobalBytes
