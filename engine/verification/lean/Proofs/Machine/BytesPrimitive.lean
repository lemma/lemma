module
public import Proofs.F1.OperandPair
public import Proofs.Machine.BytesExactWrites
public import Proofs.Machine.BytesPrimitiveApply

/-! The operand builder, including a rejected operand after a nonempty prefix.
The three copy loops have the same generated body at their respective types. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.outcomes

namespace Lemma.Machine.GlobalBytes

def OperandRead (h : eval.heap.Heap) (v : Usize) (o : Option primitives.Operand) :=
  eval.cells.operand_of h v = ok o ∧ ∃ c, h.cells.val[v.val]? = some c ∧
  (∀ x, o = some x → OperandRoom x) ∧
  match c with
  | .Num x | .Amount x .Ratio => ∃ r, NumberRead h x r
  | .Amount x (.Dimension s) => ∃ r ds w, NumberRead h x r ∧ h.dims_of s = ok ds ∧
      eval.copies.copy_dimension ds = ok w ∧ w.val = ds.val ∧
      CountedPushPath (copyBody ds) ds.val.length dimBytes (alloc.vec.Vec.new _) w
  | .Radical _ s | .Pair _ s => ∃ sc ds w, ScalarRead h v (some sc) ∧ h.dims_of s = ok ds ∧
      eval.copies.copy_dimension ds = ok w ∧ w.val = ds.val ∧
      CountedPushPath (copyBody ds) ds.val.length dimBytes (alloc.vec.Vec.new _) w
  | .Text s => ∃ xs w, h.words_of s = ok xs ∧ eval.copies.copy_words xs = ok w ∧
      w.val = xs.val ∧ CountedPushPath (copyBody xs) xs.val.length wordBytes (alloc.vec.Vec.new _) w
  | _ => True

theorem operandRead {h v o nodes} (wf : WfHeap nodes h) (small : CellsSmall h)
    (call : eval.cells.operand_of h v = ok o) : OperandRead h v o := by
  refine ⟨call,?_⟩
  unfold eval.cells.operand_of at call
  obtain ⟨c,idx,call⟩ := (bind_eq_ok ..).mp call
  have pos := QueryCanon.vec_index_eq_ok idx
  have valid := wf.inv.valid _ _ pos
  have size := small _ (List.mem_of_getElem? pos)
  refine ⟨c,pos,?_⟩
  cases c <;> try exact ⟨by cases Result.ok_injective call; simp [OperandRoom],True.intro⟩
  case Num =>
    obtain ⟨r,get,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    have paid := numberRead valid get
    exact ⟨by rintro x eq; cases eq; exact ⟨by simp,paid.2.1,readValid valid get⟩,r,paid⟩
  case Radical id s | Pair id s =>
    obtain ⟨opt,read,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨sc,expect,call⟩ := (bind_eq_ok ..).mp call
    cases opt with
    | none => exact False.elim (fail_not_ok expect)
    | some val =>
      have sameSc : val = sc := Result.ok_injective expect
      subst sc
      obtain ⟨ds,get,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨w,copy,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      obtain ⟨inside,eq⟩ := (range_of_eq_ok_iff h.dims s ds).mp get
      have le : ds.val.length ≤ 2^32 := by rw [eq,spanOf_length inside]; exact size
      have same := spec_at (Lists.copy_dimension_spec ds) copy
      have paid := scalarRead wf small read
      refine ⟨?_,_,ds,w,paid,get,copy,same,copyPath le (by decide) copy⟩
      rintro x eq
      cases eq
      refine ⟨by simpa [same] using le,?_⟩
      obtain ⟨c,index,source⟩ := paid.2.2
      cases Option.some.inj (pos.symm.trans index)
      obtain ⟨_,result,_⟩ := source
      cases Option.some.inj result
      trivial
  case Amount x m =>
    cases m with
    | Ratio =>
      obtain ⟨r,get,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      have paid := numberRead valid get
      exact ⟨by rintro x eq; cases eq; exact ⟨by simp,paid.2.1,readValid valid get⟩,r,paid⟩
    | Dimension s =>
      obtain ⟨r,get,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨ds,read,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨w,copy,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨inside,eq⟩ := (range_of_eq_ok_iff h.dims s ds).mp read
      have le : ds.val.length ≤ 2^32 := by rw [eq,spanOf_length inside]; exact size
      cases Result.ok_injective call
      have paid := numberRead valid get
      have same := spec_at (Lists.copy_dimension_spec ds) copy
      refine ⟨?_,r,ds,w,paid,read,copy,same,copyPath le (by decide) copy⟩
      rintro x eq
      cases eq
      exact ⟨by simpa [same] using le,paid.2.1,readValid valid get⟩
  case Text s =>
    obtain ⟨xs,read,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨w,copy,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨inside,eq⟩ := (range_of_eq_ok_iff h.words s xs).mp read
    have le : xs.val.length ≤ 2^32 := by
      rw [eq,spanOf_length inside]
      exact Nat.le_of_lt (show s.len.val < 2^32 from size)
    cases Result.ok_injective call
    exact ⟨by simp [OperandRoom],xs,w,read,copy,by have eq := spec_at (kd_copy_words_spec xs) copy; exact eq,copyPath le (by decide) copy⟩

abbrev OperandVec := alloc.vec.Vec primitives.Operand
abbrev operandBody (h : eval.heap.Heap) (vs : Slice Usize) (z : RawCursor primitives.Operand) :=
  operands_of_loop.body h vs z.1 z.2

def OperandEdge (h : eval.heap.Heap) (vs : Slice Usize) (z : RawCursor primitives.Operand)
    (r : ControlFlow (RawCursor primitives.Operand) (Option OperandVec)) :=
  z.1.val.length = z.2.val ∧ z.2.val ≤ vs.val.length ∧ GraphRoom z.1.val.length 112 ∧
  if z.2.val < vs.val.length then
    ∃ v o, vs.val[z.2.val]? = some v ∧ OperandRead h v o ∧
      match o with
      | none => r = .done none
      | some x => ∃ w j, z.1.push x = ok w ∧ j.val = z.2.val+1 ∧ r = .cont (w,j)
  else r = .done (some z.1)

def OperandPath (h : eval.heap.Heap) (vs : Slice Usize) (out : Option OperandVec) :=
  History (operandBody h vs) (OperandEdge h vs) (alloc.vec.Vec.new _,0#usize) out ∧
  ∀ v, out = some v → ∀ x ∈ v.val, OperandRoom x

theorem operandPath {h vs out nodes} (wf : WfHeap nodes h) (small : CellsSmall h)
    (le : (vs : Slice Usize).val.length ≤ 2^30) (call : operands_of h vs = ok out) :
    OperandPath h vs out := by
  refine historyOfCall (fun z : RawCursor primitives.Operand =>
    z.1.val.length = z.2.val ∧ z.2.val ≤ vs.val.length ∧ ∀ x ∈ z.1.val, OperandRoom x)
    (fun y => ∀ v, y = some v → ∀ x ∈ v.val, OperandRoom x)
    (work := OperandEdge h vs) call (by simp) ?_
  rintro ⟨a,i⟩ ⟨len,cap,paid⟩ r body
  dsimp only at len cap paid
  have room : GraphRoom a.val.length 112 := graphRoomWide (by unfold VecFits isizeMax; omega) (by decide)
  dsimp only [operandBody,operands_of_loop.body] at body
  dsimp only [OperandEdge]
  split at body
  · have lt : i.val < vs.val.length := by scalar_tac
    rw [ite_eq_left lt]
    obtain ⟨v,idx,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨o,read,body⟩ := (bind_eq_ok ..).mp body
    have work := operandRead wf small read
    cases o with
    | none => exact ⟨⟨len,cap,room,v,none,QueryCanon.slice_index_eq_ok idx,work,
        (Result.ok_injective body).symm⟩,by cases Result.ok_injective body; simp⟩
    | some x =>
      obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have next : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
      refine ⟨⟨len,cap,room,v,_,QueryCanon.slice_index_eq_ok idx,work,w,j,push,next,rfl⟩,?_⟩
      obtain ⟨-,c,-,good,-⟩ := work
      simp only [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
      refine ⟨by omega,by omega,?_⟩
      intro t mem
      rcases List.mem_append.mp mem with old | new
      · exact paid t old
      cases List.mem_singleton.mp new
      exact good x rfl
  · cases Result.ok_injective body
    rw [ite_eq_right (by scalar_tac)]
    exact ⟨⟨len,cap,room,rfl⟩,by rintro v eq; cases eq; exact paid⟩

theorem operandApply {h vs operands op a} (path : OperandPath h vs (some operands))
    (call : primitives.apply op operands.deref = ok a) : ApplyWork op operands.deref a :=
  applyWork (by simpa using path.2 operands rfl) call

def OperandWrite (h : eval.heap.Heap) (x : primitives.Operand) (id : Usize) (hv : eval.heap.Heap) :=
  eval.cells.value_of_operand h x = ok (id,hv) ∧
  match x.sc with
  | .Radical q => ∃ a u, eval.exact.store h q = ok (a,u) ∧
      NumberWrites h (singleParts q a) u ∧ DraftCall u (.Radical a x.dimension.deref) id hv
  | .Pair q => ∃ a u, eval.exact.store_pair h q = ok (a,u) ∧
      NumberWrites h (pairParts q a) u ∧ DraftCall u (.Pair a x.dimension.deref) id hv
  | .Bool b => DraftCall h (.Bool b) id hv
  | .Text t => DraftCall h (.Text t.deref) id hv
  | .Ratio q => ∃ d, eval.heap.number_draft q = ok d ∧ DraftCall h (.Amount d .Ratio) id hv
  | .Num q => ∃ b d, x.dimension.is_empty = ok b ∧ eval.heap.number_draft q = ok d ∧
      if b then DraftCall h (.Num d) id hv
      else DraftCall h (.Amount d (.Dimension x.dimension.deref)) id hv

theorem operandWrite {h x id} {hv : eval.heap.Heap} (inv : Replay.LightInv h) (cap : hv.cells.val.length < Usize.max)
    (room : StoreBytes hv) (call : eval.cells.value_of_operand h x = ok (id,hv)) :
    OperandWrite h x id hv := by
  refine ⟨call,?_⟩
  unfold eval.cells.value_of_operand at call
  obtain ⟨sc,dim⟩ := x
  cases sc with
  | Bool | Text => exact draftCall call room
  | Radical q =>
    obtain ⟨⟨a,u⟩,store,put⟩ := (bind_eq_ok ..).mp call
    have le := (Replay.intern_ok_len put).trans_lt cap
    have light := ((Replay.runs_store (nodes := []) q (fun _ => True) h _ store).2.2 inv le).1
    have ext := (Replay.intern_ok_light light put cap).1
    exact ⟨a,u,store,(singleWrites store inv le (room.prefix ext)).2,draftCall put room⟩
  | Pair q =>
    obtain ⟨⟨a,u⟩,store,put⟩ := (bind_eq_ok ..).mp call
    have le := (Replay.intern_ok_len put).trans_lt cap
    have light := ((Replay.runs_store_pair (nodes := []) q (fun _ => True) h _ store).2.2 inv le).1
    have ext := (Replay.intern_ok_light light put cap).1
    exact ⟨a,u,store,(pairWrites store inv le (room.prefix ext)).2,draftCall put room⟩
  | Ratio =>
    obtain ⟨d,make,put⟩ := (bind_eq_ok ..).mp call
    exact ⟨d,make,draftCall put room⟩
  | Num =>
    obtain ⟨b,empty,call⟩ := (bind_eq_ok ..).mp call
    split at call
    · rename_i yes
      unfold eval.cells.value_num at call
      obtain ⟨d,make,put⟩ := (bind_eq_ok ..).mp call
      exact ⟨b,d,empty,make,by rw [ite_eq_left yes]; exact draftCall put room⟩
    · rename_i no
      obtain ⟨d,make,put⟩ := (bind_eq_ok ..).mp call
      exact ⟨b,d,empty,make,by rw [ite_eq_right no]; exact draftCall put room⟩

def CausePath (h : eval.heap.Heap) (op : ir.syntax.Op) (vs : Slice Usize)
    (cause : primitives.Cause) (req : eval.heap.Requirement) (hv : eval.heap.Heap) :=
  cause_requirement h op vs cause = ok (req,hv) ∧
  match cause with
  | .OutsideDomain | .PrecisionNotEnough => ∃ copy, eval.copies.copy_ids vs = ok copy ∧
      copy.val = vs.val ∧ CountedPushPath (copyBody vs) vs.val.length idBytes (alloc.vec.Vec.new _) copy
  | .StepNotPositive x => ∃ id, OperandWrite h x id hv ∧ req = .StepPositive id
  | _ => hv = h

theorem causeSpace {h op vs cause req hv}
    (call : cause_requirement h op vs cause = ok (req,hv)) : ReqSpace req := by
  rintro t rfl
  cases cause <;> simp [cause_requirement,bind_eq_ok] at call

theorem causePath {h op vs cause req} {hv : eval.heap.Heap}
    (inv : Replay.LightInv h) (cap : hv.cells.val.length < Usize.max)
    (room : StoreBytes hv) (le : (vs : Slice Usize).val.length ≤ 2^30)
    (call : cause_requirement h op vs cause = ok (req,hv)) : CausePath h op vs cause req hv := by
  refine ⟨call,?_⟩
  cases cause with
  | OutsideDomain | PrecisionNotEnough =>
    obtain ⟨v,copy,-⟩ := (bind_eq_ok ..).mp call
    exact ⟨v,copy,by have eq := spec_at (Lists.copy_ids_spec vs) copy; exact eq,copyPath (le.trans (by decide)) (by decide) copy⟩
  | StepNotPositive x =>
    obtain ⟨⟨v,h1⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨v,operandWrite inv cap room put,rfl⟩
  | _ => cases Result.ok_injective call; rfl

def PrimitivePath (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize) (op : ir.syntax.Op)
    (vs : Slice Usize) (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  prim_out ctx h f op vs = ok (some o,hv) ∧ ∃ operands a,
    operands_of h vs = ok (some operands) ∧ OperandPath h vs (some operands) ∧
    applied_to h op vs = ok a ∧ ApplyWork op operands.deref a ∧
    match a with
    | .Undefined => False
    | .Done x => ∃ id, OperandWrite h x id hv ∧ o = .Val id
    | .Fault c => ∃ req h1, CausePath h op vs c req h1 ∧ RaisePath ctx h1 f req o hv

theorem primitivePath {ctx h f op vs o hv nodes}
    (wf : WfHeap nodes h) (small : CellsSmall h) (le : (vs : Slice Usize).val.length ≤ 2^30)
    (post : WfHeap nodes hv) (bytes : HeapBytes hv) (limit : hv.cells.val.length ≤ 2^56)
    (call : prim_out ctx h f op vs = ok (some o,hv)) : PrimitivePath ctx h f op vs o hv := by
  refine ⟨call,?_⟩
  unfold prim_out at call
  obtain ⟨⟨p,h1⟩,apply,call⟩ := (bind_eq_ok ..).mp call
  unfold apply_primitive at apply
  obtain ⟨a,run,apply⟩ := (bind_eq_ok ..).mp apply
  have applied := run
  rw [Lemma.Link.applied_to_eq _ _ _ (Lemma.Link.pair_slots_of_call applied)] at run
  obtain ⟨opt,build,run⟩ := (bind_eq_ok ..).mp run
  cases opt with
  | none =>
    cases Result.ok_injective run
    cases Result.ok_injective apply
    cases Result.ok_injective call
  | some operands =>
    have path := operandPath wf small le build
    refine ⟨operands,a,build,path,applied,operandApply path run,?_⟩
    cases a with
    | Undefined =>
      cases Result.ok_injective apply
      cases Result.ok_injective call
    | Done x =>
      obtain ⟨⟨id,h2⟩,put,apply⟩ := (bind_eq_ok ..).mp apply
      cases Result.ok_injective apply
      cases Result.ok_injective call
      exact ⟨id,operandWrite (Replay.lightInv_of_wf wf) (Replay.wf_room post) (storePrefix (heapExtends_refl _) bytes) put,rfl⟩
    | Fault c =>
      obtain ⟨⟨req,h2⟩,make,apply⟩ := (bind_eq_ok ..).mp apply
      cases Result.ok_injective apply
      simp only [Std.uncurry_apply_pair] at call
      obtain ⟨⟨out,h3⟩,raised,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      have pre := Replay.runs_cause_requirement (nodes := nodes) op vs c (fun _ => True) h _ make
      have after := Replay.runs_raise (nodes := nodes) ctx f req (fun _ => True) h1 _ raised
      have len : h1.cells.val.length ≤ hv.cells.val.length := after.2.1
      have light := (pre.2.2 (Replay.lightInv_of_wf wf) (len.trans_lt (Replay.wf_room post))).1
      have ext := (after.2.2 light (Replay.wf_room post)).2.1
      exact ⟨req,h1,causePath (Replay.lightInv_of_wf wf) (len.trans_lt (Replay.wf_room post)) (storePrefix ext bytes) le make,
        raisePathExt ext post (len.trans limit) light bytes (Replay.wf_room post) (causeSpace make) raised⟩

end Lemma.Machine.GlobalBytes
