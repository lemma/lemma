module
public import Proofs.Machine.BytesRaise

/-! Raise the actual keyed requirements in order. The source vector includes
every occurrence. Only the subsequent fresh table filters repeated ids. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.outcomes Lemma.eval.table Lemma.eval.heap

namespace Lemma.Machine.GlobalBytes

abbrev dedupBody (ss : Slice Usize) (z : SourceCursor) :=
  dedup_loop.body ss z.1 z.2.1 z.2.2

def DedupVisit (ss : Slice Usize) (first : KeyTable) (z : SourceCursor)
    (r : ControlFlow SourceCursor (alloc.vec.Vec Usize)) :=
  match r with
  | .done v => SourceRoom first z ∧ ss.val.length ≤ z.2.2.val ∧ v = z.1
  | .cont u => SourceVisit ss first z (.cont u)

def DedupPath (ss : Slice Usize) (v : alloc.vec.Vec Usize) :=
  v.val = ss.val.foldl S1Keep [] ∧ ∃ first, KeyTable.new = ok first ∧
    History (dedupBody ss) (DedupVisit ss first) (alloc.vec.Vec.new _,first,0#usize) v ∧
    v.val.Nodup ∧ GraphRoom v.val.length idBytes

theorem dedupPath {ss v} (word : Usize.max = 2^64-1)
    (ids : ∀ x ∈ (ss : Slice Usize).val, x.val < 2^56)
    (call : dedup ss = ok v) : DedupPath ss v := by
  have order := spec_at (s1_dedup_spec ss (2^56) (by omega) ids) call
  unfold dedup at call
  obtain ⟨first,new,run⟩ := (bind_eq_ok ..).mp call
  have empty := spec_at s1_seen_new new
  refine ⟨order,first,new,historyOfCall (fun z : SourceCursor => SourceSet first z.1 z.2.1)
    (fun y => y.val.Nodup ∧ GraphRoom y.val.length idBytes) run ⟨empty,.refl,by simp,by simp⟩ ?_⟩
  rintro ⟨a,t,j⟩ prev r body
  change SourceSet first a t at prev
  dsimp only [dedupBody,dedup_loop.body] at body
  split at body
  · rename_i lt
    obtain ⟨x,idx,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨b,t'⟩,ins,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨k,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    refine sourceTransition (j := j) (next := (w,t',k)) new prev
      (fun z hz => by unfold sourceBound; have := ids z hz; omega) ?_
    simp only [collectBody,all_sources_loop0_loop0.body,lt,↓reduceIte,idx,bind_ok,
      ins,Std.uncurry_apply_pair,push,inc]
  · cases Result.ok_injective body
    have room := sourceRoom (i := j) new prev
    exact ⟨⟨room,by dsimp only; scalar_tac,rfl⟩,prev.2.2.1,room.2.1⟩

def KeyRequirement : Requirement → Prop
  | .KeyContainsValue _ => True
  | .KeysDistinct v => v.val.length ≤ 2^51
  | _ => False

def CopiedKey (r : Requirement) :=
  eval.copies.copy_req r = ok r ∧ KeyRequirement r ∧ ∀ v, r = .KeysDistinct v →
    eval.copies.copy_ids v.deref = ok v ∧ FreshCopy v idBytes

theorem copiedKey {r} (key : KeyRequirement r) : CopiedKey r ∧ ReqSpace r := by
  have copy := kr_copy_req r
  refine ⟨⟨copy,key,?_⟩,?_⟩
  · rintro v rfl
    change v.val.length ≤ 2^51 at key
    unfold eval.copies.copy_req at copy
    obtain ⟨w,build,copy⟩ := (bind_eq_ok ..).mp copy
    cases Result.ok_injective copy
    refine ⟨build,?_⟩
    simpa [FreshCopy] using copyPathBound (width := idBytes) (xs := v.deref) (by simp; exact keyed_vec_fits (by omega) (by decide))
      (by decide) build
  · rintro t rfl
    exact False.elim key

abbrev RaiseCursor := Heap × alloc.vec.Vec Usize × Usize
abbrev raiseBody (ctx : eval.context.Ctx) (f : Usize) (rs : Slice Requirement) (z : RaiseCursor) :=
  raise_all_loop.body ctx.program ctx.annotations ctx.tables ctx.request f rs z.1 z.2.1 z.2.2

def RaiseVisit (ctx : eval.context.Ctx) (f : Usize) (rs : Slice Requirement) (z : RaiseCursor)
    (r : ControlFlow RaiseCursor (Heap × alloc.vec.Vec Usize)) :=
  z.2.1.val.length = z.2.2.val ∧ GraphRoom z.2.1.val.length idBytes ∧
  match r with
  | .done y => z.2.2.val = rs.val.length ∧ y = (z.1,z.2.1)
  | .cont (h,v,i) => ∃ req id, rs.val[z.2.2.val]? = some req ∧ CopiedKey req ∧
      SourceCall ctx z.1 f req id h ∧ z.2.1.push id = ok v ∧ i.val = z.2.2.val+1

abbrev raiseStart (h : Heap) : RaiseCursor := (h,alloc.vec.Vec.new _,0#usize)

/-- Accumulate a proof for any continuation whose heap extends this cursor.
This lets the actual last heap fund both intern calls of every earlier iteration. -/
theorem raiseHistory {ctx h f rs hs ss hv nodes} (word : Usize.max = 2^64-1)
    (initial : WfHeap nodes h) (cap : h.cells.val.length ≤ 2^55)
    (wf : WfHeap nodes hv) (bytes : HeapBytes hv)
    (len : rs.val.length ≤ 2^52) (keys : ∀ r ∈ rs.val, KeyRequirement r)
    (run : loop (raiseBody ctx f rs) (raiseStart h) = ok (hs,ss))
    (endHeap : Replay.LightInv hs → HeapExtends hs hv) :
    History (raiseBody ctx f rs) (RaiseVisit ctx f rs) (raiseStart h) (hs,ss) ∧
      ss.val.length = rs.val.length ∧ ∀ x ∈ ss.val, x.val < 2^56 := by
  let path := fun z => History (raiseBody ctx f rs) (RaiseVisit ctx f rs) z (hs,ss)
  let inv := fun z : RaiseCursor => Replay.LightInv z.1 ∧ z.2.2.val ≤ rs.val.length ∧
    z.2.1.val.length = z.2.2.val ∧ z.1.cells.val.length ≤ h.cells.val.length + 2*z.2.2.val ∧
    (∀ x ∈ z.2.1.val, x.val < 2^56) ∧ (HeapExtends z.1 hv → path z → path (raiseStart h))
  refine QueryCanon.loop_ok_inv inv (fun y => y = (hs,ss) → path (raiseStart h) ∧
    ss.val.length = rs.val.length ∧ ∀ x ∈ ss.val, x.val < 2^56) ?_
    ⟨Replay.lightInv_of_wf initial,by simp,rfl,by simp,by simp,fun _ p => p⟩ run rfl
  rintro ⟨a,v,i⟩ ⟨light,le,sz,limit,ids,pre⟩ r body
  dsimp only at light le sz limit ids pre
  have room := graphRoomOf (show v.val.length ≤ graphLimit by unfold graphLimit; omega)
    (show idBytes ≤ 40 by decide)
  have eq := body
  dsimp only [raiseBody,raise_all_loop.body] at eq
  split at eq
  · obtain ⟨req,idx,eq⟩ := (bind_eq_ok ..).mp eq
    have pos := QueryCanon.slice_index_eq_ok idx
    have lt := (List.getElem?_eq_some_iff.mp pos).1
    obtain ⟨copy,space⟩ := copiedKey (keys req (List.mem_of_getElem? pos))
    rw [copy.1,bind_ok] at eq
    obtain ⟨⟨id,b⟩,make,eq⟩ := (bind_eq_ok ..).mp eq
    simp only [Std.uncurry_apply_pair] at eq
    obtain ⟨w,push,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j,inc,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    have step : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    obtain ⟨bound,ext,now,valid,paid⟩ := sourceCall light (.inr (by omega)) space make
    change inv (b,w,j)
    refine ⟨now,by dsimp only; omega,?_,by dsimp only; omega,?_,?_⟩
    · simp [Replay.vec_push_ok_val push,sz,step]
    · simp only [Replay.vec_push_ok_val push,List.mem_append,List.mem_singleton]
      rintro x (mem | rfl)
      · exact ids _ mem
      omega
    intro tail rest
    have extHV := heapExtends_trans ext tail
    exact pre extHV (.more body ⟨sz,room,req,id,pos,copy,paid extHV wf (by omega) tail bytes,
      push,step⟩ rest)
  · cases Result.ok_injective eq
    have stop : i.val = rs.val.length := by scalar_tac
    rintro same
    cases same
    exact ⟨pre (endHeap light) (.stop body ⟨sz,room,stop,rfl⟩),sz.trans stop,ids⟩

def RaiseAllPath (ctx : eval.context.Ctx) (h : Heap) (f : Usize) (rs : Slice Requirement)
    (o : eval.outcome.Outcome) (hv : Heap) :=
  raise_all ctx h f rs = ok (some o,hv) ∧ ∃ hs ss kept id,
    History (raiseBody ctx f rs) (RaiseVisit ctx f rs) (raiseStart h) (hs,ss) ∧
    ss.val.length = rs.val.length ∧ dedup ss.deref = ok kept ∧ DedupPath ss.deref kept ∧
    violation_of hs kept.deref = ok (some o,hv) ∧ o = .Violation id ∧
    DraftCall hs (.Violation kept.deref) id hv

theorem raiseAllPath {ctx h f rs o hv nodes} (word : Usize.max = 2^64-1)
    (initial : WfHeap nodes h) (cap : h.cells.val.length ≤ 2^55)
    (wf : WfHeap nodes hv) (bytes : HeapBytes hv)
    (len : rs.val.length ≤ 2^52) (keys : ∀ r ∈ rs.val, KeyRequirement r)
    (call : raise_all ctx h f rs = ok (some o,hv)) : RaiseAllPath ctx h f rs o hv := by
  refine ⟨call,?_⟩
  unfold raise_all at call
  obtain ⟨⟨hs,ss⟩,run,call⟩ := (bind_eq_ok ..).mp call
  simp only [Std.uncurry_apply_pair] at call
  obtain ⟨kept,filter,finish⟩ := (bind_eq_ok ..).mp call
  have put := finish
  unfold violation_of at put
  obtain ⟨b,-,put⟩ := (bind_eq_ok ..).mp put
  split at put
  · cases Result.ok_injective put
  obtain ⟨⟨id,last⟩,intern,put⟩ := (bind_eq_ok ..).mp put
  cases Result.ok_injective put
  obtain ⟨trace,count,ids⟩ := raiseHistory (ctx := ctx) (f := f) word initial cap wf bytes len keys run
    (fun light => (Replay.intern_ok_light light intern (Replay.wf_room wf)).1)
  exact ⟨hs,ss,kept,id,trace,count,filter,dedupPath word (by simpa using ids) filter,
    finish,rfl,draftCall intern (storePrefix (heapExtends_refl _) bytes)⟩

end Lemma.Machine.GlobalBytes
