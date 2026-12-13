module
public import Proofs.Machine.BytesMemberGather

/-! A projection copies the instance ids of the particular representation
it found. The resulting places fund both scans of need_all, even on a miss. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.table
open Lemma.Link.QueryAStep Lemma.eval.query.table

namespace Lemma.Machine.GlobalBytes

abbrev memberPlaces (ctx : eval.context.Ctx) (h : eval.heap.Heap) (l : Usize)
    (ids : alloc.vec.Vec Usize) :=
  abstract_member_loop1 ctx.program.exprs.nodes ctx.program.exprs.slots ctx.program.definitions
    ctx.program.measures ctx.program.root ctx.annotations ctx.tables ctx.request h l ids freshMore 0#usize

def MemberFrames (ctx : eval.context.Ctx) (h : eval.heap.Heap) (l : Usize)
    (ids : alloc.vec.Vec Usize) (u : eval.heap.Heap) (ps : ReadVec) :=
  History (fun (x,v,i) => abstract_member_loop1.body ctx.program.exprs.nodes ctx.program.exprs.slots
    ctx.program.definitions ctx.program.measures ctx.program.root ctx.annotations ctx.tables
    ctx.request l ids x v i)
    (fun z r => match r with
      | .done y => y = (z.1,z.2.1)
      | .cont y => ∃ j e p, MemberPlaceWrite z.1 j l e p y.1 ∧ z.2.1.push p = ok y.2.1)
    (h,freshMore,0#usize) (u,ps)

theorem memberPlacesLength {ctx h l ids u ps} (call : memberPlaces ctx h l ids = ok (u,ps)) :
    StoreRun h u (MemberFrames ctx h l ids u ps) ∧ ps.val.length ≤ ids.val.length := by
  unfold memberPlaces abstract_member_loop1 at call
  unfold MemberFrames
  refine StoreRun.history (fun z : eval.heap.Heap × ReadVec × Usize => z.1) Prod.fst
    (fun z : eval.heap.Heap × ReadVec × Usize =>
      z.2.1.val.length ≤ z.2.2.val ∧ z.2.2.val ≤ ids.val.length)
    (fun z => z.2.val.length ≤ ids.val.length) call ⟨by simp,by simp⟩ ?_
  rintro ⟨x,v,i⟩ ⟨len,le⟩ r body
  dsimp only [abstract_member_loop1.body] at body
  dsimp only at len le
  split at body
  · obtain ⟨a,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨o,-,body⟩ := (bind_eq_ok ..).mp body
    cases o with
    | none => exact (fail_not_ok body).elim
    | some j =>
      obtain ⟨d,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨m,-,body⟩ := (bind_eq_ok ..).mp body
      cases m with
      | none => exact (fail_not_ok body).elim
      | some entry =>
        obtain ⟨⟨p,h'⟩,make,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨k,inc,body⟩ := (bind_eq_ok ..).mp body
        cases Result.ok_injective body
        refine ⟨(memberStore make).map fun paid => ⟨_,_,p,paid,push⟩,?_⟩
        obtain ⟨z,eq,hk⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
        cases Result.ok_injective (inc.symm.trans eq)
        simp only [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
        constructor <;> scalar_tac
  · cases Result.ok_injective body
    exact ⟨.same rfl,len.trans le⟩

def InstanceCopy (r : Rep) (v : alloc.vec.Vec Usize) : Prop :=
  match r with
  | .Single _ => v = alloc.vec.Vec.new _
  | .Plain _ parts | .Top parts =>
    abstract_member_loop0 parts (alloc.vec.Vec.new _) 0#usize = ok v ∧
      v.val = parts.insts.items.val

theorem instanceCount {nodes heap r a v} (h : RepRep nodes heap r a)
    (copy : InstanceCopy r v) : v.val.length ≤ heap.cells.val.length := by
  have bound {p q} (parts : PartsRep nodes heap p q) :
      p.insts.items.val.length ≤ heap.cells.val.length := by
    obtain ⟨is,ids,vals⟩ := parts.2.1
    exact (idSet_vals_le ids (vs := q.insts.map Lemma.Ir.Value.inst)
      (List.forall₂_map_right_iff.mpr vals)).1
  cases r <;> cases a <;> simp only [RepRep,InstanceCopy] at h copy
  all_goals first | (subst v; exact Nat.zero_le _) |
    (rw [copy.2]; first | exact bound h | exact bound h.2)

def MemberStorage (nodes : List ir.program.Node) (base : eval.heap.Heap)
    (ctx : eval.context.Ctx) (h : eval.heap.Heap) (rr : ReadReps)
    (p : eval.outcome.Place) (e l : Usize) (a : core.result.Result AResult eval.outcome.Place)
    (u : eval.heap.Heap) (more : ReadVec) : Prop :=
  (rr.rep {p with expr := e} = ok none ∧ a = .Err {p with expr := e} ∧ u = h ∧ more = freshMore) ∨
    ∃ r ids ps b, rr.rep {p with expr := e} = ok (some r) ∧ RepSets Retained r ∧
      InstanceCopy r ids ∧ GraphRoom ids.val.length idBytes ∧
      memberPlaces ctx h l ids = ok (u,ps) ∧ MemberFrames ctx h l ids u ps ∧ GraphRoom ps.val.length placeBytes ∧
      need_all rr ps.deref freshMore = ok (b,more) ∧ NeedAllStorage rr ps b more ∧
      match b with
      | .Err q => a = .Err q
      | .Ok _ => ∃ g y, Gathered.new = ok g ∧ MadeGathered g ∧
          abstract_member_loop2 rr p.frame e ps g 0#usize = ok y ∧
          (∃ i, MemberVisits rr p.frame e ps y i ∧ GatherPoint y ∧
            (∃ z, RepRep nodes base y.rep z) ∧ y.reads.val.length ≤ 2^56) ∧
          a = .Ok ⟨y.rep,y.reads⟩

theorem memberResult {nodes base ctx h rr p e l a u more}
    (stored : MemberStorage nodes base ctx h rr p e l (.Ok a) u more) :
    (∃ z, RepRep nodes base a.rep z) ∧ a.reads.val.length ≤ 2^56 := by
  rcases stored with ⟨-,eq,-⟩ | ⟨r,ids,ps,b,-,-,-,-,-,-,-,-,-,post⟩
  · cases eq
  cases b with
  | Err q => cases post
  | Ok x =>
    obtain ⟨g,y,-,-,-,⟨i,-,-,rep,len⟩,eq⟩ := post
    cases eq
    exact ⟨rep,len⟩

theorem memberStorage (word : Usize.max = 2^64-1) {ctx : eval.context.Ctx}
    {h rr p e l ds ty a u more nodes base places R}
    (wf : WfHeap nodes base) (cells : base.cells.val.length ≤ 2^55)
    (link : ReadRepsRep nodes base rr places R)
    (stored : GivenStorage rr)
    (slot : ctx.program.exprs.nodes.val[p.expr.val]? = some (.Project e l ds ty))
    (call : abstract_member ctx h rr p freshMore = ok (a,u,more))
    (start : WfHeap ctx.program.exprs.nodes.val h) (bytes : HeapBytes u) :
    MemberStorage nodes base ctx h rr p e l a u more := by
  unfold abstract_member at call
  rw [s1_node_index ctx p _ slot,bind_ok] at call
  obtain ⟨opt,get,call⟩ := (bind_eq_ok ..).mp call
  cases opt with
  | none =>
    cases Result.ok_injective call
    exact .inl ⟨get,rfl,rfl,rfl⟩
  | some r =>
    have mem := givenMember get
    obtain ⟨π,-,rep⟩ := QuerySearch.forall₂_mem_left link.2 mem
    have nested := stored.nested r mem
    right
    cases r
    case' Plain => simp only [member_loop5_eq,member_loop6_eq,member_loop7_eq] at call
    case' Single => simp only [member_loop3_eq,member_loop4_eq] at call
    case' Top parts | Plain _ parts =>
      obtain ⟨v,copy,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨z,eq,contents⟩ := spec_imp_exists (member_insts_spec parts)
      cases Result.ok_injective (copy.symm.trans eq)
      have ids := (instanceCount (v := v) rep ⟨copy,contents⟩).trans cells
      obtain ⟨⟨hh,ps⟩,places,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨b,vv⟩,scan,call⟩ := (bind_eq_ok ..).mp call
      refine ⟨_,v,ps,b,get,nested,⟨copy,contents⟩,wideRoomOf ids (by decide),?_⟩
    case' Single =>
      have ids : (alloc.vec.Vec.new Usize).val.length ≤ 2^55 := by decide
      obtain ⟨⟨hh,ps⟩,places,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨b,vv⟩,scan,call⟩ := (bind_eq_ok ..).mp call
      refine ⟨_,alloc.vec.Vec.new _,ps,b,get,nested,rfl,wideRoomOf ids (by decide),?_⟩
    all_goals
      obtain ⟨writes,len⟩ := memberPlacesLength (ctx := ctx) places
      have room : GraphRoom ps.val.length placeBytes := wideRoomOf (len.trans ids) (by decide)
      have need := needAllStorage (ps := ps) room scan
      cases b with
      | Err q =>
        simp only [Std.uncurry_apply_pair,branch_err',from_residual_err',bind_ok] at call
        cases Result.ok_injective call
        exact ⟨places,writes.paid start word bytes,room,scan,need,rfl⟩
      | Ok x =>
        simp only [Std.uncurry_apply_pair,branch_ok',bind_ok,Gathered.into_result] at call
        obtain ⟨g,new,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨y,loopCall,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        exact ⟨places,writes.paid start word bytes,room,scan,need,g,y,new,madeNew new,loopCall,
          memberVisits word wf cells link (len.trans ids) new loopCall,rfl⟩

end Lemma.Machine.GlobalBytes
