module
public import Proofs.Machine.BytesSuffix
public import Proofs.Machine.BytesJunctionJoin

/-! The reachable prefix of copied reps survives in this history when the
next operand is missing. Both forms of junction share the same leading read. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists

namespace Lemma.Machine.GlobalBytes

abbrev JunctionResult := core.result.Result Unit eval.outcome.Place × eval.heap.Heap × Gathered

def junctionBody (h : eval.heap.Heap) (look : Look) (list : Option eval.outcome.Place)
    (ps : PlaceSlice) (b : Bool) (g : Gathered) (reps : RepVec) (go : Bool) :=
  junction_loop0.body h look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
    look.reps look.limit list ps b g (Slice.len ps) reps go

def JunctionEnd (h : eval.heap.Heap) (g : Gathered) (b every vals : Bool)
    (v : Option Rep) (out : JunctionResult) : Prop :=
  if every then ∃ h1 x,
    (if vals then BoolJoin h (!b) g h1 x else (h1,x) = (h,g)) ∧ GatherPoint x ∧
    ∃ y, (match v with | none => ok x | some r => x.join_rep r) = ok y ∧
      (∀ r, v = some r → JoinWork x.rep r) ∧ GatherPoint y ∧ out = (.Ok (),h1,y)
  else out = (.Ok (),h,g)

def JunctionTail (nodes : List ir.program.Node) (h : eval.heap.Heap) (list : Option eval.outcome.Place)
    (ps : PlaceSlice) (b : Bool) (g : Gathered) (reps : RepVec) (out : JunctionResult) : Prop :=
  ∃ m, eval.query.decide.junction_reads h b reps.deref = ok m ∧ JunctionFlags h b reps.deref m ∧
    if Slice.len ps > 0#usize ∧ m = 0#usize then out = (.Ok (),h,g)
    else ∃ x hv y every vals v,
      (match list with | none => ok g | some p => g.read p) = ok x ∧ GatherPoint x ∧
      junction_loop0_loop0 h ps b x reps m 0#usize = ok (hv,y) ∧
      (∃ i, JunctionReads ps b reps m h x hv y i) ∧ GatherPoint y ∧
      junction_loop0_loop1 hv b (Slice.len ps) reps (decide (m = Slice.len ps)) true none 0#usize =
        ok (every,vals,v) ∧
      (∃ k, Violations nodes hv b (Slice.len ps) reps (decide (m = Slice.len ps)) every vals v k) ∧
      PaidOption nodes hv v ∧ JunctionEnd hv y b every vals v out

theorem junctionTail (word : Usize.max = 2^64-1) {nodes h look list b g n out} {reps : RepVec} {ps : PlaceSlice}
    (wf : WfHeap nodes h) (cells : h.cells.val.length + ps.val.length + 1 ≤ 2^55)
    (initial : GatherBound nodes h g n) (size : n + 1 + ps.val.length ≤ graphLimit)
    (cap : reps.val.length ≤ 2^30) (body : junctionBody h look list ps b g reps false = ok out) :
    ∃ r, out = .done r ∧ JunctionTail nodes h list ps b g reps r := by
  simp only [junctionBody,junction_loop0.body,Bool.false_eq_true,↓reduceIte,
    QueryLists.jloop6_eq,QueryLists.jloop7_eq,QueryLists.jloop4_eq,QueryLists.jloop5_eq] at body
  obtain ⟨m,readCount,body⟩ := (bind_eq_ok ..).mp body
  rw [← ite_and] at body
  split at body
  · rename_i stop
    cases Result.ok_injective body
    exact ⟨_,rfl,m,readCount,junctionSuffix (by simpa using cap) readCount,by rw [ite_eq_left stop]⟩
  · rename_i run
    obtain ⟨x,lead,body⟩ := (bind_eq_ok ..).mp body
    have first : GatherBound nodes h x (n+1) := by
      cases list with
      | none =>
        cases Result.ok_injective lead
        exact ⟨initial.rep,initial.made,initial.reads.trans (Nat.le_succ _),
          initial.table.trans (Nat.le_succ _)⟩
      | some p => exact initial.read lead
    obtain ⟨⟨hv,y⟩,reads,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨path,valid,small,bound⟩ := junctionReads word wf cells first size reads
    obtain ⟨⟨every,vals,v⟩,scan,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨flags,paid⟩ := violations word valid (by omega) scan
    have last : ∃ r, out = .done r ∧ JunctionEnd hv y b every vals v r := by
      cases every with
      | false => cases Result.ok_injective body; exact ⟨_,rfl,rfl⟩
      | true =>
        obtain ⟨⟨h1,z⟩,act,body⟩ := (bind_eq_ok ..).mp body
        have result : (if vals then BoolJoin hv (!b) y h1 z else (h1,z) = (hv,y)) ∧
            Lists.Grew nodes hv h1 1 ∧ GatherBound nodes h1 z (n+1+ps.val.length) := by
          cases vals with
          | false =>
            cases Result.ok_injective act
            exact ⟨rfl,(Lists.Grew.refl valid).mono (by decide),bound⟩
          | true =>
            obtain ⟨⟨id,h2⟩,make,act⟩ := (bind_eq_ok ..).mp act
            obtain ⟨u,join,act⟩ := (bind_eq_ok ..).mp act
            cases Result.ok_injective act
            exact boolJoin word valid small bound size make join
        obtain ⟨choice,grew,next⟩ := result
        have room := grew.2.2.1.trans small
        have point := next.point word room size
        cases v with
        | none =>
          cases Result.ok_injective body
          exact ⟨_,rfl,h1,z,choice,point,z,rfl,(fun _ eq => nomatch eq),point,rfl⟩
        | some r =>
          obtain ⟨u,join,body⟩ := (bind_eq_ok ..).mp body
          cases Result.ok_injective body
          have rep := repRep_mono grew.1 (paid r rfl).1.choose_spec
          have final := next.joinRep word grew.2.1 room rep join
          exact ⟨_,rfl,h1,z,choice,point,u,join,by
            intro other eq
            cases eq
            exact joinWork word room next.rep.choose_spec rep,final.point word room size,rfl⟩
    obtain ⟨r,eq,last⟩ := last
    refine ⟨r,eq,m,readCount,junctionSuffix (by simpa using cap) readCount,?_⟩
    rw [ite_eq_right run]
    exact ⟨x,hv,y,every,vals,v,by cases list <;> exact lead,
      first.point word (by omega) (by omega),reads,path,bound.point word (by omega) size,
      scan,flags,paid,last⟩

inductive RepPrefix (h : eval.heap.Heap) (look : Look) (ps : PlaceSlice) (b : Bool) :
    RepVec → Bool → Prop where
  | start : RepPrefix h look ps b (alloc.vec.Vec.new _) true
  | copy {v p r y z go} : RepPrefix h look ps b v true →
      v.val.length < ps.val.length → ps.val[v.val.length]? = some p →
      look.reps.rep p = ok (some r) → RepSets Retained r → eval.query.decide.may_not h b r = ok go →
      r.copy = ok y → CopiesOfRep y → RepSets Retained y → alloc.vec.Vec.push v y = ok z →
      z.val = v.val ++ [y] → GraphRoom z.val.length 224 → RepPrefix h look ps b z go

def JunctionRun (h : eval.heap.Heap) (look : Look) (list : Option eval.outcome.Place)
    (ps : PlaceSlice) (b : Bool) (g : Gathered) (r : JunctionResult) : Prop :=
  GatherPoint g ∧ ∃ v go, RepPrefix h look ps b v go ∧ GraphRoom v.val.length 224 ∧
    junctionBody h look list ps b g v go = ok (.done r) ∧
    ((∃ p, go = true ∧ ps.val[v.val.length]? = some p ∧ look.reps.rep p = ok none ∧
      r = (.Err p,h,g)) ∨ ((go = false ∨ v.val.length = ps.val.length) ∧
        ∃ nodes, JunctionTail nodes h list ps b g v r))

theorem repVectorRoom {n : Nat} (cap : n ≤ 2^30) : GraphRoom n 224 :=
  graphRoomWide (by unfold VecFits isizeMax; omega) (by decide)

/-- With a leading place, the list read precedes the condition reads. The
initial gathered state may already hold results from earlier lists. -/
theorem junctionRun (word : Usize.max = 2^64-1) {nodes h list b g n r gs R}
    {look : Look} {ps : PlaceSlice} (wf : WfHeap nodes h)
    (cells : h.cells.val.length + ps.val.length + 1 ≤ 2^55)
    (initial : GatherBound nodes h g n) (size : n + 1 + ps.val.length ≤ graphLimit)
    (length : ps.val.length ≤ 2^30)
    (given : ReadRepsRep nodes h look.reps gs R) (storage : GivenStorage look.reps)
    (call : lists.junction h look list ps b g = ok r) : JunctionRun h look list ps b g r := by
  have point := initial.point word (by omega) (by omega)
  unfold lists.junction junction_loop0 at call
  refine QueryCanon.loop_ok_inv
    (fun z : RepVec × Bool => RepPrefix h look ps b z.1 z.2 ∧ z.1.val.length ≤ ps.val.length)
    (JunctionRun h look list ps b g) ?_ ⟨.start,by simp⟩ call
  rintro ⟨v,go⟩ ⟨prior,le⟩ out body
  change junctionBody h look list ps b g v go = ok out at body
  dsimp only at prior le
  have room := repVectorRoom (le.trans length)
  by_cases step : go = true ∧ alloc.vec.Vec.len v < Slice.len ps
  · obtain ⟨rfl,lt⟩ := step
    have edge := body
    simp only [junctionBody,junction_loop0.body,lt,↓reduceIte] at body
    obtain ⟨p,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨answer,query,body⟩ := (bind_eq_ok ..).mp body
    have slot := QueryCanon.slice_index_eq_ok get
    rw [alloc.vec.Vec.len_val] at slot
    have here : v.val.length < ps.val.length := (List.getElem?_eq_some_iff.mp slot).choose
    unfold rep_of at query
    obtain ⟨opt,find,query⟩ := (bind_eq_ok ..).mp query
    cases opt with
    | none =>
      cases Result.ok_injective query
      simp only [branch_err',from_residual_err',bind_ok] at body
      cases Result.ok_injective body
      exact ⟨point,v,true,prior,room,edge,.inl ⟨p,rfl,slot,find,rfl⟩⟩
    | some src =>
      cases Result.ok_injective query
      simp only [branch_ok',bind_ok] at body
      obtain ⟨next,test,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨y,copy,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨z,push,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have mem := givenMember find
      obtain ⟨π,-,rep⟩ := QuerySearch.forall₂_mem_left given.2 mem
      obtain ⟨u,eq,made⟩ := spec_imp_exists (QueryTable.rep_copy_spec rep
        (by have := repRep_size_le_cells rep; omega))
      cases Result.ok_injective (eq.symm.trans copy)
      have nested := repRoom_of_rep made (by omega)
      have contents := Replay.vec_push_ok_val push
      have count : z.val.length ≤ ps.val.length := by
        rw [contents,List.length_append,List.length_singleton]
        omega
      exact ⟨.copy prior here slot find (storage.nested _ mem) test copy (repCopies word copy nested)
        (retainRep word nested (repStart copy)) push contents (repVectorRoom (count.trans length)),count⟩
  · have stop : (go = false ∨ v.val.length = ps.val.length) ∧
        junctionBody h look list ps b g v false = ok out := by
      cases go with
      | false => exact ⟨.inl rfl,body⟩
      | true =>
        have ge := fun lt => step ⟨rfl,lt⟩
        unfold junctionBody at body ⊢
        rw [QueryLists.body_true_eq _ _ _ _ _ _ _ _ _ _ _ _ _ ge] at body
        exact ⟨.inr (by scalar_tac),body⟩
    obtain ⟨result,rfl,tail⟩ := junctionTail word wf cells initial size (le.trans length) stop.2
    exact ⟨point,v,go,prior,room,body,.inr ⟨stop.1,nodes,tail⟩⟩

end Lemma.Machine.GlobalBytes
