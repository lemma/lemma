module
public import Proofs.Machine.BytesFiltered
public import Proofs.Machine.BytesEnd
public import Proofs.Machine.BytesDepth

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

def AddedRep (h : eval.heap.Heap) (x : Rep) (o : eval.outcome.Outcome) (y : Rep) :=
  ∃ one, Rep.of_outcome h o = ok one ∧ RepSets Retained one ∧
    x.join one = ok y ∧ JoinWork x one ∧ RepSets Retained y

theorem addedRep (word : Usize.max = 2^64-1) {nodes h x o y a v} (wf : WfHeap nodes h)
    (cells : h.cells.val.length ≤ 2^55) (rep : RepRep nodes h x a)
    (out : OutcomeRep nodes h o v) (call : Rep.add h x o = ok y) : AddedRep h x o y := by
  unfold Rep.add at call
  obtain ⟨one,make,join⟩ := (bind_eq_ok ..).mp call
  obtain ⟨z,eq,valid⟩ := spec_imp_exists (QueryTable.rep_of_outcome_spec wf out)
  cases Result.ok_injective (eq.symm.trans make)
  obtain ⟨c,last⟩ := joinedRep word wf cells rep valid join
  exact ⟨one,make,retainRep word (repRoom_of_rep valid (by omega)) (outcomeBuilt make),
    join,joinWork word cells rep valid,
    retainRep word (repRoom_of_rep last (by omega)) (Creator.joinRep _ join)⟩

def RowStorageAt (limit : Usize) (keys : IdVec) (reps : RepVec)
    (rows values : eval.heap.Span) (z : RowState) (out : ControlFlow RowState RowResult) : Prop :=
  match out with
  | .done y => y.1 = z.1
  | .cont (h,d,y,_) =>
    h = z.1 ∧ ∃ (row : eval.heap.Row) (s : Slice Usize) (parts : IdVec) (hit : Bool),
      (spanOf h.rows.val rows)[z.2.2.2.val]? = some row ∧
      s.val = ((spanOf h.ids.val values).drop row.key_start.val).take row.key_len.val ∧
      alloc.slice.Slice.to_vec core.clone.CloneUsize s = ok parts ∧
      GraphRoom parts.val.length idBytes ∧
      eval.query.decide.lookup_row h reps.deref keys.deref parts.deref = ok hit ∧
      FilteredKeys h reps.deref keys.deref parts.deref hit ∧
      if hit then ∃ id keep, eval.cells.value_inst h row.instance = ok (id,h) ∧
        z.2.1.within h (.Val id) limit = ok (keep,d) ∧ DepthWork h z.2.1 id d ∧
        if keep then Rep.add h z.2.2.1 (.Val id) = ok y ∧ AddedRep h z.2.2.1 (.Val id) y
        else y = z.2.2.1
      else d = z.2.1 ∧ y = z.2.2.1

def RowStoragePath (limit : Usize) (keys : IdVec) (reps : RepVec) (rows values : eval.heap.Span) :=
  History (fun z : RowState => lookup_loop3_loop0.body limit keys reps rows values
    z.1 z.2.1 z.2.2.1 z.2.2.2) (RowStorageAt limit keys reps rows values)

theorem lookupRowStorage (word : Usize.max = 2^64-1) {nodes i ks rs rows values s r}
    (path : RowTrace nodes i ks rs rows values s r) (wf : WfHeap nodes s.1) (small : CellsSmall s.1)
    (cells : s.1.cells.val.length ≤ 2^55) (len : values.len.val ≤ 2^51)
    (built : RepSets Built s.2.2.1) :
    r.1 = s.1 ∧ RepSets Built r.2.2 ∧ RowStoragePath i ks rs rows values s r := by
  induction path with
  | stop eq done =>
    cases done
    exact ⟨rfl,built,.stop eq rfl⟩
  | @more z u t eq work tail ih =>
    obtain ⟨h,d,y,j⟩ := u
    obtain ⟨same,row,s,parts,b,slot,slice,copy,-,size,test,next⟩ := work
    subst h
    have made : RepSets Built y := by
      cases b with
      | false => rw [next.2]; exact built
      | true =>
        obtain ⟨id,keep,-,-,-,-,add⟩ := next
        cases keep with
        | false => rw [add]; exact built
        | true => exact Creator.addRep _ add.2
    obtain ⟨last,final,rest⟩ := ih wf small cells made
    refine ⟨last,final,.more eq ⟨rfl,row,s,parts,b,slot,slice,copy,
      wideRoomOf (by omega) (by decide),test,filteredKeys wf small (by simpa using size.trans len) test,?_⟩ rest⟩
    cases b with
    | false => exact next
    | true =>
      obtain ⟨id,keep,make,⟨o,out⟩,depth,within,add⟩ := next
      refine ⟨id,keep,make,within,depthWork wf cells depth out within,?_⟩
      cases keep with
      | false => exact add
      | true =>
        obtain ⟨⟨a,rep⟩,call⟩ := add
        exact ⟨call,addedRep word wf cells rep out call⟩

def TableStoragePath (limit : Usize) (keys : IdVec) (reps : RepVec) (tables : IdVec) :=
  History (fun z : RowState => lookup_loop3.body limit keys reps tables
    z.1 z.2.1 z.2.2.1 z.2.2.2) (fun z out => match out with
    | .done y => y.1 = z.1
    | .cont (h,d,y,_) => ∃ (t : Usize) (rows values : eval.heap.Span),
      tables.val[z.2.2.2.val]? = some t ∧ z.1.cells.val[t.val]? = some (.Keyed rows values) ∧
      lookup_loop3_loop0 z.1 z.2.1 limit keys reps z.2.2.1 rows values 0#usize = ok (h,d,y) ∧
      RowStoragePath limit keys reps rows values (z.1,z.2.1,z.2.2.1,0#usize) (h,d,y))

theorem tableStorage (word : Usize.max = 2^64-1) {nodes i ks rs tables s r}
    (path : TableTrace nodes i ks rs tables s r) (wf : WfHeap nodes s.1)
    (small : CellsSmall s.1) (cells : s.1.cells.val.length ≤ 2^55)
    (built : RepSets Built s.2.2.1) :
    r.1 = s.1 ∧ RepSets Built r.2.2 ∧ TableStoragePath i ks rs tables s r := by
  induction path with
  | stop eq done =>
    cases done
    exact ⟨rfl,built,.stop eq rfl⟩
  | @more z u t eq work tail ih =>
    obtain ⟨h,d,y,j⟩ := u
    obtain ⟨id,rows,values,slot,cell,run,trace⟩ := work
    have len : values.len.val ≤ 2^51 := (small _ (List.mem_of_getElem? cell)).2
    obtain ⟨same,made,paid⟩ := lookupRowStorage word trace wf small cells len built
    change h = z.1 at same
    subst h
    obtain ⟨last,final,rest⟩ := ih wf small cells made
    exact ⟨last,final,.more eq ⟨id,rows,values,slot,cell,run,paid⟩ rest⟩

end Lemma.Machine.GlobalBytes
