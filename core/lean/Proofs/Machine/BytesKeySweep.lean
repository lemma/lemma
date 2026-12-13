module
public import Proofs.Machine.BytesKeyMarks

/-! The second conflict scan rebuilds range places for each group. Each
of the four range kinds has a fresh filter and its own start and order
vectors, including for an empty filter. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.keyed Lemma.eval.heap Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

abbrev ofKindBody (h : Heap) (rows : Slice Row) (vs members : Slice Usize) (p kind : Usize)
    (z : RawCursor Usize) := group_marks_loop1_loop0.body h rows vs members p kind z.1 z.2

theorem ofKindPath {h rows vs members p kind v} (limit : members.val.length ≤ 2^30)
    (run : group_marks_loop1_loop0 h rows vs members p kind (alloc.vec.Vec.new _) 0#usize = ok v) :
    FilteredPositions (ofKindBody h rows vs members p kind) members.val.length v := by
  refine filteredPositions (limit.trans (by decide)) run ?_
  intro w i r body
  dsimp only [ofKindBody,group_marks_loop1_loop0.body] at body
  split at body
  · obtain ⟨id,-,body⟩ := (bind_eq_ok ..).mp body
    iterate 3 obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨k,start⟩,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨u,add,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    refine ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,?_⟩
    split at add
    · exact .inr ⟨id,add⟩
    exact .inl (Result.ok_injective add).symm
  cases Result.ok_injective body
  rfl

abbrev kindBody (h : Heap) (rows : Slice Row) (vs members : Slice Usize) (p : Usize)
    (z : Slice Bool × Usize) := group_marks_loop1.body h rows vs members p z.1 z.2

def KindVisit (h : Heap) (rows : Slice Row) (vs members : Slice Usize) (p : Usize)
    (z : Slice Bool × Usize) (r : ControlFlow (Slice Bool × Usize) (Slice Bool)) :=
  match r with
  | .done _ => True
  | .cont (y,_) => ∃ v starts order,
      FilteredPositions (ofKindBody h rows vs members p z.2) members.val.length v ∧
      GroupOrder h rows vs v.deref p starts order ∧
      sweep_group_loop1 h rows vs v.deref p z.1 starts order none 0#usize = ok y

def MarkGroup (h : Heap) (rows : Slice Row) (vs members ranges : Slice Usize) (b y : Slice Bool) :=
  group_marks h rows vs members ranges b = ok y ∧
    (core.slice.Slice.is_empty ranges = ok true ∨ ∃ p, ranges.index_usize 0#usize = ok p ∧
      History (kindBody h rows vs members p) (KindVisit h rows vs members p) (b,0#usize) y)

theorem markGroup {h rows vs members ranges b y} (cap : members.val.length ≤ 2^30)
    (call : group_marks h rows vs members ranges b = ok y) : MarkGroup h rows vs members ranges b y := by
  refine ⟨call,?_⟩
  unfold group_marks at call
  obtain ⟨empty,test,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨unit',-,call⟩ := (bind_eq_ok ..).mp call
  split at call
  · exact .inl (by subst empty; exact test)
  obtain ⟨p,get,call⟩ := (bind_eq_ok ..).mp call
  refine .inr ⟨p,get,(historyOfCall (fun _ => True) (fun _ => True)
    (work := KindVisit h rows vs members p) call trivial ?_).1⟩
  rintro ⟨flags,k⟩ - r body
  dsimp only [kindBody,group_marks_loop1.body] at body
  split at body
  · obtain ⟨v,read,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨u,sweep,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,-,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have path := ofKindPath cap read
    unfold sweep_group at sweep
    obtain ⟨starts,build,sweep⟩ := (bind_eq_ok ..).mp sweep
    obtain ⟨order,sort,sweep⟩ := (bind_eq_ok ..).mp sweep
    exact ⟨⟨v,starts,order,path,groupOrder (by simpa using path.2.trans cap) build sort,sweep⟩,trivial⟩
  cases Result.ok_injective body
  exact ⟨trivial,trivial⟩

abbrev sweepBody (h : Heap) (rows : Slice Row) (vs : Slice Usize) (marks : KeyTable)
    (groups : KeyGroups) (z : RawCursor Bool) :=
  conflict_rows_loop3.body h rows vs marks groups z.1 z.2

def SweepVisit (h : Heap) (rows : Slice Row) (vs : Slice Usize) (marks : KeyTable)
    (groups : KeyGroups) (z : RawCursor Bool) (r : ControlFlow (RawCursor Bool) (alloc.vec.Vec Bool)) :=
  match r with
  | .done _ => True
  | .cont (out,_) => ∃ members, ∃ id : Usize, ∃ row key ranges b back y,
      groups.val[z.2.val]? = some members ∧ members.val[0]? = some id ∧
      rows.val[id.val]? = some row ∧ key_of vs row = ok key ∧
      FilteredPositions (rangePlaces marks key.len) key.len.val ranges ∧
      z.1.deref_mut = (b,back) ∧ MarkGroup h rows vs members.deref ranges.deref b y ∧ out = back y

theorem sweepPath {nodes h rows vs rl marks groups blank marked}
    (rep : RowsRep nodes h ((vs : Slice Usize).val.map (·.val)) (rows : Slice Row).val rl)
    (limit : vs.val.length ≤ 2^51) (room : GroupRoom groups)
    (run : conflict_rows_loop3 h rows vs marks groups blank 0#usize = ok marked) :
    History (sweepBody h rows vs marks groups) (SweepVisit h rows vs marks groups)
      (blank,0#usize) marked := by
  refine (historyOfCall (fun _ => True) (fun _ => True)
    (work := SweepVisit h rows vs marks groups) run trivial ?_).1
  rintro ⟨flags,i⟩ - r body
  dsimp only [sweepBody,conflict_rows_loop3.body] at body
  split at body
  · obtain ⟨members,idx,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨id,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨row,pos,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨key,read,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨ranges,places,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨b,back⟩,edit,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨y,call,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,-,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have found := QueryCanon.vec_index_eq_ok idx
    have size := (room.2 members (List.mem_of_getElem? found)).1
    have atRow := QueryCanon.slice_index_eq_ok pos
    exact ⟨⟨members,id,row,key,ranges,b,back,y,found,by simpa using QueryCanon.vec_index_eq_ok get,
      atRow,read,rangesMarked (by simpa using (keySliceBound rep atRow read).trans limit) places,
      Result.ok_injective edit,markGroup (by simpa using size) call,rfl⟩,trivial⟩
  cases Result.ok_injective body
  exact ⟨trivial,trivial⟩

end Lemma.Machine.GlobalBytes
