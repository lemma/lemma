module
public import Proofs.Machine.BytesKeySweep

/-! The conflict groups and their private hash chains are discarded before
keyed_rows returns. Keep the table, link and range-place histories here. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.keyed Lemma.eval.heap Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

abbrev GroupCursor := KeyGroups × KeyLinks × KeyTable × Usize
abbrev groupsBody (h : Heap) (rows : Slice Row) (vs : Slice Usize)
    (kept : alloc.vec.Vec Usize) (marks : KeyTable) (z : GroupCursor) :=
  conflict_rows_loop1.body h rows vs kept marks z.1 z.2.1 z.2.2.1 z.2.2.2

def GroupVisit (rows : Slice Row) (vs : Slice Usize) (first marks : KeyTable)
    (z : GroupCursor) (r : ControlFlow GroupCursor KeyGroups) :=
  IndexHistory first z.2.2.1 ∧ GraphRoom z.2.1.val.length optUsizeBytes ∧
  match r with
  | .done _ => True
  | .cont u => ∃ k : Nat, ∃ row key v, rows.val[k]? = some row ∧ key_of vs row = ok key ∧
      range_places marks key.len = ok v ∧ FilteredPositions (rangePlaces marks key.len)
        key.len.val v ∧ Inserts z.2.2.1 u.2.2.1

theorem groupsPath {h rows vs first kept marks groups nodes rl} (word : Usize.max = 2^64-1)
    (rep : RowsRep nodes h ((vs : Slice Usize).val.map (·.val)) (rows : Slice Row).val rl)
    (limit : vs.val.length ≤ 2^51) (len : kept.val.length ≤ 2^30)
    (new : KeyTable.new = ok first)
    (run : conflict_rows_loop1 h rows vs kept marks (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) first 0#usize = ok groups) :
    History (groupsBody h rows vs kept marks) (GroupVisit rows vs first marks)
      (alloc.vec.Vec.new _,alloc.vec.Vec.new _,first,0#usize) groups := by
  obtain ⟨empty,-,-⟩ := spec_at Bytes.table_new_slots_spec new
  refine (historyOfCall (fun z : GroupCursor => z.2.2.2.val ≤ kept.val.length ∧
      z.2.1.val.length ≤ z.2.2.2.val ∧ Inserts first z.2.2.1 ∧
      z.2.2.1.entries.val.length ≤ z.2.2.2.val) (fun _ => True)
    (body := groupsBody h rows vs kept marks) (work := GroupVisit rows vs first marks)
    run ⟨by simp,by simp,.refl,by simp [empty]⟩ ?_).1
  rintro ⟨gs,nx,t,i⟩ ⟨le,num,pre,entries⟩ r body
  dsimp only at le num pre entries
  have room := rawRoom (num.trans (le.trans len)) (show optUsizeBytes ≤ 16 by decide)
  have paid := indexHistory word new pre (entries.trans (le.trans (len.trans (by decide))))
  dsimp only [groupsBody,conflict_rows_loop1.body] at body
  split at body
  case isFalse => cases Result.ok_injective body; exact ⟨⟨paid,room,trivial⟩,trivial⟩
  have lt : i.val < kept.val.length := by scalar_tac
  obtain ⟨k,-,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨row,idx,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨key,read,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨v,places,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨hash,-,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨head,-,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨found,-,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨⟨gs',nx',t'⟩,add,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
  cases Result.ok_injective body
  have step : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
  have pos := QueryCanon.slice_index_eq_ok idx
  have path := rangesMarked (by simpa using (keySliceBound rep pos read).trans limit) places
  have growth : Inserts t t' ∧ t'.entries.val.length ≤ t.entries.val.length + 1 ∧
      nx'.val.length ≤ nx.val.length + 1 := by
    cases found with
    | some =>
      obtain ⟨⟨x,back⟩,-,add⟩ := (bind_eq_ok ..).mp add
      iterate 2 obtain ⟨a,-,add⟩ := (bind_eq_ok ..).mp add
      cases Result.ok_injective add
      exact ⟨.refl,Nat.le_succ _,Nat.le_succ _⟩
    | none =>
      iterate 3 obtain ⟨a,-,add⟩ := (bind_eq_ok ..).mp add
      obtain ⟨⟨y,u⟩,link,add⟩ := (bind_eq_ok ..).mp add
      cases Result.ok_injective add
      cases head with
      | none =>
        obtain ⟨z,push,link⟩ := (bind_eq_ok ..).mp link
        obtain ⟨⟨b,t2⟩,ins,link⟩ := (bind_eq_ok ..).mp link
        cases Result.ok_injective link
        exact ⟨.step .refl ins,(insertLength ins).2,by simp [Replay.vec_push_ok_val push]⟩
      | some =>
        obtain ⟨o,-,link⟩ := (bind_eq_ok ..).mp link
        obtain ⟨z,push,link⟩ := (bind_eq_ok ..).mp link
        obtain ⟨⟨x,back⟩,edit,link⟩ := (bind_eq_ok ..).mp link
        rw [alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize] at edit
        obtain ⟨old,-,edit⟩ := (bind_eq_ok ..).mp edit
        cases Result.ok_injective edit
        cases Result.ok_injective link
        exact ⟨.refl,Nat.le_succ _,by simp [Replay.vec_push_ok_val push]⟩
  exact ⟨⟨paid,room,k.val,row,key,v,pos,read,places,path,growth.1⟩,by dsimp only; omega,
    by dsimp only; omega,pre.trans growth.1,by dsimp only; omega⟩

abbrev blankBody (rows : Slice Row) (z : RawCursor Bool) :=
  conflict_rows_loop2.body rows z.1 z.2

def ConflictPath (h : Heap) (rows : Slice Row) (vs : Slice Usize) (result : alloc.vec.Vec Usize) :=
  conflict_rows h rows vs = ok result ∧ result.val.length ≤ rows.val.length ∧
    ∃ first kept marks groups blank marked, KeyTable.new = ok first ∧
      History (keepBody h rows vs) (KeepVisit h rows vs first) (alloc.vec.Vec.new _,first,0#usize)
        (kept,marks) ∧ IndexHistory first marks ∧
      History (groupsBody h rows vs kept marks) (GroupVisit rows vs first marks)
        (alloc.vec.Vec.new _,alloc.vec.Vec.new _,first,0#usize) groups ∧ GroupRoom groups ∧
      CountedPushPath (blankBody rows) rows.val.length 1 (alloc.vec.Vec.new _) blank ∧
      conflict_rows_loop3 h rows vs marks groups blank 0#usize = ok marked ∧
      History (sweepBody h rows vs marks groups) (SweepVisit h rows vs marks groups)
        (blank,0#usize) marked ∧
      marked.val.length = rows.val.length ∧ GraphRoom marked.val.length 1 ∧
      FilteredPositions (collectMarks marked) marked.val.length result

theorem conflictPath {h rows vs result nodes rl} (word : Usize.max = 2^64-1)
    (rep : RowsRep nodes h ((vs : Slice Usize).val.map (·.val)) (rows : Slice Row).val rl)
    (limit : vs.val.length ≤ 2^51) (len : rows.val.length ≤ 2^30)
    (last : ∀ r ∈ rl, KeyRangeLast r.2)
    (call : conflict_rows h rows vs = ok result) : ConflictPath h rows vs result := by
  have sq : rows.val.length * rows.val.length ≤ Usize.max :=
    (Nat.mul_le_mul len len).trans (by omega)
  have last' : ∀ m, KeyRangeLast (kdKeyOf rl m) := by
    intro m
    unfold kdKeyOf
    cases hm : rl[m]? with
    | none => intro k v hv; simp at hv
    | some r => exact last r (List.mem_of_getElem? hm)
  refine ⟨call,?_⟩
  unfold conflict_rows at call
  obtain ⟨first,new,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨kept,marks⟩,keep,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨groups,build,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨blank,fill,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨marked,mark,collect⟩ := (bind_eq_ok ..).mp call
  obtain ⟨empty,wf,slots⟩ := spec_at Bytes.table_new_slots_spec new
  obtain ⟨order,valid,okMarks,-⟩ := spec_at
    (kd_keep_spec h rows vs rl rep last' sq first empty wf slots) keep
  have used : (kept.val.map (·.val)).length ≤ 2^30 := by
    rw [order]
    exact (List.length_filter_le _ _).trans (by simpa)
  obtain ⟨ne,perm,same,apart⟩ := spec_at (kd_groups_spec h rows vs rl rep sq kept marks order
    valid okMarks first empty wf slots) build
  have grouped : KdGroupsOk rl marks (kept.val.map (·.val)) (kdGs groups.val) := by
    refine ⟨by rw [order]; exact List.nodup_range.filter _,?_,?_,ne,perm,same,apart⟩
    · intro m mem
      rw [order,List.mem_filter] at mem
      simpa [kdKeptB] using mem.2
    rw [← kd_rowsRep_length rep]
    exact okMarks
  have init := spec_at (kd_unmarked_spec rows) fill
  have n : blank.val.length = rows.val.length := by simp [init]
  have change := spec_at (kd_marks_loop_spec h rows vs rl rep valid groups grouped blank n) mark
  have count := change.1.trans n
  have walk := collectMarked (count.le.trans (len.trans (by decide))) collect
  obtain ⟨trace,paid⟩ := keepPath word rep len last' new keep
  refine ⟨walk.2.trans count.le,first,kept,marks,groups,blank,marked,new,trace,paid,
    groupsPath word rep limit (by simpa using used) new build,groupRoom ne perm used,
    pushPathBound (by simpa [n] using markedLoop_fits rows (len.trans (by decide)) blank n.le)
      (by decide) fill ?_,mark,sweepPath rep limit (groupRoom ne perm used) mark,
    count,graphRoom (markedLoop_fits rows (len.trans (by decide))
        marked count.le) (by decide),walk⟩
  intro u i r body
  dsimp only [blankBody,conflict_rows_loop2.body] at body
  split at body
  · obtain ⟨v,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
  cases Result.ok_injective body
  exact ⟨by scalar_tac,rfl⟩

end Lemma.Machine.GlobalBytes
