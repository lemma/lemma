module
public import Proofs.Machine.BytesKeyIndex

/-! The conflict scan reads every row. Rejected keys do not insert marks.
Each kept key inserts at most one range place, including a possible hit. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.keyed Lemma.eval.heap Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

abbrev markBody (h : Heap) (key : Slice Usize) (z : KeyTable × Usize) :=
  conflict_rows_loop0_loop1.body h key z.1 z.2

theorem markSteps {h key t u} (run : conflict_rows_loop0_loop1 h t key 0#usize = ok u) :
    History (markBody h key) (fun z _ => Inserts t z.1) (t,0#usize) u ∧ Inserts t u := by
  refine historyOfCall (fun z => Inserts t z.1) (Inserts t) run .refl ?_
  rintro ⟨a,i⟩ pre r body
  refine ⟨pre,?_⟩
  dsimp only [markBody,conflict_rows_loop0_loop1.body] at body
  split at body
  · obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨shape,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨b,choose,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,-,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    cases shape with
    | Never | Point => cases Result.ok_injective choose; exact pre
    | Span =>
      obtain ⟨⟨fresh,y⟩,ins,choose⟩ := (bind_eq_ok ..).mp choose
      cases Result.ok_injective choose
      exact pre.step ins
  cases Result.ok_injective body
  exact pre

abbrev keepBody (h : Heap) (rows : Slice Row) (vs : Slice Usize) (z : SourceCursor) :=
  conflict_rows_loop0.body h rows vs z.1 z.2.1 z.2.2

def KeepVisit (h : Heap) (rows : Slice Row) (vs : Slice Usize) (first : KeyTable)
    (z : SourceCursor) (r : ControlFlow SourceCursor (alloc.vec.Vec Usize × KeyTable)) :=
  GraphRoom z.1.val.length idBytes ∧ IndexHistory first z.2.1 ∧
  match r with
  | .done _ => True
  | .cont (v,t,j) => ∃ row key good, rows.val[z.2.2.val]? = some row ∧ key_of vs row = ok key ∧
      conflict_rows_loop0_loop0 h key true 0#usize = ok good ∧ j.val = z.2.2.val+1 ∧
      if good then z.1.push z.2.2 = ok v ∧
        History (markBody h key) (fun a _ => Inserts z.2.1 a.1) (z.2.1,0#usize) t
      else v = z.1 ∧ t = z.2.1

theorem keepPath {h rows vs first kept marks nodes rl} (word : Usize.max = 2^64-1)
    (rep : RowsRep nodes h ((vs : Slice Usize).val.map (·.val)) (rows : Slice Row).val rl)
    (len : rows.val.length ≤ 2^30) (last : ∀ i, KeyRangeLast (kdKeyOf rl i))
    (new : KeyTable.new = ok first)
    (run : conflict_rows_loop0 h rows vs (alloc.vec.Vec.new _) first 0#usize = ok (kept,marks)) :
    History (keepBody h rows vs) (KeepVisit h rows vs first) (alloc.vec.Vec.new _,first,0#usize)
      (kept,marks) ∧ IndexHistory first marks := by
  obtain ⟨empty,wf,slots⟩ := spec_at Bytes.table_new_slots_spec new
  refine historyOfCall (fun z : SourceCursor => z.2.2.val ≤ rows.val.length ∧
      z.1.val.length ≤ z.2.2.val ∧ Inserts first z.2.1 ∧ WfKeyTable z.2.1 ∧
      z.2.1.entries.val.length ≤ z.2.2.val ∧
      z.2.1.slots.val.length ≤ max 16 (4 * z.2.1.entries.val.length))
    (fun y => IndexHistory first y.2) run ⟨by simp,by simp,.refl,wf,by simp [empty],by simp [slots]⟩ ?_
  rintro ⟨v,t,i⟩ ⟨le,num,pre,valid,entries,old⟩ r body
  dsimp only at le num pre valid entries old
  have room := rawRoom (num.trans (le.trans len)) (show idBytes ≤ 16 by decide)
  have paid := indexHistory word new pre (entries.trans (le.trans (len.trans (by decide))))
  dsimp only [keepBody,conflict_rows_loop0.body] at body
  split at body
  case isFalse => cases Result.ok_injective body; exact ⟨⟨room,paid,trivial⟩,paid⟩
  obtain ⟨row,idx,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨key,read,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨checked,-,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨good,test,body⟩ := (bind_eq_ok ..).mp body
  have pos := QueryCanon.slice_index_eq_ok idx
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp pos
  cases good with
  | false =>
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have step : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    exact ⟨⟨room,paid,_,key,false,pos,read,test,step,rfl,rfl⟩,by dsimp only; omega,
      by dsimp only; omega,pre,valid,by dsimp only; omega,old⟩
  | true =>
    obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨u,add,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have step : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    have krep := spec_at (kd_key_of_rep rows vs rl rep i.val lt) read
    obtain ⟨okTable,count,slots',-⟩ := spec_at
      (kd_mark_spec h key _ krep (last i.val) t valid (by omega) old) add
    obtain ⟨trace,path⟩ := markSteps add
    refine ⟨⟨room,paid,_,key,true,pos,read,test,step,push,trace⟩,by dsimp only; omega,?_,
      pre.trans path,okTable,by dsimp only; omega,slots'⟩
    simp only [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
    omega

abbrev PositionBody := RawCursor Usize → Result (ControlFlow (RawCursor Usize) (alloc.vec.Vec Usize))
def FilteredPositions (body : PositionBody) (n : Nat) (v : alloc.vec.Vec Usize) :=
  History body (fun z _ => z.1.val.length ≤ z.2.val ∧ z.2.val ≤ n ∧ GraphRoom z.1.val.length idBytes)
    (alloc.vec.Vec.new _,0#usize) v ∧ v.val.length ≤ n

theorem filteredPositions {body : PositionBody} {n v} (limit : n ≤ 2^51)
    (run : loop body (alloc.vec.Vec.new _,0#usize) = ok v)
    (step : ∀ w i r, body (w,i) = ok r → match r with
      | .done y => y = w
      | .cont (y,j) => i.val < n ∧ j.val = i.val+1 ∧ (y = w ∨ ∃ x, w.push x = ok y)) :
    FilteredPositions body n v := by
  refine historyOfCall (fun z => z.1.val.length ≤ z.2.val ∧ z.2.val ≤ n) (fun w => w.val.length ≤ n)
    run (by simp) ?_
  rintro ⟨w,i⟩ ⟨count,le⟩ r eq
  dsimp only at count le
  refine ⟨⟨count,le,graphRoom (keyed_vec_fits (by dsimp only; omega) (by decide)) (by decide)⟩,?_⟩
  have edge := step w i r eq
  match r with
  | .done y => exact edge.symm ▸ count.trans le
  | .cont (y,j) =>
    obtain ⟨lt,inc,add⟩ := edge
    dsimp only
    rcases add with rfl | ⟨x,push⟩
    · omega
    rw [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
    omega

abbrev collectMarks (v : alloc.vec.Vec Bool) (z : RawCursor Usize) :=
  conflict_rows_loop4.body v z.1 z.2
abbrev rangePlaces (t : KeyTable) (n : Usize) (z : RawCursor Usize) :=
  range_places_loop.body t n z.1 z.2

theorem collectMarked {v y} (len : v.val.length ≤ 2^51)
    (run : conflict_rows_loop4 v (alloc.vec.Vec.new _) 0#usize = ok y) :
    FilteredPositions (collectMarks v) v.val.length y := by
  refine filteredPositions len run ?_
  intro w i r body
  dsimp only [collectMarks,conflict_rows_loop4.body] at body
  split at body
  · obtain ⟨b,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨u,add,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    refine ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,?_⟩
    split at add
    · exact .inr ⟨i,add⟩
    exact .inl (Result.ok_injective add).symm
  cases Result.ok_injective body
  rfl

theorem rangesMarked {t n y} (len : n.val ≤ 2^51)
    (run : range_places t n = ok y) : FilteredPositions (rangePlaces t n) n.val y := by
  refine filteredPositions len run ?_
  intro w i r body
  dsimp only [rangePlaces,range_places_loop.body] at body
  split at body
  · obtain ⟨b,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨u,add,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    refine ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,?_⟩
    split at add
    · exact .inr ⟨i,add⟩
    exact .inl (Result.ok_injective add).symm
  cases Result.ok_injective body
  rfl

end Lemma.Machine.GlobalBytes
