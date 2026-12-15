module
public import Proofs.Machine.BytesRaiseAll

/-! The two keyed_rows requirement loops share one vector. Each conflicting
row copies its own slice here and copies it again inside raise_all. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.keyed Lemma.eval.heap

namespace Lemma.Machine.GlobalBytes

abbrev ReqVec := alloc.vec.Vec Requirement
abbrev emptyReqBody (e : alloc.vec.Vec Usize) (z : RawCursor Requirement) :=
  keyed_rows_loop0.body e z.1 z.2
abbrev conflictReqBody (rows : alloc.vec.Vec Row) (vs : Slice Usize) (c : alloc.vec.Vec Usize)
    (z : RawCursor Requirement) := keyed_rows_loop1.body rows vs c z.1 z.2

def EmptyReqPath (e : alloc.vec.Vec Usize) (v : ReqVec) :=
  CountedPushPath (emptyReqBody e) e.val.length requirementBytes (alloc.vec.Vec.new _) v ∧
  v.val = e.val.map Requirement.KeyContainsValue

theorem emptyReqPath {e v} (limit : e.val.length ≤ 2^52)
    (call : keyed_rows_loop0 e (alloc.vec.Vec.new _) 0#usize = ok v) : EmptyReqPath e v := by
  refine ⟨pushPathBound (keyed_vec_fits (by simpa) (by decide)) (by decide) call ?_,?_⟩
  · intro u i r body
    dsimp only [emptyReqBody,keyed_rows_loop0.body] at body
    split at body
    · obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
    cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩
  · refine QueryCanon.loop_ok_inv (f := emptyReqBody e)
      (fun z => z.1.val = (e.val.take z.2.val).map Requirement.KeyContainsValue)
      (fun y => y.val = e.val.map Requirement.KeyContainsValue) ?_ (by simp) call
    rintro ⟨u,i⟩ prev r body
    dsimp only at prev
    dsimp only [emptyReqBody,keyed_rows_loop0.body] at body
    split at body
    · obtain ⟨x,idx,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have step : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
      have pos := QueryCanon.vec_index_eq_ok idx
      simp [Replay.vec_push_ok_val push,prev,step,List.take_add_one,pos]
    cases Result.ok_injective body
    rwa [List.take_of_length_le (by scalar_tac : e.val.length ≤ i.val)] at prev

def ConflictReqVisit (rows : alloc.vec.Vec Row) (vs : Slice Usize) (c : alloc.vec.Vec Usize)
    (v : ReqVec) (z : RawCursor Requirement) (r : ControlFlow (RawCursor Requirement) ReqVec) :=
  z.1.val.length = v.val.length + z.2.val ∧ GraphRoom z.1.val.length requirementBytes ∧
  match r with
  | .done w => z.2.val = c.val.length ∧ w = z.1
  | .cont (w,j) => ∃ k row key ids, c.val[z.2.val]? = some k ∧ rows.val[k.val]? = some row ∧
      key_of vs row = ok key ∧ eval.copies.copy_ids key = ok ids ∧ ids.val = key.val ∧
      CountedPushPath (copyBody key) key.val.length idBytes (alloc.vec.Vec.new _) ids ∧
      z.1.push (.KeysDistinct ids) = ok w ∧ j.val = z.2.val+1

def ConflictReqPath (rows : alloc.vec.Vec Row) (vs : Slice Usize) (c : alloc.vec.Vec Usize)
    (v w : ReqVec) :=
  History (conflictReqBody rows vs c) (ConflictReqVisit rows vs c v) (v,0#usize) w ∧
    w.val.length = v.val.length + c.val.length ∧ ∀ req ∈ w.val, KeyRequirement req

theorem keySliceBound {nodes h} {vs : Slice Usize} {rows : List Row} {rl} {k : Nat} {row key}
    (rep : RowsRep nodes h (vs.val.map (·.val)) rows rl)
    (pos : rows[k]? = some row) (read : key_of vs row = ok key) :
    key.val.length ≤ vs.val.length := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp pos
  obtain ⟨I,ks,-,-,le,-⟩ := kd_rowsRep_get rep k lt
  subst row
  have shape := spec_at (kd_key_of_spec vs rows[k] (by simpa using le)) read
  have equal := congrArg List.length shape
  simp only [List.length_map,List.length_take,List.length_drop] at equal
  omega

theorem conflictReqPath {nodes h rows vs rl c v w}
    (rep : RowsRep nodes h (vs.val.map (·.val)) rows.val rl) (size : vs.val.length ≤ 2^51)
    (limit : v.val.length + c.val.length ≤ 2^52) (start : ∀ req ∈ v.val, KeyRequirement req)
    (run : keyed_rows_loop1 rows vs c v 0#usize = ok w) : ConflictReqPath rows vs c v w := by
  refine historyOfCall (fun z : RawCursor Requirement => z.2.val ≤ c.val.length ∧
      z.1.val.length = v.val.length + z.2.val ∧ ∀ req ∈ z.1.val, KeyRequirement req)
    (fun y => y.val.length = v.val.length + c.val.length ∧ ∀ req ∈ y.val, KeyRequirement req)
    run ⟨by simp,by simp,start⟩ ?_
  rintro ⟨u,i⟩ ⟨le,len,keys⟩ r body
  dsimp only at le len keys
  have room := graphRoomWide (keyed_vec_fits (show u.val.length ≤ 2^52 by omega)
    (show requirementBytes ≤ cellBytes by decide)) (by decide)
  dsimp only [conflictReqBody,keyed_rows_loop1.body] at body
  split at body
  · have lt : i.val < c.val.length := by scalar_tac
    obtain ⟨k,idx,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨row,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨key,read,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨ids,copy,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨y,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have pos := QueryCanon.vec_index_eq_ok get
    have part := keySliceBound rep pos read
    have eq := spec_at (Lists.copy_ids_spec key) copy
    have fit := keyCopy_fits vs size ids key part (by rw [eq])
    rw [eq] at fit
    have step : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    refine ⟨⟨len,room,k,row,key,ids,QueryCanon.vec_index_eq_ok idx,pos,read,copy,eq,
      copyPathBound fit (by decide) copy,push,step⟩,by dsimp only; omega,?_,?_⟩
    · simp [Replay.vec_push_ok_val push,step,len,Nat.add_assoc]
    simp only [Replay.vec_push_ok_val push,List.mem_append,List.mem_singleton]
    rintro req (mem | rfl)
    · exact keys _ mem
    exact (congrArg List.length eq).le.trans (part.trans size)
  · cases Result.ok_injective body
    have endAt : i.val = c.val.length := by scalar_tac
    exact ⟨⟨len,room,endAt,rfl⟩,by omega,keys⟩

end Lemma.Machine.GlobalBytes
