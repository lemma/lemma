module
public import Proofs.Machine.BytesSearchRun

/-! The two push-only scans used by junctions and projections. A rejected
insert still belongs to the table history. The first missing operand stays
outside the separate tail vector. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

abbrev freshMore := alloc.vec.Vec.new eval.outcome.Place

theorem distinctStorage (word : Usize.max = 2^64-1) {frame ids v ps}
    (places : eval.reads.places_of frame (alloc.vec.Vec.deref ids) = ok v)
    (uniq : distinct v.deref = ok ps) (len : ids.val.length ≤ 2^55) :
    GraphRoom v.val.length placeBytes ∧ ps.val.length ≤ ids.val.length ∧ ∃ t, SeenStorage ps t := by
  obtain ⟨x,eq,contents⟩ := spec_imp_exists (Lists.places_of_spec frame ids.deref)
  cases Result.ok_injective (places.symm.trans eq)
  have size : v.val.length ≤ 2^55 := by rw [contents,List.length_map,QueryAStep.deref_val]; exact len
  refine ⟨wideRoomOf size (by decide),?_⟩
  unfold distinct at uniq
  obtain ⟨first,new,uniq⟩ := (bind_eq_ok ..).mp uniq
  obtain ⟨y,hy,empty,-⟩ := keyTable_new_ok
  cases Result.ok_injective (new.symm.trans hy)
  unfold distinct_loop at uniq
  refine QueryCanon.loop_ok_inv
    (fun z : ReadVec × KeyTable × Usize => Inserts first z.2.1 ∧ z.1.val.length ≤ z.2.2.val ∧
      z.2.1.entries.val.length ≤ z.2.2.val ∧ z.2.2.val ≤ v.val.length)
    (fun x => x.val.length ≤ ids.val.length ∧ ∃ t, SeenStorage x t) ?_ ⟨.refl,by simp,by simp [empty],by simp⟩ uniq
  rintro ⟨u,t,i⟩ ⟨path,items,count,cap⟩ r body
  change distinct_loop.body v.deref u t i = ok r at body
  dsimp only [distinct_loop.body] at body
  dsimp only at path items count cap
  split at body
  · rename_i lt
    obtain ⟨p,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨b,t'⟩,ins,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨u',push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have le : i.val < v.val.length := by
      rw [← QueryAStep.deref_val v]
      scalar_tac
    obtain ⟨k,eq,hk⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    cases Result.ok_injective (inc.symm.trans eq)
    have next : j.val = i.val + 1 := by simpa using hk
    have bound := (insertLength ins).2
    refine ⟨.step path ins,?_,by dsimp only; omega,by dsimp only; omega⟩
    change u'.val.length ≤ j.val
    split at push
    · rw [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
      omega
    · cases Result.ok_injective push
      omega
  · cases Result.ok_injective body
    have length : v.val.length = ids.val.length := by rw [contents,List.length_map,QueryAStep.deref_val]
    exact ⟨items.trans (cap.trans length.le),t,wideRoomOf (items.trans (cap.trans size)) (by decide),first,new,
      indexHistory word new path ((count.trans (cap.trans size)).trans (by decide))⟩

def NeedAllStorage (rr : ReadReps) (ps : ReadVec)
    (a : core.result.Result Unit eval.outcome.Place) (more : ReadVec) : Prop :=
  ∃ missing, need_all_loop0 rr ps.deref freshMore 0#usize = ok missing ∧
    missing.val.length ≤ ps.val.length ∧ GraphRoom missing.val.length placeBytes ∧
    ((missing.val = [] ∧ a = .Ok () ∧ more = freshMore) ∨
      ∃ q, missing.val = q :: more.val ∧ a = .Err q ∧
        need_all_loop1 freshMore missing 1#usize = ok more ∧ GraphRoom more.val.length placeBytes)

theorem needAllStorage {rr a more} {ps : ReadVec} (cap : GraphRoom ps.val.length placeBytes)
    (call : need_all rr (alloc.vec.Vec.deref ps) freshMore = ok (a,more)) :
    NeedAllStorage rr ps a more := by
  unfold need_all at call
  obtain ⟨v,scan,call⟩ := (bind_eq_ok ..).mp call
  have length : v.val.length ≤ ps.val.length := by
    unfold need_all_loop0 at scan
    refine QueryCanon.loop_ok_inv
      (fun z : ReadVec × Usize => z.1.val.length ≤ z.2.val ∧ z.2.val ≤ ps.val.length)
      (fun u => u.val.length ≤ ps.val.length) ?_ ⟨by simp,by simp⟩ scan
    rintro ⟨u,i⟩ ⟨len,le⟩ r body
    change need_all_loop0.body rr ps.deref u i = ok r at body
    dsimp only [need_all_loop0.body] at body
    dsimp only at len le
    split at body
    · rename_i lt
      obtain ⟨p,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨b,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨x,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have pos : i.val < ps.val.length := by
        rw [← QueryAStep.deref_val ps]
        scalar_tac
      obtain ⟨k,eq,hk⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      cases Result.ok_injective (inc.symm.trans eq)
      have next : j.val = i.val + 1 := by simpa using hk
      refine ⟨?_,by dsimp only; omega⟩
      change x.val.length ≤ j.val
      split at push
      · cases Result.ok_injective push
        omega
      · rw [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
        omega
    · cases Result.ok_injective body
      exact len.trans le
  have fit := VecFits.mono cap.1 length le_rfl
  refine ⟨v,scan,length,graphRoom fit (by decide),?_⟩
  simp only [alloc.vec.Vec.is_empty,bind_ok] at call
  split at call
  · rename_i empty
    cases Result.ok_injective call
    exact .inl ⟨by simpa using empty,rfl,rfl⟩
  obtain ⟨x,tail,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨q,head,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  obtain ⟨y,eq,contents⟩ := spec_imp_exists (need_all_loop1_spec freshMore v (by simp [freshMore]))
  cases Result.ok_injective (tail.symm.trans eq)
  have split : v.val = q :: more.val := by
    have slot := (vec_index_usize_eq_ok_iff ..).mp head
    rw [contents]
    cases he : v.val with
    | nil => simp [he] at slot
    | cons a xs => simp [he] at slot; subst a; rfl
  rw [split,List.length_cons] at fit
  exact .inr ⟨q,split,rfl,tail,graphRoom (VecFits.mono fit (Nat.le_succ _) le_rfl) (by decide)⟩

end Lemma.Machine.GlobalBytes
