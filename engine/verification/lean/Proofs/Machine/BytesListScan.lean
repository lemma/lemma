module
public import Proofs.Machine.BytesRawList
public import Proofs.Machine.BytesJunction

/-! The two synchronized vectors of element_places and the suffix after the first missing
place. The histories start at the actual fresh vectors, including on early exits. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

abbrev IdVec := alloc.vec.Vec Usize

inductive Elements (p : eval.outcome.Place) (v e n : Usize) (base : eval.heap.Heap) :
    eval.heap.Heap → IdVec → ReadVec → Usize → Prop where
  | start : Elements p v e n base base (alloc.vec.Vec.new _) freshMore 0#usize
  | push {h ts ps k y us qs j t q} : Elements p v e n base h ts ps k →
      element_places_loop.body p v e n h ts ps k = ok (.cont (y,us,qs,j)) →
      ElementAt h p v e k j t q y → ts.push t = ok us → ps.push q = ok qs →
      GraphRoom us.val.length idBytes → GraphRoom qs.val.length placeBytes →
      Elements p v e n base y us qs j

def ElementVectors (h : eval.heap.Heap) (p : eval.outcome.Place) (v e : Usize)
    (ts : IdVec) (ps : ReadVec) (y : eval.heap.Heap) :=
  element_places h p v e = ok ((ts,ps),y) ∧ ∃ n, lists.length h v = ok n ∧ ∃ k,
    Elements p v e n h y ts ps k ∧ ts.val.length = n.val ∧ ps.val.length = n.val ∧
    GraphRoom ts.val.length idBytes ∧ GraphRoom ps.val.length placeBytes

theorem elementVectors {h p e ts ps y nodes val xs} {v : Usize} (value : ValueRep nodes h v.val val)
    (list : val.asList? = some xs) (cap : xs.length ≤ 2^30)
    (wf : WfHeap nodes h) (valid : WfHeap nodes y) (bytes : HeapBytes y)
    (call : element_places h p v e = ok ((ts,ps),y)) : ElementVectors h p v e ts ps y := by
  refine ⟨call,?_⟩
  obtain ⟨n,len,count⟩ := spec_imp_exists (length_spec v value list)
  unfold element_places at call
  simp only [len,bind_ok] at call
  obtain ⟨⟨hv,tv,pv⟩,loopCall,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  refine ⟨n,len,?_⟩
  unfold element_places_loop at loopCall
  refine StoreRun.finish (hv := y) ?_ wf (Replay.wf_room valid) bytes
  refine QueryCanon.loop_ok_inv
    (fun z : eval.heap.Heap × IdVec × ReadVec × Usize =>
      StoreRun h z.1 (Elements p v e n h z.1 z.2.1 z.2.2.1 z.2.2.2) ∧ z.2.1.val.length = z.2.2.2.val ∧
      z.2.2.1.val.length = z.2.2.2.val ∧ z.2.2.2.val ≤ n.val)
    (fun z => StoreRun h z.1 (∃ k, Elements p v e n h z.1 z.2.1 z.2.2 k ∧ z.2.1.val.length = n.val ∧
      z.2.2.val.length = n.val ∧ GraphRoom z.2.1.val.length idBytes ∧
      GraphRoom z.2.2.val.length placeBytes)) ?_ ⟨.same .start,rfl,rfl,by simp⟩ loopCall
  rintro ⟨x,u,q,i⟩ ⟨prior,a,b,c⟩ out body
  change element_places_loop.body p v e n x u q i = ok out at body
  have edge := body
  dsimp only [element_places_loop.body] at body
  dsimp only at a b c
  split at body
  · have lt : i.val < n.val := by scalar_tac
    obtain ⟨⟨t,h1⟩,elt,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨us,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨r,h2⟩,make,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨qs,append,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have step : j.val = i.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
    have l : us.val.length = j.val := by simp [Replay.vec_push_ok_val push,a,step]
    have r : qs.val.length = j.val := by simp [Replay.vec_push_ok_val append,b,step]
    refine ⟨prior.join (elementAt (p := p) elt inc make) ?_,l,r,by dsimp only; omega⟩
    exact fun seen atPos => .push seen edge atPos push append
      (wideRoomOf (by dsimp only; omega) (by decide)) (wideRoomOf (by dsimp only; omega) (by decide))
  · cases Result.ok_injective body
    have eq : i.val = n.val := by scalar_tac
    exact prior.map fun seen => ⟨i,seen,a.trans eq,b.trans eq,wideRoomOf (by dsimp only; omega) (by decide),
      wideRoomOf (by dsimp only; omega) (by decide)⟩

inductive NeedPrefix (rr : ReadReps) (ps : PlaceSlice) :
    ReadVec → Usize → Bool → Usize → Prop where
  | start : NeedPrefix rr ps freshMore (Slice.len ps) false 0#usize
  | visit {v first k u next empty j} : NeedPrefix rr ps v first false k →
      need_in_order_loop.body rr ps v first false k = ok (.cont (u,next,empty,j)) →
      (u = v ∨ ∃ p, ps.val[k.val]? = some p ∧ v.push p = ok u) →
      GraphRoom u.val.length placeBytes → NeedPrefix rr ps u next empty j

def NeedOrdered (rr : ReadReps) (ps : PlaceSlice) (v : ReadVec) :=
  ∃ first empty k, NeedPrefix rr ps v first empty k ∧
    need_in_order_loop.body rr ps v first empty k = ok (.done (v,first,empty)) ∧
    GraphRoom v.val.length placeBytes

theorem needOrdered {rr a v} {ps : PlaceSlice} (len : ps.val.length ≤ 2^30)
    (call : need_in_order rr ps freshMore = ok (a,v)) : NeedOrdered rr ps v := by
  unfold need_in_order at call
  obtain ⟨⟨u,f,b⟩,scan,call⟩ := (bind_eq_ok ..).mp call
  have eq : v = u := by
    simp only [Std.uncurry_apply_pair] at call
    split at call
    · obtain ⟨p,-,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      rfl
    cases Result.ok_injective call
    rfl
  subst v
  unfold need_in_order_loop at scan
  refine QueryCanon.loop_ok_inv
    (fun z : ReadVec × Usize × Bool × Usize => NeedPrefix rr ps z.1 z.2.1 z.2.2.1 z.2.2.2 ∧
      z.1.val.length ≤ z.2.2.2.val ∧ z.2.2.2.val ≤ ps.val.length)
    (fun z => NeedOrdered rr ps z.1) ?_ ⟨.start,by simp [freshMore],by simp⟩ scan
  rintro ⟨x,i,b,k⟩ ⟨prior,le,cap⟩ out body
  change need_in_order_loop.body rr ps x i b k = ok out at body
  have edge := body
  dsimp only at le cap
  dsimp only [need_in_order_loop.body] at body
  split at body
  · cases Result.ok_injective body
    exact ⟨i,b,k,prior,edge,wideRoomOf (by dsimp only; omega) (by decide)⟩
  next hb =>
    obtain rfl : b = false := by cases b <;> simp_all only [not_true_eq_false]
    split at body
    · have lt : k.val < ps.val.length := by scalar_tac
      obtain ⟨p,get,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨o,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨y,f,e⟩,act,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have step : j.val = k.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
      have event : y = x ∨ x.push p = ok y := by
        cases o with
        | some => cases Result.ok_injective act; exact .inl rfl
        | none =>
          obtain ⟨⟨z,t⟩,add,act⟩ := (bind_eq_ok ..).mp act
          cases Result.ok_injective act
          split at add
          · cases Result.ok_injective add; exact .inl rfl
          obtain ⟨w,push,add⟩ := (bind_eq_ok ..).mp add
          cases Result.ok_injective add
          exact .inr push
      have size : y.val.length ≤ j.val := by
        rcases event with rfl | push
        · omega
        rw [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
        omega
      exact ⟨.visit prior edge (event.imp_right fun h => ⟨p,QueryCanon.slice_index_eq_ok get,h⟩)
        (wideRoomOf (by dsimp only; omega) (by decide)),size,by dsimp only; omega⟩
    · cases Result.ok_injective body
      exact ⟨i,false,k,prior,edge,wideRoomOf (by dsimp only; omega) (by decide)⟩

end Lemma.Machine.GlobalBytes
