module
public import Proofs.Query.SearchRangeWrites
public import Proofs.Machine.Env
public import Proofs.Bytes.RequestRoom

/-! Only new frame and element cells are written by the placement loops. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes Lemma.eval.machine

namespace Lemma.Link.QuerySearch

open HeapSpec

namespace RangeWrites

private abbrev SetState := eval.heap.Heap × PlaceSet × Usize
private abbrev SetPost := eval.heap.Heap × PlaceSet

private theorem placedLoop {body : SetState → Result (ControlFlow SetState SetPost)} {z t}
    (call : loop body z = ok t)
    (step : ∀ s r, body s = ok r → RangeWrites s.1 (match r with | .cont y => y.1 | .done y => y.1)) :
    RangeWrites z.1 t.1 := by
  refine QueryCanon.loop_ok_inv (fun s => RangeWrites z.1 s.1) (fun y => RangeWrites z.1 y.1)
    ?_ (same _) call
  intro s pre r eq
  cases r <;> exact pre.trans (step s _ eq)

private theorem memberFrame {h i l e p hv}
    (call : eval.cells.member_place h i l e = ok (p,hv)) : RangeWrites h hv := by
  unfold eval.cells.member_place at call
  obtain ⟨⟨frame,h1⟩,made,eq⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective eq
  unfold eval.cells.make_frame at made
  exact intern made trivial

theorem rootPlaces {ctx h roots hv}
    (call : eval.context.Ctx.root_places ctx h = ok (roots,hv)) : RangeWrites h hv := by
  unfold eval.context.Ctx.root_places at call
  obtain ⟨⟨i,u⟩,instanceCall,call⟩ := (bind_eq_ok ..).mp call
  unfold eval.cells.make_instance at instanceCall
  have start := intern instanceCall trivial
  obtain ⟨defn,_,call⟩ := (bind_eq_ok ..).mp call
  cases defn with
  | none => exact (fail_not_ok call).elim
  | some d =>
    unfold eval.context.Ctx.root_places_loop at call
    refine QueryCanon.loop_ok_inv (fun s => RangeWrites h s.1) (fun y => RangeWrites h y.2)
      ?_ start call
    rintro ⟨heap,places,j⟩ pre r run
    unfold eval.context.Ctx.root_places_loop.body at run
    dsimp only at run
    split at run
    · obtain ⟨m,_,run⟩ := (bind_eq_ok ..).mp run
      obtain ⟨⟨p,h1⟩,write,run⟩ := (bind_eq_ok ..).mp run
      obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
      obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
      cases Result.ok_injective run
      exact pre.trans (memberFrame write)
    · cases Result.ok_injective run
      exact pre

private theorem members {ctx h places i hv ps}
    (call : add_member_places ctx h places i = ok (hv,ps)) : RangeWrites h hv := by
  unfold add_member_places at call
  obtain ⟨d,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨o,_,call⟩ := (bind_eq_ok ..).mp call
  cases o with
  | none => exact (fail_not_ok call).elim
  | some definition =>
    unfold add_member_places_loop at call
    refine placedLoop call ?_
    rintro ⟨heap, set, j⟩ r run
    unfold add_member_places_loop.body at run
    dsimp only at run
    split at run
    · obtain ⟨member,_,run⟩ := (bind_eq_ok ..).mp run
      obtain ⟨⟨p,h1⟩,write,run⟩ := (bind_eq_ok ..).mp run
      obtain ⟨⟨_,_⟩,_,run⟩ := (bind_eq_ok ..).mp run
      obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
      cases Result.ok_injective run
      exact memberFrame write
    · cases Result.ok_injective run
      exact same _

private theorem swept {ctx h x qs hv}
    (call : swept_by_value ctx h x = ok (qs,hv)) : RangeWrites h hv := by
  unfold swept_by_value at call
  obtain ⟨scan,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨heap,places⟩,run,eq⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective eq
  unfold swept_by_value_loop at run
  refine placedLoop run ?_
  rintro ⟨heap, set, j⟩ r run
  unfold swept_by_value_loop.body at run
  dsimp only at run
  split at run
  · obtain ⟨i,_,run⟩ := (bind_eq_ok ..).mp run
    obtain ⟨⟨h1,set1⟩,write,run⟩ := (bind_eq_ok ..).mp run
    obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
    cases Result.ok_injective run
    exact members write
  · cases Result.ok_injective run
    exact same _

private theorem sizePlaces {ctx h set i hv ps}
    (call : add_size_places ctx h set i = ok (hv,ps)) : RangeWrites h hv := by
  unfold add_size_places at call
  obtain ⟨d,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨o,_,call⟩ := (bind_eq_ok ..).mp call
  cases o with
  | none => exact (fail_not_ok call).elim
  | some definition =>
    unfold add_size_places_loop0 at call
    refine placedLoop call ?_
    rintro ⟨heap,set,j⟩ r run
    unfold add_size_places_loop0.body at run
    dsimp only at run
    split at run
    · obtain ⟨⟨h1,set1⟩,write,run⟩ := (bind_eq_ok ..).mp run
      obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
      cases Result.ok_injective run
      unfold add_size_places_loop0_loop0 at write
      refine placedLoop write ?_
      rintro ⟨heap,set,k⟩ r run
      unfold add_size_places_loop0_loop0.body at run
      obtain ⟨table,_,run⟩ := (bind_eq_ok ..).mp run
      dsimp only at run
      split at run
      · obtain ⟨⟨frame,h2⟩,made,run⟩ := (bind_eq_ok ..).mp run
        obtain ⟨row,_,run⟩ := (bind_eq_ok ..).mp run
        obtain ⟨expr,_,run⟩ := (bind_eq_ok ..).mp run
        obtain ⟨⟨_,_⟩,_,run⟩ := (bind_eq_ok ..).mp run
        obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
        cases Result.ok_injective run
        unfold eval.cells.make_frame at made
        exact intern made trivial
      · cases Result.ok_injective run
        exact same _
    · cases Result.ok_injective run
      exact same _

theorem placedValue {ctx h memo set p hv ps}
    (call : add_value_places ctx h memo set p = ok (hv,ps)) : RangeWrites h hv := by
  unfold add_value_places at call
  obtain ⟨o,_,call⟩ := (bind_eq_ok ..).mp call
  cases o with
  | none => cases Result.ok_injective call; exact same _
  | some x =>
    obtain ⟨b,_,call⟩ := (bind_eq_ok ..).mp call
    split at call
    · obtain ⟨⟨qs,u⟩,write,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨places,_,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨scan,_,call⟩ := (bind_eq_ok ..).mp call
      unfold add_value_places_loop1 at call
      refine (swept write).trans (placedLoop call ?_)
      rintro ⟨heap,set,j⟩ r run
      unfold add_value_places_loop1.body at run
      dsimp only at run
      split at run
      · obtain ⟨i,_,run⟩ := (bind_eq_ok ..).mp run
        obtain ⟨⟨h1,set1⟩,made,run⟩ := (bind_eq_ok ..).mp run
        obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
        cases Result.ok_injective run
        exact sizePlaces made
      · cases Result.ok_injective run
        exact same _
    · cases Result.ok_injective call; exact same _

theorem placedElements {h places f op b v n hv ps}
    (call : add_element_places_loop h places f op b v n 0#usize = ok (hv,ps))
    (cap : hv.cells.val.length ≤ 2 ^ 55) : RangeWrites h hv := by
  let fits (x : eval.heap.Heap) := x.cells.val.length ≤ 2 ^ 55 → RangeWrites h x
  unfold add_element_places_loop at call
  suffices done : fits hv from done cap
  refine QueryCanon.loop_ok_inv (fun s => fits s.1) (fun y => fits y.1) ?_ (fun _ => same _) call
  rintro ⟨heap,set,j⟩ pre r run
  unfold add_element_places_loop.body at run
  dsimp only at run
  split at run
  · obtain ⟨⟨t,mid⟩,elt,run⟩ := (bind_eq_ok ..).mp run
    obtain ⟨k,_,run⟩ := (bind_eq_ok ..).mp run
    obtain ⟨⟨frame,last⟩,make,run⟩ := (bind_eq_ok ..).mp run
    obtain ⟨⟨_,_⟩,_,run⟩ := (bind_eq_ok ..).mp run
    cases Result.ok_injective run
    intro bound
    unfold eval.cells.frame_extend at make
    obtain ⟨inst,_,make⟩ := (bind_eq_ok ..).mp make
    obtain ⟨owner,_,make⟩ := (bind_eq_ok ..).mp make
    have suffix := intern make trivial
    have before := suffix.length.trans bound
    have first := element ((elementStores elt).2.2 before)
    exact ((pre (first.length.trans before)).trans first).trans suffix
  · cases Result.ok_injective run
    exact pre

end RangeWrites

theorem placedWritesOfStep {ctx c L} (steps : PlacedStepWrites ctx c L) : PlacedWrites ctx c L := by
  have limits {n : Nat} (cap : n * (bCell / 2) ≤ AddressWidth.w32.roomLimit) :
      n + 3 * 2 ^ 30 + 64 ≤ Usize.max ∧ n ≤ 2 ^ 55 := by
    have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    simp only [AddressWidth.roomLimit,AddressWidth.bits,bCell] at cap
    omega
  refine ⟨?_,steps,?_,?_⟩
  · intro h wf ranges cap
    obtain ⟨ids,_,dims,rows,_⟩ := wf.sized.2.2.2
    exact requestHeapStepWithSlack (limits cap).1
      (chunk_fits (by decide) ids (fun y hy => (ranges y hy).1))
      (chunk_fits (by decide) rows (fun y hy => (ranges y hy).2.1))
      (chunk_fits (by decide) dims (fun y hy => (ranges y hy).2.2))
  · intro h places f op b v n hv result wf ranges call cap
    exact (RangeWrites.placedElements call (limits cap).2).preserve wf
      (by have := (limits cap).1; omega) ranges
  · intro h m places p hv result wf ranges call cap
    exact (RangeWrites.placedValue call).preserve wf (by have := (limits cap).1; omega) ranges

end Lemma.Link.QuerySearch
