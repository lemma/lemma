module
public import Proofs.Query.SearchRangeJunction

/-! A find scan can suspend after any frame extension. Its final read pass
reconstructs those frames, and an empty match raises a single source. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes Lemma.eval.steps_lists

namespace Lemma.Link.QuerySearch.RangeWrites

open HeapSpec

variable {h hv : eval.heap.Heap}

theorem emptyMatch {ctx f o}
    (call : eval.outcomes.raise ctx h f (.Match (alloc.vec.Vec.new _)) = ok (o,hv)) :
    RangeWrites h hv := by
  unfold eval.outcomes.raise at call
  obtain ⟨⟨src,_⟩,make,call⟩ := (bind_eq_ok ..).mp call
  simp only [Std.uncurry_apply_pair,lift,bind_ok] at call
  obtain ⟨⟨_,_⟩,put,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  refine (sourceCall make ?_).trans (intern put ?_)
  · intro rd eq
    cases Result.ok_injective eq
    simp [reqDraftIdLens]
  · simp [DraftRanges, Array.to_slice, Array.make, idBytes, AddressWidth.roomLimit, AddressWidth.bits]

theorem findReads {p l v n e rs}
    (call : find_reads h p l v n e = ok (rs,hv)) : RangeWrites h hv := by
  unfold find_reads at call
  obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
  unfold find_reads_loop at call
  refine QueryCanon.loop_ok_inv (fun z => RangeWrites h z.1) (fun y => RangeWrites h y.2)
    ?_ (same _) call
  rintro ⟨heap,reads,k⟩ paid z step
  simp only [find_reads_loop.body] at step
  split at step
  · obtain ⟨⟨_,_⟩,elt,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨⟨_,_⟩,frame,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
    cases Result.ok_injective step
    exact (paid.trans (elementCall elt)).trans (frameCall frame)
  · cases Result.ok_injective step; exact paid

theorem findLoop {stop p a t r m i j e place v n k s}
    (call : step_find_loop0 stop p a t r h m i j e place v n k = ok (s,hv)) :
    RangeWrites h hv := by
  unfold step_find_loop0 at call
  refine QueryCanon.loop_ok_inv (fun z => RangeWrites h z.2.1) (fun y => RangeWrites h y.2)
    ?_ (same _) call
  rintro ⟨tag,heap,pos⟩ paid z step
  simp only [step_find_loop0.body] at step
  cases tag with
  | Found =>
    obtain ⟨⟨_,_⟩,elt,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨o,_,step⟩ := (bind_eq_ok ..).mp step
    cases o with
    | Need => cases Result.ok_injective step; exact paid.trans (elementCall elt)
    | Got =>
      obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
      obtain ⟨⟨_,_⟩,reads,step⟩ := (bind_eq_ok ..).mp step
      obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
      cases Result.ok_injective step
      exact (paid.trans (elementCall elt)).trans (findReads reads)
  | NoValue =>
    obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨⟨_,_⟩,reads,step⟩ := (bind_eq_ok ..).mp step
    cases Result.ok_injective step
    exact paid.trans (findReads reads)
  | Nothing =>
    dsimp only at step
    split at step
    · obtain ⟨⟨_,_⟩,elt,step⟩ := (bind_eq_ok ..).mp step
      obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
      obtain ⟨⟨_,_⟩,frame,step⟩ := (bind_eq_ok ..).mp step
      have next := (paid.trans (elementCall elt)).trans (frameCall frame)
      obtain ⟨o,_,step⟩ := (bind_eq_ok ..).mp step
      cases o with
      | none => cases Result.ok_injective step; exact next
      | some =>
        iterate 2 obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
        cases Result.ok_injective step
        exact next
    · obtain ⟨⟨_,_⟩,reads,step⟩ := (bind_eq_ok ..).mp step
      obtain ⟨⟨_,_⟩,write,step⟩ := (bind_eq_ok ..).mp step
      cases Result.ok_injective step
      exact (paid.trans (findReads reads)).trans (emptyMatch write)

theorem find {ctx m p l e i s} (call : step_find ctx h m p l e i = ok (s,hv)) :
    RangeWrites h hv := by
  unfold step_find at call
  obtain ⟨⟨read,heap⟩,get,call⟩ := (bind_eq_ok ..).mp call
  have eq := (list_operand_heap get).1
  subst heap
  cases read with
  | Need => cases Result.ok_injective call; exact same _
  | Pass =>
    obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact same _
  | Elements => exact findLoop call

end Lemma.Link.QuerySearch.RangeWrites
