module
public import Proofs.Query.SearchRangePlaced

/-! Heap writes for the placed evaluator's Boolean junctions and list scans. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes Lemma.eval.steps_lists

namespace Lemma.Link.QuerySearch.RangeWrites

open HeapSpec

variable {h hv : eval.heap.Heap}

theorem elementCall {v k t} (run : eval.cells.element h v k = ok (t,hv)) : RangeWrites h hv := by
  unfold eval.cells.element at run
  obtain ⟨c,_,run⟩ := (bind_eq_ok ..).mp run
  cases c <;> try exact (fail_not_ok run).elim
  · iterate 3 obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
    cases Result.ok_injective run
    exact same _
  iterate 3 obtain ⟨_,_,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨⟨id,mid⟩,make,run⟩ := (bind_eq_ok ..).mp run
  unfold eval.cells.value_inst at make
  change mid.intern (.Ready id) = ok (t,hv) at run
  exact (intern make trivial).trans (intern run trivial)

theorem frameCall {f op t j id} (call : eval.cells.frame_extend h f op t j = ok (id,hv)) :
    RangeWrites h hv := by
  unfold eval.cells.frame_extend at call
  iterate 2 obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
  exact intern call trivial

theorem elementPlaceCall {op f t i e p}
    (call : eval.reads.element_place h op f t i e = ok (p,hv)) : RangeWrites h hv := by
  unfold eval.reads.element_place at call
  obtain ⟨⟨_,_⟩,write,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  exact frameCall write

theorem stopping {m p l body b i r}
    (call : junction_stop h m p l body b i = ok (r,hv)) : RangeWrites h hv := by
  unfold junction_stop junction_stop_loop at call
  refine QueryCanon.loop_ok_inv (fun z => RangeWrites h z.1) (fun y => RangeWrites h y.2)
    ?_ (same _) call
  rintro ⟨heap,k⟩ paid z step
  simp only [junction_stop_loop.body] at step
  split at step
  · obtain ⟨⟨_,_⟩,elt,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨⟨_,_⟩,frame,step⟩ := (bind_eq_ok ..).mp step
    have next := (paid.trans (elementCall elt)).trans (elementPlaceCall frame)
    obtain ⟨o,_,step⟩ := (bind_eq_ok ..).mp step
    cases o with
    | none => cases Result.ok_injective step; exact next
    | some =>
      obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
      split at step <;> cases Result.ok_injective step <;> exact next
  · cases Result.ok_injective step; exact paid

theorem readElements {m p v n e rs}
    (call : element_reads h m p v n e = ok (rs,hv)) : RangeWrites h hv := by
  unfold element_reads at call
  obtain ⟨⟨_,_,_,_⟩,loopRun,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  unfold element_reads_loop at loopRun
  refine QueryCanon.loop_ok_inv (fun z => RangeWrites h z.1) (fun y => RangeWrites h y.1)
    ?_ (same _) loopRun
  rintro ⟨heap,ts,ps,os,k⟩ paid z step
  simp only [element_reads_loop.body] at step
  split at step
  · obtain ⟨⟨_,_⟩,elt,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨⟨_,_⟩,frame,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨o,_,step⟩ := (bind_eq_ok ..).mp step
    cases o with
    | none => exact (fail_not_ok step).elim
    | some =>
      iterate 3 obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
      cases Result.ok_injective step
      exact (paid.trans (elementCall elt)).trans (elementPlaceCall frame)
  · cases Result.ok_injective step; exact paid

theorem sourceCall {ctx f req id} (call : eval.outcomes.source ctx h f req = ok (id,hv))
    (fit : ∀ rd, eval.heap.req_draft req = ok rd →
      ∀ n ∈ reqDraftIdLens rd, n * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  unfold eval.outcomes.source at call
  obtain ⟨⟨_,_⟩,get,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨rd,draft,call⟩ := (bind_eq_ok ..).mp call
  unfold eval.outcomes.subject at get
  iterate 6 obtain ⟨_,_,get⟩ := (bind_eq_ok ..).mp get
  exact (intern get trivial).trans (intern call (fit rd draft))

theorem violationCall {ids o} (write : eval.outcomes.violation_of h ids = ok (o,hv))
    (small : CellsSmall hv) (limit : hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  unfold eval.outcomes.violation_of at write
  obtain ⟨_,_,write⟩ := (bind_eq_ok ..).mp write
  split at write
  · cases Result.ok_injective write; exact same _
  obtain ⟨⟨_,_⟩,put,write⟩ := (bind_eq_ok ..).mp write
  cases Result.ok_injective write
  exact violationDraft put small limit

theorem raiseAll {ctx f reqs o} (call : eval.outcomes.raise_all ctx h f reqs = ok (o,hv))
    (fit : ∀ req ∈ reqs.val, ∀ rd, eval.heap.req_draft req = ok rd →
      ∀ n ∈ reqDraftIdLens rd, n * idBytes ≤ AddressWidth.w32.roomLimit)
    (small : CellsSmall hv) (limit : hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  unfold eval.outcomes.raise_all at call
  obtain ⟨⟨_,_⟩,build,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
  refine trans ?_ (violationCall call small limit)
  unfold eval.outcomes.raise_all_loop at build
  refine QueryCanon.loop_ok_inv (fun z => RangeWrites h z.1) (fun y => RangeWrites h y.1)
    ?_ (same _) build
  rintro ⟨heap,ids,i⟩ paid z step
  simp only [eval.outcomes.raise_all_loop.body] at step
  split at step
  · obtain ⟨req,idx,step⟩ := (bind_eq_ok ..).mp step
    rw [kr_copy_req,bind_ok] at step
    obtain ⟨⟨_,_⟩,make,step⟩ := (bind_eq_ok ..).mp step
    iterate 2 obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
    cases Result.ok_injective step
    exact paid.trans (sourceCall make (fit req (List.mem_of_getElem? (QueryCanon.slice_index_eq_ok idx))))
  · cases Result.ok_injective step; exact paid

theorem junction {b os o} (call : eval.outcomes.junction h b os = ok (o,hv))
    (small : CellsSmall hv) (limit : hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  unfold eval.outcomes.junction at call
  obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
  split at call
  · obtain ⟨⟨_,_⟩,write,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    unfold eval.cells.value_bool at write
    exact intern write trivial
  obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
  split at call
  · obtain ⟨⟨_,_⟩,write,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    unfold eval.cells.value_bool at write
    exact intern write trivial
  obtain ⟨⟨out,_⟩,write,call⟩ := (bind_eq_ok ..).mp call
  cases out with
  | none => exact (fail_not_ok call).elim
  | some =>
    cases Result.ok_injective call
    unfold eval.outcomes.combined at write
    obtain ⟨_,_,write⟩ := (bind_eq_ok ..).mp write
    exact violationCall write small limit

theorem junctionAt {m p b es i s} (call : eval.steps.junction_at h m p b es i = ok (s,hv))
    (small : CellsSmall hv) (limit : hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  unfold eval.steps.junction_at at call
  obtain ⟨out,_,call⟩ := (bind_eq_ok ..).mp call
  rcases out with _ | ⟨_,_⟩
  · unfold eval.steps.step_junction at call
    obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨r,_,call⟩ := (bind_eq_ok ..).mp call
    cases r with
    | Err => cases Result.ok_injective call; exact same _
    | Ok val =>
      rcases val with ⟨_,_⟩
      obtain ⟨⟨_,_⟩,write,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      exact junction write small limit
  · cases Result.ok_injective call; exact same _

theorem quantifier {m p body b i s} (call : step_quantifier h m p body b i = ok (s,hv))
    (small : CellsSmall hv) (limit : hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  unfold step_quantifier at call
  obtain ⟨⟨read,heap⟩,get,call⟩ := (bind_eq_ok ..).mp call
  have eq := (list_operand_heap get).1
  subst heap
  cases read with
  | Need => cases Result.ok_injective call; exact same _
  | Pass =>
    obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact same _
  | Elements =>
    obtain ⟨⟨out,_⟩,scan,call⟩ := (bind_eq_ok ..).mp call
    cases out with
    | Err val =>
      rcases val with ⟨_,_⟩
      cases Result.ok_injective call
      exact stopping scan
    | Ok =>
      obtain ⟨⟨⟨_,_,_⟩,_⟩,items,call⟩ := (bind_eq_ok ..).mp call
      iterate 2 obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨_,_⟩,write,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      exact ((stopping scan).trans (readElements items)).trans (junction write small limit)

end Lemma.Link.QuerySearch.RangeWrites
