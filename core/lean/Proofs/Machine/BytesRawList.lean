module
public import Proofs.Machine.BytesStoreRun
public import Proofs.Machine.BytesRawOperands

/-! The concrete elementwise scan returns before element_reads allocates
its three vectors. Its cursor still follows every successful memo lookup. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists

namespace Lemma.Machine.GlobalBytes

abbrev missingBody (m : eval.outcome.Memo) (p : eval.outcome.Place) (list : ListAt) (e : Usize)
    (z : eval.heap.Heap × Usize) := first_missing_loop.body m p list e z.1 z.2

def ElementAt (h : eval.heap.Heap) (p : eval.outcome.Place) (v e i j t : Usize)
    (q : eval.outcome.Place) (hv : eval.heap.Heap) :=
  ∃ h1, ElementWrites h v i t h1 ∧ i + 1#usize = ok j ∧
    eval.reads.element_place h1 p.expr p.frame t j e = ok (q,hv) ∧
    FrameWrite h1 p.frame p.expr t j q.frame hv ∧ q.expr = e

theorem elementAt {h h1 hv v e i j t q} {p : eval.outcome.Place}
    (elt : eval.cells.element h v i = ok (t,h1)) (inc : i + 1#usize = ok j)
    (make : eval.reads.element_place h1 p.expr p.frame t j e = ok (q,hv)) :
    StoreRun h hv (ElementAt h p v e i j t q hv) := by
  have run := make
  unfold eval.reads.element_place at run
  obtain ⟨⟨f,last⟩,frame,run⟩ := (bind_eq_ok ..).mp run
  cases Result.ok_injective run
  exact (elementWrites elt).join (frameWrite frame) fun a b => ⟨h1,a,inc,make,b,rfl⟩

def MissingScan (h : eval.heap.Heap) (m : eval.outcome.Memo) (p : eval.outcome.Place)
    (list : ListAt) (e : Usize) (out : Option (eval.outcome.Place × Usize)) (hv : eval.heap.Heap) :=
  History (missingBody m p list e) (fun z r =>
    z.2.val ≤ list.n.val ∧ match r with
    | .cont y => y.2.val = z.2.val + 1 ∧ ∃ a o, eval.reads.get m a = ok (some o) ∧
        ∃ t, ElementAt z.1 p list.v e z.2 y.2 t a y.1
    | .done (some (a,i),heap) => i = z.2 ∧ eval.reads.get m a = ok none ∧
        ∃ j t, ElementAt z.1 p list.v e z.2 j t a heap
    | .done (none,heap) => z.2 = list.n ∧ heap = z.1) (h,0#usize) (out,hv)

theorem missingScan {h m p list e out hv nodes} (wf : WfHeap nodes h)
    (word : Usize.max = 2^64-1) (bytes : HeapBytes hv)
    (call : first_missing h m p list e 0#usize = ok (out,hv)) :
    MissingScan h m p list e out hv := by
  unfold MissingScan
  refine StoreRun.paid ?_ wf word bytes
  refine (StoreRun.history Prod.fst Prod.snd
    (fun z : eval.heap.Heap × Usize => z.2.val ≤ list.n.val)
    (fun _ => True) call (by simp) ?_).1
  rintro ⟨heap,i⟩ le r body
  dsimp only [missingBody,first_missing_loop.body] at body
  dsimp only at le
  split at body
  · have lt : i.val < list.n.val := by scalar_tac
    obtain ⟨⟨t,h1⟩,elt,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨a,h2⟩,make,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨o,get,body⟩ := (bind_eq_ok ..).mp body
    have step : j.val = i.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
    have writes := elementAt (p := p) elt inc make
    cases o with
    | none =>
      simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte] at body
      cases Result.ok_injective body
      exact ⟨writes.map fun work => ⟨le,rfl,get,j,t,work⟩,trivial⟩
    | some o =>
      simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte] at body
      cases Result.ok_injective body
      exact ⟨writes.map fun work => ⟨le,step,a,o,get,t,work⟩,show j.val ≤ list.n.val by omega⟩
  cases Result.ok_injective body
  exact ⟨.same ⟨le,show i = list.n by scalar_tac,rfl⟩,trivial⟩

theorem listSize {h v n} (small : CellsSmall h) (call : eval.cells.list_len h v = ok (some n)) :
    n.val ≤ 2^30 := by
  unfold eval.cells.list_len at call
  obtain ⟨c,idx,call⟩ := (bind_eq_ok ..).mp call
  have cap := small c (List.mem_of_getElem? (QueryCanon.vec_index_eq_ok idx))
  cases c <;> cases Result.ok_injective call
  · exact cap
  · exact cap.1

theorem operandSize {h m f l a v n heap} (small : CellsSmall h)
    (read : list_operand h m f l = ok (.Elements a v n,heap)) : n.val ≤ 2^30 ∧ heap = h := by
  unfold list_operand at read
  obtain ⟨o,-,read⟩ := (bind_eq_ok ..).mp read
  cases o with
  | none => cases Result.ok_injective read
  | some o =>
    cases o with
    | Violation => cases Result.ok_injective read
    | Val =>
      obtain ⟨len,get,read⟩ := (bind_eq_ok ..).mp read
      cases len with
      | none => simp at read
      | some => cases Result.ok_injective read; exact ⟨listSize small get,rfl⟩

def ElementNeed (h : eval.heap.Heap) (m : eval.outcome.Memo) (p : eval.outcome.Place)
    (l e : Usize) (q : eval.outcome.Place) (k : Usize) (hv : eval.heap.Heap) :=
  (list_operand h m p.frame l = ok (.Need q,hv) ∧ k = 0#usize) ∨
    ∃ a v n heap, list_operand h m p.frame l = ok (.Elements a v n,heap) ∧
      first_missing heap m p ⟨v,n⟩ e 0#usize = ok (some (q,k),hv) ∧
      MissingScan heap m p ⟨v,n⟩ e (some (q,k)) hv

theorem elementNeed {ctx h m p b kind q k hv nodes} (wf : WfHeap nodes h)
    (small : CellsSmall h) (word : Usize.max = 2^64-1) (bytes : HeapBytes hv)
    (call : step_elementwise ctx h m p b kind 0#usize = ok (.Need q k,hv)) :
    ElementNeed h m p b.l b.expr q k hv := by
  unfold step_elementwise at call
  obtain ⟨⟨lr,heap⟩,read,call⟩ := (bind_eq_ok ..).mp call
  simp only [Std.uncurry_apply_pair] at call
  cases lr with
  | Need a => cases Result.ok_injective call; exact .inl ⟨read,rfl⟩
  | Pass a o =>
    obtain ⟨v,-,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
  | Elements a v n =>
    obtain ⟨⟨opt,h2⟩,scan,call⟩ := (bind_eq_ok ..).mp call
    simp only [Std.uncurry_apply_pair] at call
    cases opt with
    | some pair =>
      obtain ⟨x,i⟩ := pair
      cases Result.ok_injective call
      have same := (operandSize small read).2
      subst heap
      exact .inr ⟨a,v,n,h,read,scan,missingScan wf word bytes scan⟩
    | none =>
      obtain ⟨⟨⟨ts,es,os⟩,h3⟩,-,call⟩ := (bind_eq_ok ..).mp call
      simp only [Std.uncurry_apply_pair] at call
      obtain ⟨rs,-,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨ys,-,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨strict,h4⟩,-,call⟩ := (bind_eq_ok ..).mp call
      simp only [Std.uncurry_apply_pair] at call
      cases strict with
      | Violation => cases Result.ok_injective call
      | Values =>
        cases kind <;> first
          | (obtain ⟨u,-,call⟩ := (bind_eq_ok ..).mp call
             obtain ⟨⟨w,h5⟩,-,call⟩ := (bind_eq_ok ..).mp call
             cases Result.ok_injective call)
          | (obtain ⟨⟨o,h5⟩,-,call⟩ := (bind_eq_ok ..).mp call
             cases o <;> first | exact (fail_not_ok call).elim | cases Result.ok_injective call)

theorem mapNeed {h m p l e q k hv} (call : step_map h m p l e = ok (.Need q k,hv)) :
    list_operand h m p.frame l = ok (.Need q,hv) ∧ k = 0#usize := by
  unfold step_map at call
  obtain ⟨⟨lr,heap⟩,read,call⟩ := (bind_eq_ok ..).mp call
  simp only [Std.uncurry_apply_pair] at call
  cases lr with
  | Need a => cases Result.ok_injective call; exact ⟨read,rfl⟩
  | Pass a o =>
    obtain ⟨v,-,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
  | Elements a v n =>
    obtain ⟨⟨h2,ts⟩,-,call⟩ := (bind_eq_ok ..).mp call
    simp only [Std.uncurry_apply_pair] at call
    obtain ⟨rs,-,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨i,h3⟩,-,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call

end Lemma.Machine.GlobalBytes
