module
public import Proofs.Machine.BytesRawOperands

/-! The concrete elementwise scan returns before element_reads allocates
its three vectors. Its cursor still follows every successful memo lookup. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists

namespace Lemma.Machine.GlobalBytes

abbrev missingBody (m : eval.outcome.Memo) (p : eval.outcome.Place) (list : ListAt) (e : Usize)
    (z : eval.heap.Heap × Usize) := first_missing_loop.body m p list e z.1 z.2

def MissingScan (h : eval.heap.Heap) (m : eval.outcome.Memo) (p : eval.outcome.Place)
    (list : ListAt) (e : Usize) (q : eval.outcome.Place) (k : Usize) (hv : eval.heap.Heap) :=
  History (missingBody m p list e) (fun z r =>
    z.2.val ≤ list.n.val ∧ match r with
    | .cont y => y.2.val = z.2.val + 1 ∧ ∃ a o, eval.reads.get m a = ok (some o) ∧
        ∃ t h1, eval.cells.element z.1 list.v z.2 = ok (t,h1) ∧
          eval.reads.element_place h1 p.expr p.frame t y.2 e = ok (a,y.1)
    | .done (some (a,i),_) => i = z.2 ∧ eval.reads.get m a = ok none
    | .done (none,_) => z.2 = list.n) (h,0#usize) (some (q,k),hv)

theorem missingScan {h m p list e q k hv}
    (call : first_missing h m p list e 0#usize = ok (some (q,k),hv)) :
    MissingScan h m p list e q k hv := by
  unfold MissingScan
  refine (historyOfCall (fun z : eval.heap.Heap × Usize => z.2.val ≤ list.n.val)
    (fun _ => True) call (by simp) ?_).1
  rintro ⟨heap,i⟩ le r body
  dsimp only [missingBody,first_missing_loop.body] at body
  dsimp only at le
  split at body
  · have lt : i.val < list.n.val := by scalar_tac
    obtain ⟨⟨t,h1⟩,elt,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨a,h2⟩,make,body⟩ := (bind_eq_ok ..).mp body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨o,get,body⟩ := (bind_eq_ok ..).mp body
    have step : j.val = i.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
    cases o with
    | none =>
      simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte] at body
      cases Result.ok_injective body
      exact ⟨⟨le,rfl,get⟩,trivial⟩
    | some o =>
      simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte] at body
      cases Result.ok_injective body
      exact ⟨⟨le,step,a,o,get,t,h1,elt,make⟩,show j.val ≤ list.n.val by omega⟩
  · cases Result.ok_injective body
    exact ⟨⟨le,show i = list.n by scalar_tac⟩,trivial⟩

def ElementNeed (h : eval.heap.Heap) (m : eval.outcome.Memo) (p : eval.outcome.Place)
    (l e : Usize) (q : eval.outcome.Place) (k : Usize) (hv : eval.heap.Heap) :=
  (list_operand h m p.frame l = ok (.Need q,hv) ∧ k = 0#usize) ∨
    ∃ a v n heap, list_operand h m p.frame l = ok (.Elements a v n,heap) ∧
      first_missing heap m p ⟨v,n⟩ e 0#usize = ok (some (q,k),hv) ∧
      MissingScan heap m p ⟨v,n⟩ e q k hv

theorem elementNeed {ctx h m p b kind q k hv}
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
      exact .inr ⟨a,v,n,heap,read,scan,missingScan scan⟩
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
