module
public import Proofs.Machine.BytesRawGiven
public import Proofs.Machine.BytesRawChoose
public import Proofs.Machine.BytesRawUnit
public import Proofs.Machine.BytesRawList
public import Proofs.Query.SearchLaunch

/-! Concrete operand builders used by search. The site bound is taken
from the actual expression, independently of the size of the memo or the
distinct reads retained by the abstract operator. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists

namespace Lemma.Machine.GlobalBytes

def RawWork (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (p : eval.outcome.Place) (s : eval.outcome.Stepped) (hv : eval.heap.Heap) : Prop :=
  ∃ n, ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧ (nodeParts n).length ≤ 2^28 ∧
  match n with
  | .Unit fs => UnitRaw ctx h m p fs.deref s
  | .Choose d bs _ => ChooseRaw h m p d bs.deref s
  | .Prim _ es | .Violate _ es _ => RawOperands m p.frame es.deref
  | .Lower a | .Upper a => FixedRaw m p.frame (eval.copies.one_id a) [a]
  | .Range a b | .Member a b | .Append a b | .Top a b =>
    FixedRaw m p.frame (eval.copies.two_ids a b) [a,b]
  | .Lookup t ks => LookupRaw m p t ks.deref
  | .First l => ∀ q k, s = .Need q k → EndNeed h m p l true q k hv
  | .Last l => ∀ q k, s = .Need q k → EndNeed h m p l false q k hv
  | .Map l _ => ∀ q k, s = .Need q k → list_operand h m p.frame l = ok (.Need q,hv) ∧ k = 0#usize
  | .Filter l e | .Sort l e _ | .Sum l e _ | .Product l e =>
    ∀ q k, s = .Need q k → ElementNeed h m p l e q k hv
  | .Given l fb => GivenRaw ctx h m p l fb (s,hv)
  | _ => eval.steps.step ctx h m p 0#usize = ok (s,hv)

set_option maxHeartbeats 600000 in
theorem rawWork {ctx h m p s hv} (site : QueryAStep.RawSite ctx p) (dims : DimensionEnv ctx)
    (call : eval.steps.step ctx h m p 0#usize = ok (s,hv))
    (ready : ∀ u fb, ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given u fb) →
      QueryAStep.GivenReady ctx p h m u) : RawWork ctx h m p s hv := by
  have original := call
  unfold eval.steps.step at call
  obtain ⟨n,index,call⟩ := (bind_eq_ok ..).mp call
  have slot := QueryCanon.vec_index_eq_ok index
  have size := site n slot
  refine ⟨n,slot,size,?_⟩
  cases n with
  | Unit fs => exact unitRaw dims (by simpa [nodeParts] using size) call
  | Choose d bs ty =>
    obtain ⟨y,choose,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    have le : bs.val.length ≤ (bs.val.flatMap fun b => [b.condition.val,b.value.val]).length := by
      induction bs.val with
      | nil => simp
      | cons b tail ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]; omega
    simp only [nodeParts,List.length_cons] at size
    exact chooseRaw (by simpa using (show bs.val.length ≤ 2^28 by omega)) choose
  | Prim op es | Violate op es _ =>
    obtain ⟨ps,make,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨g,get,-⟩ := (bind_eq_ok ..).mp call
    simp only [nodeParts,ids,List.length_map] at size
    exact rawOperands (by simpa using (show es.val.length ≤ 2^30 by omega)) make get
  | Lower a | Upper a =>
    obtain ⟨v,make,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨u,put,one⟩ := spec_imp_exists (s1_one_id a)
    cases Result.ok_injective (make.symm.trans put)
    obtain ⟨ps,places,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨g,get,-⟩ := (bind_eq_ok ..).mp call
    exact ⟨v,make,one,rawRoom (by simp [one]) (by decide),rawOperands (by simp [one]) places get⟩
  | Range a b | Member a b | Append a b | Top a b =>
    simp only [step_list_operator,index,bind_ok] at call
    obtain ⟨v,make,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨u,put,two⟩ := spec_imp_exists (s1_two_ids a b)
    cases Result.ok_injective (make.symm.trans put)
    obtain ⟨ps,places,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨g,get,-⟩ := (bind_eq_ok ..).mp call
    exact ⟨v,make,two,rawRoom (by simp [two]) (by decide),rawOperands (by simp [two]) places get⟩
  | Lookup t ks =>
    simp only [step_list_operator,index,bind_ok] at call
    exact lookupRaw (by simpa [nodeParts,ids] using size) call
  | First l | Last l =>
    simp only [step_list_operator,index,bind_ok] at call
    rintro q k rfl
    exact endNeed call
  | Map l e =>
    simp only [step_list_operator,index,bind_ok] at call
    rintro q k rfl
    exact mapNeed call
  | Filter l e | Sum l e _ | Product l e =>
    simp only [step_list_operator,index,bind_ok] at call
    rintro q k rfl
    exact elementNeed call
  | «Sort» l e dir =>
    simp only [step_list_operator,index,bind_ok] at call
    obtain ⟨desc,-,call⟩ := (bind_eq_ok ..).mp call
    rintro q k rfl
    exact elementNeed call
  | Given u fb => exact givenRaw (ready u fb slot) call
  | _ => exact original

end Lemma.Machine.GlobalBytes
