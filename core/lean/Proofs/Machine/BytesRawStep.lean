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

def ValueFinish (h : eval.heap.Heap) (m : eval.outcome.Memo) (frame : Usize) (es : Slice Usize)
    (P : alloc.vec.Vec eval.outcome.Place → alloc.vec.Vec Usize → Prop) :=
  ∀ ps os vs h1, eval.reads.places_of frame es = ok ps → eval.reads.gather m ps.deref = ok (.Got os) →
    eval.outcomes.strict h os.deref = ok (.Values vs,h1) → P ps vs

theorem valueFinish {h m frame es ps g P}
    (size : (es : Slice Usize).val.length ≤ 2^30)
    (make : eval.reads.places_of frame es = ok ps) (get : eval.reads.gather m ps.deref = ok g)
    (finish : ∀ os vs, g = .Got os → eval.outcomes.strict h os.deref = ok (.Values vs,h) →
      vs.val.length ≤ 2^30 → P ps vs) : ValueFinish h m frame es P := by
  intro ps' os vs h1 make' get' test
  cases Result.ok_injective (make.symm.trans make')
  cases Result.ok_injective (get.symm.trans get')
  have same := s1_strict_values_heap test
  subst h1
  have count : ps.val.length = es.val.length := by simpa using (rawPlaces size make).2.1
  have len : os.val.length = ps.val.length := by
    simpa using (rawGatherPath (by simpa [count] using size) get).2.1
  have ids : vs.val.length = os.val.length := by
    simpa using (valuePath (by simpa [len,count] using size) test).2.1
  exact finish os vs rfl test (by omega)

def RawWork (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (p : eval.outcome.Place) (s : eval.outcome.Stepped) (hv : eval.heap.Heap) : Prop :=
  ∃ n, ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧ (nodeParts n).length ≤ 2^28 ∧
  match n with
  | .Unit fs => UnitRaw ctx h m p fs.deref s
  | .Choose d bs _ => ChooseRaw h m p d bs.deref s
  | .Prim op es => RawOperands h m p.frame es.deref ∧ ValueFinish h m p.frame es.deref
      (fun ps vs => ∃ o, PrimitivePath ctx h p.frame op vs.deref o hv ∧ s = .Done ps o)
  | .Violate goal es _ => RawOperands h m p.frame es.deref ∧ ValueFinish h m p.frame es.deref
      (fun ps vs => ∃ o, RaisePath ctx h p.frame (.Stated goal vs) o hv ∧ s = .Done ps o)
  | .Lower a | .Upper a => FixedRaw h m p.frame (eval.copies.one_id a) [a]
  | .Range a b | .Member a b | .Append a b | .Top a b =>
    FixedRaw h m p.frame (eval.copies.two_ids a b) [a,b]
  | .Lookup t ks => LookupRaw h m p t ks.deref
  | .First l => ∀ q k, s = .Need q k → EndNeed h m p l true q k hv
  | .Last l => ∀ q k, s = .Need q k → EndNeed h m p l false q k hv
  | .Map l _ => ∀ q k, s = .Need q k → list_operand h m p.frame l = ok (.Need q,hv) ∧ k = 0#usize
  | .Filter l e | .Sort l e _ | .Sum l e _ | .Product l e =>
    ∀ q k, s = .Need q k → ElementNeed h m p l e q k hv
  | .Given l fb => GivenRaw ctx h m p l fb (s,hv)
  | _ => eval.steps.step ctx h m p 0#usize = ok (s,hv)

set_option maxHeartbeats 600000 in
theorem rawWork {ctx h m p s hv} (site : QueryAStep.RawSite ctx p) (dims : DimensionEnv ctx)
    {nodes} (word : Usize.max = 2^64-1) (wf : WfHeap nodes h) (small : CellsSmall h)
    (budget : 96 * h.cells.val.length ≤ 2^61)
    (post : ∀ v o, s = eval.outcome.Stepped.Done v o → WfHeap nodes hv ∧ hv.cells.val.length ≤ 2^56 ∧ HeapBytes hv)
    (call : eval.steps.step ctx h m p 0#usize = ok (s,hv))
    (ready : ∀ u fb, ctx.program.exprs.nodes.val[p.expr.val]? = some (.Given u fb) →
      QueryAStep.GivenReady ctx p h m u) : RawWork ctx h m p s hv := by
  have limit : h.cells.val.length ≤ visitCells := by unfold visitCells; omega
  have original := call
  unfold eval.steps.step at call
  obtain ⟨n,index,call⟩ := (bind_eq_ok ..).mp call
  have slot := QueryCanon.vec_index_eq_ok index
  have size := site n slot
  refine ⟨n,slot,size,?_⟩
  cases n with
  | Unit fs => exact unitRaw dims (by simpa [nodeParts] using size) word wf post call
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
    obtain ⟨g,get,call⟩ := (bind_eq_ok ..).mp call
    simp only [nodeParts,ids,List.length_map] at size
    have cap : es.deref.val.length ≤ 2^30 := by simpa using (show es.val.length ≤ 2^30 by omega)
    refine ⟨rawOperands word wf small limit cap make get ?_,valueFinish cap make get ?_⟩
    · rintro os rfl
      obtain ⟨t,test,-⟩ := (bind_eq_ok ..).mp call
      exact ⟨t,test⟩
    rintro os vs rfl test count
    simp only [test,bind_ok,Std.uncurry_apply_pair] at call
    obtain ⟨⟨out,hv'⟩,put,call⟩ := (bind_eq_ok ..).mp call
    first
    | cases Result.ok_injective call
      obtain ⟨wf',-,bytes⟩ := post _ _ rfl
      exact ⟨out,raisePath wf (by omega) bytes (Replay.wf_room wf') (by intro t eq; cases eq) put,rfl⟩
    | cases out with
      | none => simp at call
      | some o =>
        cases Result.ok_injective call
        obtain ⟨wf',cap',bytes⟩ := post _ _ rfl
        exact ⟨o,primitivePath word wf small (by simpa using count) wf' bytes cap' put,rfl⟩
  | Lower a | Upper a =>
    obtain ⟨v,make,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨u,put,one⟩ := spec_imp_exists (s1_one_id a)
    cases Result.ok_injective (make.symm.trans put)
    obtain ⟨ps,places,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨g,get,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨v,make,one,rawRoom (by simp [one]) (by decide),rawOperands word wf small limit (by simp [one]) places get ?_⟩
    rintro os rfl
    obtain ⟨t,test,-⟩ := (bind_eq_ok ..).mp call
    exact ⟨t,test⟩
  | Range a b | Member a b | Append a b | Top a b =>
    simp only [step_list_operator,index,bind_ok] at call
    obtain ⟨v,make,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨u,put,two⟩ := spec_imp_exists (s1_two_ids a b)
    cases Result.ok_injective (make.symm.trans put)
    obtain ⟨ps,places,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨g,get,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨v,make,two,rawRoom (by simp [two]) (by decide),rawOperands word wf small limit (by simp [two]) places get ?_⟩
    rintro os rfl
    obtain ⟨t,test,-⟩ := (bind_eq_ok ..).mp call
    exact ⟨t,test⟩
  | Lookup t ks =>
    simp only [step_list_operator,index,bind_ok] at call
    exact lookupRaw word wf small limit (by simpa [nodeParts,ids] using size) call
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
  | Given u fb => exact givenRaw (ready u fb slot) budget call
  | _ => exact original

end Lemma.Machine.GlobalBytes
