module
public import Proofs.F1.StepPrim
public import Proofs.Machine.BytesOrderInputs
public import Proofs.Machine.BytesStrictWrites
public import Proofs.Machine.BytesRawGiven
public import Proofs.Machine.BytesRawChoose
public import Proofs.Machine.BytesRawUnit
public import Proofs.Machine.BytesRawList
public import Proofs.Machine.BytesApplication
public import Proofs.Machine.BytesListPair
public import Proofs.Machine.BytesElementReads

/-! Concrete operand builders used by search. The site bound is taken
from the actual expression, independently of the size of the memo or the
distinct reads retained by the abstract operator. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists

namespace Lemma.Machine.GlobalBytes

def RawMember (ctx : eval.context.Ctx) (h : eval.heap.Heap) (i l : Usize) (hv : eval.heap.Heap) :=
  ∃ d member mp, eval.cells.instance_definition h i = ok d ∧ ctx.member d l = ok (some member) ∧
    eval.cells.member_place h i l member.expr = ok (mp,hv) ∧ MemberPlaceWrite h i l member.expr mp hv

def RawWork (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (p : eval.outcome.Place) (s : eval.outcome.Stepped) (hv : eval.heap.Heap) : Prop :=
  eval.steps.step ctx h m p 0#usize = ok (s,hv) ∧ OrderReads h ∧
  ∃ n, ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧ (nodeParts n).length ≤ 2^28 ∧
  match n with
  | .Number q => ∃ v, math.rationals.Rational.Insts.CoreCloneClone.clone q = ok q ∧ ClonePath q ∧
      NumberCall h q v hv ∧ s = .Done (alloc.vec.Vec.new _) (.Val v)
  | .Boolean b => ∃ v, DraftCall h (.Bool b) v hv ∧ s = .Done (alloc.vec.Vec.new _) (.Val v)
  | .Text t => ∃ v, DraftCall h (.Text t.deref) v hv ∧ s = .Done (alloc.vec.Vec.new _) (.Val v)
  | .List es _ => LiteralList h p es.deref s hv
  | .Apply f n args => ApplicationRaw h p f n args.deref s hv
  | .Unit fs => UnitRaw ctx h m p fs.deref s hv
  | .Choose d bs _ => ChooseRaw h m p d bs.deref s
  | .Prim op es => RawOperands h m p.frame es.deref ∧ ValueFinish h m p.frame es.deref
      (fun ps vs => ∃ o, PrimitivePath ctx h p.frame op vs.deref o hv ∧ s = .Done ps o)
  | .Violate goal es _ => RawOperands h m p.frame es.deref ∧ ValueFinish h m p.frame es.deref
      (fun ps vs => ∃ o, RaisePath ctx h p.frame (.Stated goal vs) o hv ∧ s = .Done ps o)
  | .Lower a => FixedRaw h m p.frame (eval.copies.one_id a) [a] ∧
      ∀ v, eval.copies.one_id a = ok v → ValueFinish h m p.frame v.deref
        (fun ps vs => ∃ o, eval.lists.end_out h false vs.deref = ok (some o) ∧ hv = h ∧ s = .Done ps o)
  | .Upper a => FixedRaw h m p.frame (eval.copies.one_id a) [a] ∧
      ∀ v, eval.copies.one_id a = ok v → ValueFinish h m p.frame v.deref
        (fun ps vs => ∃ o, eval.lists.end_out h true vs.deref = ok (some o) ∧ hv = h ∧ s = .Done ps o)
  | .Append a b => FixedRaw h m p.frame (eval.copies.two_ids a b) [a,b] ∧
      ∀ v, eval.copies.two_ids a b = ok v → ValueFinish h m p.frame v.deref
        (fun ps vs => ∃ o, ListAppendPath h vs.deref o hv ∧ s = .Done ps o)
  | .Top a b => FixedRaw h m p.frame (eval.copies.two_ids a b) [a,b] ∧
      ∀ v, eval.copies.two_ids a b = ok v → ValueFinish h m p.frame v.deref
        (fun ps vs => ∃ o, TopPath ctx h p.frame vs.deref o hv ∧ s = .Done ps o)
  | .Range a b => FixedRaw h m p.frame (eval.copies.two_ids a b) [a,b] ∧
      ∀ v, eval.copies.two_ids a b = ok v → ValueFinish h m p.frame v.deref
        (fun ps vs => ∃ o, eval.lists.range_out h vs.deref = ok (some o,hv) ∧
          RangeOrder h vs.deref hv ∧ s = .Done ps o)
  | .Member a b => FixedRaw h m p.frame (eval.copies.two_ids a b) [a,b] ∧
      ∀ v, eval.copies.two_ids a b = ok v → ValueFinish h m p.frame v.deref
        (fun ps vs => ∃ o, MemberWrite h vs.deref o hv ∧ s = .Done ps o)
  | .Lookup t ks => LookupRaw ctx h m p t ks.deref s hv
  | .First l => EndWrites ctx h m p l true hv ∧ ∀ q k, s = .Need q k → EndNeed h m p l true q k hv
  | .Last l => EndWrites ctx h m p l false hv ∧ ∀ q k, s = .Need q k → EndNeed h m p l false q k hv
  | .Map l e => MapRaw h m p l e s hv
  | .Filter l e => ElementRawWork ctx h m p l e .Filter s hv
  | .Sort l e dir => ElementRawWork ctx h m p l e
      (.Sort (match dir with | .Asc => false | .Desc => true)) s hv
  | .Sum l e ty => ElementRawWork ctx h m p l e (.Sum ty) s hv
  | .Product l e => ElementRawWork ctx h m p l e .Product s hv
  | .And .. | .Or .. | .Any .. | .All .. | .Find .. | .Unique .. | .Index .. => False
  | .Given l fb => GivenRaw ctx h m p l fb (s,hv)
  | .SelfInstance => ∃ inst id, eval.cells.frame_instance h p.frame = ok inst ∧
      DraftCall h (.Inst inst) id hv ∧ s = .Done (alloc.vec.Vec.new _) (.Val id)
  | .SizeOf measure unit => SizeWrites ctx h m p measure unit hv
  | .Name l => ∃ i, eval.cells.frame_instance h p.frame = ok i ∧ RawMember ctx h i l hv
  | .Project e l _ _ => ∃ x, eval.reads.get m { p with expr := e } = ok x ∧
      match x with
      | some (.Val v) => ∃ i, eval.cells.instance_of_value h v = ok (some i) ∧ RawMember ctx h i l hv
      | _ => hv = h
  | .Binder .. => True

set_option maxHeartbeats 1500000 in
theorem rawWork {ctx h m p s hv} (site : QueryAStep.RawSite ctx p) (dims : DimensionEnv ctx)
    {nodes} (nodeEq : ctx.program.exprs.nodes.val = nodes) (room : HeapStepRoom h)
    (wf : WfHeap nodes h) (small : CellsSmall h)
    (budget : 96 * h.cells.val.length ≤ 2^61)
    (valid : WfHeap nodes hv) (bytes : HeapBytes hv) (bound : hv.cells.val.length ≤ 2^56)
    (call : eval.steps.step ctx h m p 0#usize = ok (s,hv))
    (ready : ∀ n, ctx.program.exprs.nodes.val[p.expr.val]? = some n →
      QueryAStep.VisitInput ctx p h m n) : RawWork ctx h m p s hv := by
  have limit : h.cells.val.length ≤ visitCells := by unfold visitCells; omega
  subst nodes
  refine ⟨call,orderReads wf small,?_⟩
  have store : DoneStorage s hv := fun _ _ _ => bytes
  have spare := Replay.wf_room valid
  have space : h.cells.val.length + 2 ≤ Usize.max := by have := room.slack; omega
  have run := call
  unfold eval.steps.step eval.steps.step_with_reads at call
  obtain ⟨n,index,call⟩ := (bind_eq_ok ..).mp call
  have slot := QueryCanon.vec_index_eq_ok index
  have size := site n slot
  refine ⟨n,slot,size,?_⟩
  have input := ready n slot
  cases n with
  | Number q =>
    simp only [rational_clone_eq,bind_ok] at call
    obtain ⟨⟨v,h1⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨v,rational_clone_eq _,clonePath (rationalRoom input),numberCall input (store _ _ rfl) put,rfl⟩
  | Boolean b | Text b =>
    obtain ⟨⟨v,h1⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨v,draftCall put (storePrefix (heapExtends_refl _) (store _ _ rfl)),rfl⟩
  | List es ty => exact literalList spare wf (by simpa [nodeParts,ids] using size) store call
  | Apply f n args =>
    obtain ⟨we,Φ,nl,ars,frame,label,rep⟩ := input
    exact applicationRaw wf we room spare limit (by simpa [nodeParts] using size) frame label
      (by simpa using rep) store call
  | Unit fs => exact unitRaw dims (by simpa [nodeParts] using size) wf limit (fun _ _ _ => ⟨valid,bound,bytes⟩) call
  | Choose d bs ty =>
    obtain ⟨y,choose,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    have le : bs.val.length ≤ (bs.val.flatMap fun b => [b.condition.val,b.value.val]).length := by
      induction bs.val with
      | nil => simp
      | cons b tail ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]; omega
    simp only [nodeParts,List.length_cons] at size
    exact chooseRaw (by simpa using (show bs.val.length ≤ 2^28 by omega)) choose
  | Prim op es =>
    obtain ⟨ps,make,-⟩ := spec_imp_exists (f1_places_of p.frame es.deref)
    rw [f1_prim_exec ctx h m p op es slot ps make] at run
    unfold F1Phase at run
    obtain ⟨g,get,call⟩ := (bind_eq_ok ..).mp run
    simp only [nodeParts,ids,List.length_map] at size
    have cap : es.deref.val.length ≤ 2^30 := by simpa using (show es.val.length ≤ 2^30 by omega)
    refine ⟨rawOperands space wf small limit cap make get ?_,valueFinish cap make get ?_⟩
    · rintro os rfl
      obtain ⟨t,test,-⟩ := (bind_eq_ok ..).mp call
      exact ⟨t,test⟩
    rintro os vs rfl test count
    simp only [test,bind_ok,Std.uncurry_apply_pair] at call
    obtain ⟨⟨out,hv'⟩,put,call⟩ := (bind_eq_ok ..).mp call
    obtain _ | o := out
    · exact (fail_not_ok call).elim
    cases Result.ok_injective call
    exact ⟨o,primitivePath wf small (by simpa using count) valid bytes bound put,rfl⟩
  | Violate op es _ =>
    obtain ⟨ps,make,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨g,get,call⟩ := (bind_eq_ok ..).mp call
    simp only [nodeParts,ids,List.length_map] at size
    have cap : es.deref.val.length ≤ 2^30 := by simpa using (show es.val.length ≤ 2^30 by omega)
    refine ⟨rawOperands space wf small limit cap make get ?_,valueFinish cap make get ?_⟩
    · rintro os rfl
      obtain ⟨t,test,-⟩ := (bind_eq_ok ..).mp call
      exact ⟨t,test⟩
    rintro os vs rfl test count
    simp only [test,bind_ok,Std.uncurry_apply_pair] at call
    obtain ⟨⟨out,hv'⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨out,raisePath wf (by omega) bytes (Replay.wf_room valid) (by intro t eq; cases eq) put,rfl⟩
  | Lower a | Upper a =>
    obtain ⟨v,make,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨u,put,one⟩ := spec_imp_exists (s1_one_id a)
    cases Result.ok_injective (make.symm.trans put)
    obtain ⟨ps,places,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨g,get,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨⟨v,make,one,rawRoom (by simp [one]) (by decide),
      rawOperands space wf small limit (by simp [one]) places get ?_⟩,?_⟩
    · rintro os rfl
      obtain ⟨t,test,-⟩ := (bind_eq_ok ..).mp call
      exact ⟨t,test⟩
    intro w mk
    cases Result.ok_injective (make.symm.trans mk)
    refine valueFinish (by simp [one]) places get ?_
    rintro os vs rfl test count
    simp only [test,bind_ok,Std.uncurry_apply_pair] at call
    obtain ⟨out,finish,call⟩ := (bind_eq_ok ..).mp call
    obtain _ | o := out
    · exact (fail_not_ok call).elim
    cases Result.ok_injective call
    exact ⟨o,finish,rfl,rfl⟩
  | Range a b | Member a b | Append a b | Top a b =>
    simp only [step_list_operator,index,bind_ok] at call
    obtain ⟨v,make,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨u,put,two⟩ := spec_imp_exists (s1_two_ids a b)
    cases Result.ok_injective (make.symm.trans put)
    obtain ⟨ps,places,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨g,get,call⟩ := (bind_eq_ok ..).mp call
    have fixed : FixedRaw h m p.frame (eval.copies.two_ids a b) [a,b] := by
      refine ⟨v,make,two,rawRoom (by simp [two]) (by decide),rawOperands space wf small limit (by simp [two]) places get ?_⟩
      rintro os rfl
      obtain ⟨t,test,-⟩ := (bind_eq_ok ..).mp call
      exact ⟨t,test⟩
    refine ⟨fixed,?_⟩
    intro w mk
    cases Result.ok_injective (make.symm.trans mk)
    refine valueFinish (by simp [two]) places get ?_
    rintro os vs rfl test count
    simp only [test,bind_ok,Std.uncurry_apply_pair] at call
    obtain ⟨⟨out,hv'⟩,put,call⟩ := (bind_eq_ok ..).mp call
    obtain _ | o := out
    · exact (fail_not_ok call).elim
    cases Result.ok_injective call
    first
    | exact ⟨o,put,rangeOrder wf small bytes put,rfl⟩
    | exact ⟨o,memberWrite wf small bytes put,rfl⟩
    | exact ⟨o,listAppendPath wf spare small bytes put,rfl⟩
    | exact ⟨o,topPath wf small limit valid bytes put,rfl⟩
  | Lookup t ks =>
    simp only [step_list_operator,index,bind_ok] at call
    exact lookupRaw space wf small limit (by simpa [nodeParts,ids] using size) (fun _ _ _ => ⟨valid,bound,bytes⟩) call
  | First l | Last l =>
    simp only [step_list_operator,index,bind_ok] at call
    refine ⟨endWrites wf small limit valid bytes call,?_⟩
    rintro q k rfl
    exact endNeed call
  | Map l e =>
    simp only [step_list_operator,index,bind_ok] at call
    exact mapRaw spare wf small store call
  | Filter l e | Sum l e _ | Product l e =>
    simp only [step_list_operator,index,bind_ok] at call
    exact elementRawWork spare limit (inputsOf (input room) slot) bytes call
  | «Sort» l e dir =>
    cases dir <;> simp only [step_list_operator,index,bind_ok] at call <;>
      exact elementRawWork spare limit (inputsOf (input room) slot _) bytes call
  | Given u fb =>
    exact givenRaw (input room) budget (Replay.wf_room valid) store call
  | And | Or | Any | All | Find | Unique | Index => exact False.elim input
  | SelfInstance =>
    obtain ⟨inst,read,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨id,last⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨inst,id,read,draftCall put (storePrefix (heapExtends_refl _) bytes),rfl⟩
  | SizeOf => exact sizeWrites wf limit valid bytes call
  | Name l =>
    obtain ⟨i,inst,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨d,defn,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨(⟨⟩|⟨member⟩),mem,call⟩ := (bind_eq_ok ..).mp call
    · simp at call
    obtain ⟨⟨mp,h1⟩,make,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨s',-,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨i,inst,d,member,mp,defn,mem,make,(memberStore make).finish wf spare bytes⟩
  | Project e l _ _ =>
    obtain ⟨x,read,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨x,read,?_⟩
    rcases x with _ | (v | o)
    · cases Result.ok_injective call; rfl
    · obtain ⟨(⟨⟩|⟨i⟩),inst,call⟩ := (bind_eq_ok ..).mp call
      · simp at call
      obtain ⟨d,defn,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨(⟨⟩|⟨member⟩),mem,call⟩ := (bind_eq_ok ..).mp call
      · simp at call
      obtain ⟨⟨mp,h1⟩,make,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨x,-,call⟩ := (bind_eq_ok ..).mp call
      have paid : h1 = hv → RawMember ctx h i l hv := by
        rintro rfl
        exact ⟨d,member,mp,defn,mem,make,(memberStore make).finish wf spare bytes⟩
      refine ⟨i,inst,paid ?_⟩
      cases x with
      | none => cases Result.ok_injective call; rfl
      | some =>
        obtain ⟨z,-,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        rfl
    · obtain ⟨z,-,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      rfl
  | Binder => trivial

end Lemma.Machine.GlobalBytes
