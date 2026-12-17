module
public import Proofs.Machine.BytesBuilders

/-! The writes after a successful strict read, and the empty and nonempty
branches of first and last. The value slice is the one returned by strict. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.steps_lists Lemma.eval.lists Lemma.eval.orders

namespace Lemma.Machine.GlobalBytes

def MemberWrite (h : eval.heap.Heap) (vs : Slice Usize) (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  member_out h vs = ok (some o,hv) ∧ ∃ x v lo hi a b holds id,
    vs.index_usize 0#usize = ok x ∧ vs.index_usize 1#usize = ok v ∧
    h.cells.val[v.val]? = some (.Range lo hi) ∧ op_cmp h lo x = ok (some a) ∧
    ProbeOrder h lo x (some a) ∧ op_cmp h x hi = ok (some b) ∧ ProbeOrder h x hi (some b) ∧
    DraftCall h (.Bool holds) id hv ∧ o = .Val id

theorem memberWrite {h vs o hv nodes} (wf : WfHeap nodes h) (small : CellsSmall h) (bytes : HeapBytes hv)
    (call : member_out h vs = ok (some o,hv)) : MemberWrite h vs o hv := by
  refine ⟨call,?_⟩
  dsimp only [member_out] at call
  split at call
  · cases Result.ok_injective call
  obtain ⟨v,right,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨c,get,call⟩ := (bind_eq_ok ..).mp call
  cases c <;> simp only [bind_ok] at call <;> try cases Result.ok_injective call
  obtain ⟨x,left,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨a,low,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨b,high,call⟩ := (bind_eq_ok ..).mp call
  obtain _ | a := a
  · cases Result.ok_injective call
  obtain _ | b := b
  · cases Result.ok_injective call
  obtain ⟨greater,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨holds,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨id,last⟩,put,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  exact ⟨x,v,_,_,a,b,holds,id,left,right,QueryCanon.vec_index_eq_ok get,low,probeOrder wf (matchReads wf small) low,
    high,probeOrder wf (matchReads wf small) high,draftCall put (storePrefix (heapExtends_refl _) bytes),rfl⟩

def EndWrites (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (p : eval.outcome.Place) (l : Usize) (first : Bool) (hv : eval.heap.Heap) :=
  ∀ a v n heap, list_operand h m p.frame l = ok (.Elements a v n,heap) →
    if n = 0#usize then ∃ o, RaisePath ctx h p.frame .ListNotEmpty o hv
    else ∃ i t, (if first then i = 0#usize else n - 1#usize = ok i) ∧ ElementWrites h v i t hv

theorem endWrites {ctx h m p l first s hv nodes} (wf : WfHeap nodes h) (small : CellsSmall h)
    (limit : h.cells.val.length ≤ visitCells) (valid : WfHeap nodes hv) (bytes : HeapBytes hv)
    (call : step_end ctx h m p l first = ok (s,hv)) : EndWrites ctx h m p l first hv := by
  intro a v n heap read
  have same := (operandSize small read).2
  subst heap
  simp only [step_end,read,bind_ok,Std.uncurry_apply_pair] at call
  obtain ⟨reads,-,call⟩ := (bind_eq_ok ..).mp call
  split at call
  · rename_i empty
    rw [ite_eq_left empty]
    obtain ⟨⟨o,h1⟩,raise,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨o,raisePath wf (limit.trans (by decide)) bytes (Replay.wf_room valid)
      (by intro ty eq; cases eq) raise⟩
  rename_i nonempty
  rw [ite_eq_right nonempty]
  split at call
  · rename_i yes
    obtain ⟨⟨t,h1⟩,elt,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨forced,-,call⟩ := (bind_eq_ok ..).mp call
    cases forced
    case' Got => obtain ⟨tail,-,call⟩ := (bind_eq_ok ..).mp call
    all_goals
      cases Result.ok_injective call
      exact ⟨0#usize,t,by simp [yes],(elementWrites elt).finish wf (Replay.wf_room valid) bytes⟩
  rename_i no
  obtain ⟨i,sub,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨t,h1⟩,elt,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨forced,-,call⟩ := (bind_eq_ok ..).mp call
  cases forced
  case' Got => obtain ⟨tail,-,call⟩ := (bind_eq_ok ..).mp call
  all_goals
    cases Result.ok_injective call
    exact ⟨i,t,by simpa [no] using sub,(elementWrites elt).finish wf (Replay.wf_room valid) bytes⟩

def ScaleLimit (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f v : Usize)
    (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  ∃ ids, eval.copies.one_id v = ok ids ∧ ids.val = [v] ∧
    RaisePath ctx h f (.PrecisionEnough .Gt ids) o hv

def SizeWrites (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (p : eval.outcome.Place) (measure unit : Usize) (hv : eval.heap.Heap) :=
  (∃ e, eval.reads.get m {p with expr := e} = ok none ∧ hv = h) ∨
    ∃ e operand o, eval.reads.get m {p with expr := e} = ok (some operand) ∧
      eval.units.size_out ctx h p.frame measure unit operand = ok (some o,hv) ∧
      match operand with
      | .Violation _ => hv = h ∧ o = operand
      | .Val v =>
        (∃ id d, h.cells.val[v.val]? = some (.Pair id d) ∧ ScaleLimit ctx h p.frame v o hv) ∨
        (∃ id d a, h.cells.val[v.val]? = some (.Radical id d) ∧ QuadraticRead h id a ∧
          (ScaleLimit ctx h p.frame v o hv ∨ (hv = h ∧ o = operand) ∨
            RaisePath ctx h p.frame (.ExactScalePositive measure unit v) o hv)) ∨
        ∃ q, SizeRead h v q ∧
          ((hv = h ∧ o = operand) ∨ RaisePath ctx h p.frame (.ScalePositive measure unit q) o hv)

theorem sizeWrites {ctx h m p measure unit s hv nodes} (wf : WfHeap nodes h)
    (limit : h.cells.val.length ≤ visitCells) (valid : WfHeap nodes hv) (bytes : HeapBytes hv)
    (call : eval.steps.step_size_of ctx h m p measure unit = ok (s,hv)) :
    SizeWrites ctx h m p measure unit hv := by
  unfold eval.steps.step_size_of at call
  iterate 4 obtain ⟨x,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨opt,-,call⟩ := (bind_eq_ok ..).mp call
  obtain _ | e := opt
  · exact (fail_not_ok call).elim
  obtain ⟨oe,get,call⟩ := (bind_eq_ok ..).mp call
  obtain _ | operand := oe
  · cases Result.ok_injective call; exact .inl ⟨e,get,rfl⟩
  obtain ⟨⟨out,h1⟩,run,call⟩ := (bind_eq_ok ..).mp call
  obtain _ | o := out
  · exact (fail_not_ok call).elim
  obtain ⟨reads,-,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  refine .inr ⟨e,operand,o,get,run,?_⟩
  cases operand with
  | Violation => cases Result.ok_injective run; exact ⟨rfl,rfl⟩
  | Val v =>
    have read := run
    obtain ⟨cell,index,rest⟩ := (bind_eq_ok ..).mp read
    have pos := QueryCanon.vec_index_eq_ok index
    by_cases pair : ∃ id d, cell = .Pair id d
    · obtain ⟨id,d,rfl⟩ := pair
      obtain ⟨ids,one,rest⟩ := (bind_eq_ok ..).mp rest
      obtain ⟨⟨y,h2⟩,raise,rest⟩ := (bind_eq_ok ..).mp rest
      cases Result.ok_injective rest
      have shape := spec_at (s1_one_id v) one
      exact .inl ⟨id,d,pos,ids,one,shape,raisePath wf (limit.trans (by decide)) bytes
        (Replay.wf_room valid) (by intro ty eq; cases eq) raise⟩
    right
    by_cases rad : ∃ id d, cell = .Radical id d
    · obtain ⟨id,d,rfl⟩ := rad
      obtain ⟨a,get,rest⟩ := (bind_eq_ok ..).mp rest
      refine .inl ⟨id,d,a,pos,quadraticRead wf get,?_⟩
      iterate 3 obtain ⟨x,-,rest⟩ := (bind_eq_ok ..).mp rest
      obtain ⟨positive,-,rest⟩ := (bind_eq_ok ..).mp rest
      obtain _ | b := positive
      · obtain ⟨ids,one,rest⟩ := (bind_eq_ok ..).mp rest
        obtain ⟨⟨y,h2⟩,raise,rest⟩ := (bind_eq_ok ..).mp rest
        cases Result.ok_injective rest
        have shape := spec_at (s1_one_id v) one
        exact .inl ⟨ids,one,shape,raisePath wf (limit.trans (by decide)) bytes
          (Replay.wf_room valid) (by intro ty eq; cases eq) raise⟩
      right
      cases b
      · obtain ⟨⟨y,h2⟩,raise,rest⟩ := (bind_eq_ok ..).mp rest
        cases Result.ok_injective rest
        exact .inr (raisePath wf (limit.trans (by decide)) bytes (Replay.wf_room valid)
          (by intro ty eq; cases eq) raise)
      cases Result.ok_injective rest
      exact .inl ⟨rfl,rfl⟩
    right
    rw [F1.rationalCheck_eq pos (by simpa using rad) (by simpa using pair)] at run
    unfold F1.rationalCheck at run
    obtain ⟨val,num,run⟩ := (bind_eq_ok ..).mp run
    obtain _ | q := val
    · cases Result.ok_injective run
    refine ⟨q,sizeRead (heapExtends_refl _) wf num,?_⟩
    obtain ⟨zero,-,run⟩ := (bind_eq_ok ..).mp run
    split at run
    case isFalse =>
      obtain ⟨negative,-,run⟩ := (bind_eq_ok ..).mp run
      split at run
      case isFalse => cases Result.ok_injective run; exact .inl ⟨rfl,rfl⟩
      obtain ⟨⟨y,h2⟩,raise,run⟩ := (bind_eq_ok ..).mp run
      cases Result.ok_injective run
      exact .inr (raisePath wf (limit.trans (by decide)) bytes (Replay.wf_room valid)
        (by intro ty eq; cases eq) raise)
    obtain ⟨⟨y,h2⟩,raise,run⟩ := (bind_eq_ok ..).mp run
    cases Result.ok_injective run
    exact .inr (raisePath wf (limit.trans (by decide)) bytes (Replay.wf_room valid)
      (by intro ty eq; cases eq) raise)

end Lemma.Machine.GlobalBytes
