module
public import Proofs.Heap.Bind
public import Generated.Funs

/-! The machine may omit the read vector only when the caller consumes
the outcome alone. Suspensions still identify the same place and cursor. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec

namespace Lemma.Machine

open eval.outcome

private def withoutReads : Stepped → Stepped
  | .Done _ o => .Done (alloc.vec.Vec.new _) o
  | .Need p i => .Need p i

private theorem name_without_reads {ctx h m p l s h'}
    (call : eval.steps.step_name ctx h m p l true = ok (s,h')) :
    eval.steps.step_name ctx h m p l false = ok (withoutReads s,h') := by
  unfold eval.steps.step_name at *
  obtain ⟨⟨_,_⟩,ha,call⟩ := (bind_eq_ok ..).mp call
  simp only [ha,bind_ok,uncurry] at call ⊢
  obtain ⟨⟨q,hq⟩,eq,call⟩ := (bind_eq_ok ..).mp call
  simp only [eq,bind_ok]
  change (do let s ← eval.reads.pass_with_reads m q false; ok (s,hq)) = _
  simp only [eval.reads.pass_with_reads, ite_true, Bool.false_eq_true, ite_false] at call ⊢
  obtain ⟨r,hr,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨o,ho,hr⟩ := (bind_eq_ok ..).mp hr
  rw [ho,bind_ok]
  cases o with
  | none => cases Result.ok_injective hr; cases Result.ok_injective call; exact bind_ok ..
  | some o =>
    obtain ⟨v,_,hr⟩ := (bind_eq_ok ..).mp hr
    cases Result.ok_injective hr; cases Result.ok_injective call; exact bind_ok ..

abbrev directChoices := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place

theorem choice_direct {h m p d bs keep s}
    (call : eval.steps.step_choose h m p d bs keep = ok s) :
    eval.steps.try_choose_loop directChoices h m p d bs keep () (alloc.vec.Vec.new _) bs.len =
      ok (.Ok s,()) := by
  unfold eval.steps.step_choose eval.steps.try_choose at call
  obtain ⟨⟨r,t⟩,run,call⟩ := (bind_eq_ok ..).mp call
  cases r with
  | Err => exact (fail_not_ok call).elim
  | Ok => cases Result.ok_injective call; exact run

private theorem choice_without_reads {h m p d bs v i s}
    (call : eval.steps.try_choose_loop directChoices h m p d bs true () v i = ok (.Ok s,())) :
    eval.steps.try_choose_loop directChoices h m p d bs false () (alloc.vec.Vec.new _) i =
      ok (.Ok (withoutReads s),()) := by
  unfold eval.steps.try_choose_loop at call ⊢
  rw [loop.eq_1] at call ⊢
  dsimp only at call ⊢
  rw [eval.steps.try_choose_loop.body] at call ⊢
  simp only [ite_true, Bool.false_eq_true, ite_false,directChoices,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at call ⊢
  obtain ⟨r,body,rest⟩ := (bind_eq_ok ..).mp call
  split at body
  · rename_i pos
    rw [ite_eq_left pos]
    obtain ⟨j,sub,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨b,pick,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨o,get,body⟩ := (bind_eq_ok ..).mp body
    rw [sub,bind_ok,pick,bind_ok,get,bind_ok]
    cases o with
    | none => cases Result.ok_injective body; cases Result.ok_injective rest; simp only [bind_ok,withoutReads]
    | some o =>
      obtain ⟨w,_,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨yes,hy,body⟩ := (bind_eq_ok ..).mp body
      simp only [bind_ok,hy]
      split at body
      · rename_i hit
        rw [ite_eq_left hit]
        obtain ⟨val,hv,body⟩ := (bind_eq_ok ..).mp body
        rw [hv,bind_ok]
        cases val with
        | none => cases Result.ok_injective body; cases Result.ok_injective rest; simp only [bind_ok,withoutReads]
        | some val =>
          obtain ⟨u,_,body⟩ := (bind_eq_ok ..).mp body
          cases Result.ok_injective body; cases Result.ok_injective rest; simp only [bind_ok,withoutReads]
      · rename_i miss
        rw [ite_eq_right miss]
        obtain ⟨no,hn,body⟩ := (bind_eq_ok ..).mp body
        rw [hn,bind_ok]
        split at body
        · rename_i cont
          rw [ite_eq_left cont,bind_ok]
          cases Result.ok_injective body
          exact choice_without_reads (v := w) (i := j) rest
        · rename_i stop
          rw [ite_eq_right stop]
          cases o with
          | Val => exact (fail_not_ok body).elim
          | Violation => cases Result.ok_injective body; cases Result.ok_injective rest; simp only [bind_ok,withoutReads]
  · rename_i stop
    rw [ite_eq_right stop]
    obtain ⟨o,get,body⟩ := (bind_eq_ok ..).mp body
    rw [get,bind_ok]
    cases o with
    | none => cases Result.ok_injective body; cases Result.ok_injective rest; simp only [bind_ok,withoutReads]
    | some o =>
      obtain ⟨u,_,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body; cases Result.ok_injective rest; simp only [bind_ok,withoutReads]
termination_by i.val
decreasing_by
  have := UScalar.sub_equiv i 1#usize
  rw [sub] at this
  simp at this
  scalar_tac

private theorem inputs_without_reads {m frame es r}
    : eval.steps.prim_inputs m frame es true = ok r →
    match r with
    | .Err p => eval.steps.prim_inputs m frame es false = ok (.Err p)
    | .Ok (_,args) => ∃ v, eval.steps.prim_inputs m frame es false = ok (.Ok (v,args)) := by
  intro call
  unfold eval.steps.prim_inputs at call ⊢
  simp only [ite_true, Bool.false_eq_true, ite_false] at call ⊢
  split at call
  · rename_i two
    simp only [two, ite_true]
    obtain ⟨i,hi,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨a,ha,call⟩ := (bind_eq_ok ..).mp call
    rw [hi,bind_ok,ha,bind_ok]
    cases a with
    | none => cases Result.ok_injective call; rfl
    | some a =>
      obtain ⟨j,hj,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨b,hb,call⟩ := (bind_eq_ok ..).mp call
      simp only [hj,bind_ok,hb]
      cases b with
      | none => cases Result.ok_injective call; rfl
      | some b =>
        obtain ⟨v,_,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        exact ⟨_,rfl⟩
  · rename_i other
    simp only [other,ite_false,call]
    cases r with
    | Err => rfl
    | Ok pair => exact ⟨pair.1,rfl⟩

private def Corresponds (s : Stepped) (h : eval.heap.Heap)
    (run : Result (Stepped × eval.heap.Heap)) : Prop :=
  match s with
  | .Need p i => run = ok (.Need p i,h)
  | .Done _ o => ∃ v, run = ok (.Done v o,h)

private theorem unchanged {s h run} (call : run = ok (s,h)) : Corresponds s h run := by
  cases s with
  | Need => exact call
  | Done => exact ⟨_,call⟩

private theorem prim_without_reads {ctx h m p op es s h'}
    (call : eval.steps.step_prim ctx h m p op es true = ok (s,h')) :
    Corresponds s h' (eval.steps.step_prim ctx h m p op es false) := by
  unfold eval.steps.step_prim at call ⊢
  obtain ⟨r,hr,call⟩ := (bind_eq_ok ..).mp call
  have he := inputs_without_reads hr
  cases r with
  | Err q =>
    simp only at he
    rw [he,bind_ok]
    exact unchanged call
  | Ok args =>
    obtain ⟨v,x⟩ := args
    obtain ⟨w,hw⟩ := he
    simp only [hw,bind_ok]
    obtain ⟨⟨heap,out⟩,exec,call⟩ := (bind_eq_ok ..).mp call
    cases out with
    | none => exact (fail_not_ok call).elim
    | some o =>
      cases Result.ok_injective call
      exact ⟨w,(bind_eq_ok ..).mpr ⟨(h',some o),exec,rfl⟩⟩

private theorem step_without_reads {ctx h m p k s h'}
    (call : eval.steps.step ctx h m p k = ok (s,h')) :
    Corresponds s h' (eval.steps.step_with_reads ctx h m p k false) := by
  unfold eval.steps.step eval.steps.step_with_reads at call
  unfold eval.steps.step_with_reads
  obtain ⟨node,index,call⟩ := (bind_eq_ok ..).mp call
  rw [index,bind_ok]
  cases node <;> try exact unchanged call
  case Name =>
    have eq := name_without_reads call
    cases s with
    | Need => exact eq
    | Done => exact ⟨_,eq⟩
  case IsVeto =>
    simp only [eval.reads.pass_with_reads, ite_true, Bool.false_eq_true, ite_false] at call ⊢
    obtain ⟨step,hs,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨o,ho,hs⟩ := (bind_eq_ok ..).mp hs
    rw [ho,bind_ok]
    cases o with
    | none =>
      cases Result.ok_injective hs
      cases Result.ok_injective call
      exact bind_ok ..
    | some o =>
      obtain ⟨v,_,hs⟩ := (bind_eq_ok ..).mp hs
      cases Result.ok_injective hs
      simp only [bind_ok] at call ⊢
      obtain ⟨status,hstatus,call⟩ := (bind_eq_ok ..).mp call
      rw [hstatus,bind_ok]
      cases status with
      | none => cases Result.ok_injective call; exact ⟨_,rfl⟩
      | some b =>
        obtain ⟨⟨i,h1⟩,hi,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        exact ⟨_,(bind_eq_ok ..).mpr ⟨_,hi,rfl⟩⟩
  case Prim => exact prim_without_reads call
  case Choose =>
    obtain ⟨r,hr,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    have eq := choice_without_reads (choice_direct hr)
    unfold eval.steps.step_choose eval.steps.try_choose
    dsimp only
    rw [eq]
    cases s <;> simp [Corresponds,uncurry,withoutReads]

theorem step_kept_outcome {ctx h m p k rs o h'} (keep : Bool)
    (call : eval.steps.step ctx h m p k = ok (.Done rs o,h')) :
    ∃ v, eval.steps.step_with_reads ctx h m p k keep = ok (.Done v o,h') ∧
      (keep = true → v = rs) := by
  cases keep with
  | true => exact ⟨rs,call,fun _ => rfl⟩
  | false =>
    obtain ⟨v,hv⟩ := step_without_reads call
    exact ⟨v,hv,by simp⟩

theorem step_kept_need {ctx h m p k q j h'} (keep : Bool)
    (call : eval.steps.step ctx h m p k = ok (.Need q j,h')) :
    eval.steps.step_with_reads ctx h m p k keep = ok (.Need q j,h') := by
  cases keep with
  | true => exact call
  | false => exact step_without_reads call

end Lemma.Machine
