module
public import Proofs.ExecutionMapItems
public import Proofs.ExecutionStrict
public import Proofs.Machine.Stops

/-! A suspended map has no read vector. A memo hit retains precisely
its operand. Only a value with elements goes on to build a lazy list. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists

inductive MapWrites (bound limit : Nat) : List Event → Prop where
  | none : MapWrites bound limit []
  | read {stride} : stride ≤ 16 → MapWrites bound limit (freshEvents 1 stride)
  | items {stride n writes} : stride ≤ 16 → n ≤ limit →
      Collection (bound + 4 * n) n 8 writes →
      MapWrites bound limit (freshEvents 1 stride ++ writes)

theorem MapWrites.layout {bits bound limit work writes}
    (c : MapWrites bound limit writes) (start : bound ≤ limit) (le : limit ≤ work)
    (cells : (work + 2 * (work + work) + 1) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + work) * 8 < 2 ^ (bits - 1)) :
    Addressable bits writes := by
  have one : ∀ stride ≤ 16, Addressable bits (freshEvents 1 stride) := by
    intro stride small
    simp [freshEvents,Addressable]
    omega
  cases c with
  | none => simp [Addressable]
  | read small => exact one _ small
  | items small few charge =>
    have boundFits := Nat.add_le_add (start.trans le) (Nat.mul_le_mul_left 4 (few.trans le))
    have address := lt_of_le_of_lt (Nat.mul_le_mul_right 96 (Nat.add_le_add_right boundFits 1))
      (show (work + 4 * work + 1) * 96 < 2 ^ (bits - 1) by
        rw [show 4 * work = 2 * (work + work) by omega]; exact cells)
    have len := (few.trans le).trans (Nat.le_add_right work work)
    exact Addressable.append (one _ small) (charge.layout address
      (lt_of_le_of_lt (Nat.mul_le_mul_right 8 (max_le_max le_rfl len)) items))

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {nodes : List ir.program.Node}
    {limit : Nat} {es : List Entry} {memo : outcome.Memo} {place : outcome.Place}
    {a b : Usize} {Φ : Frame} {le be : Expr} {step : outcome.Stepped}

theorem StrictHost.one_read (c : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (p : outcome.Place) :
    ∃ rs : alloc.vec.Vec outcome.Place, steps_lists.try_one_read
      directMap.planpremisesTableBufferSelfPlaceInst p () = ok (.Ok rs,()) ∧ ∃ next,
      (steps_lists.try_one_read (plan.premises.TableBuffer.Blanket outcome.Place host) p state =
        ok (.Ok rs,next) ∧ live next (prior ++ freshEvents 1 c.place.val) ∧
        Passed m (prior ++ freshEvents 1 c.place.val)) ∨
      ∃ reason, steps_lists.try_one_read (plan.premises.TableBuffer.Blanket outcome.Place host) p state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ freshEvents 1 c.place.val) reason := by
  obtain ⟨rs,run,_⟩ := direct_one_read p
  refine ⟨rs,run,?_⟩
  simp only [steps_lists.try_one_read,plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at run
  obtain ⟨next,⟨call,active,pass⟩ | ⟨reason,call,bytes,denied⟩⟩ :=
    CopyTrace.checked_fresh c.places width ⟨here,paid⟩ 1#usize
  all_goals change plan.premises.TableBuffer.Blanket.fresh outcome.Place host state 1#usize = _ at call
  · obtain ⟨v,push,eq⟩ := (bind_eq_ok ..).mp run
    cases ok_injective eq
    exact ⟨next,.inl ⟨by simp [steps_lists.try_one_read,call,uncurry,push,
      core.result.Result.Insts.CoreOpsTry.branch],active,pass⟩⟩
  · refine ⟨next,.inr ⟨reason,?_,?_⟩⟩
    · simp [steps_lists.try_one_read,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

theorem StrictHost.map_step (c : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (valid : WfHeap nodes h) (program : WfExprs nodes) (stored : MemoReads nodes h memo es)
    (frame : FrameRep nodes h place.frame.val Φ) (src : ExprRep nodes a.val le)
    (code : ExprRep nodes b.val be) (oper : ExprRep nodes place.expr.val (.map le be))
    (room : HeapStepRoom h) (small : CellsSmall h)
    (sizes : ∀ q o, Memo.ofEntries es q = some o → o.listLen ≤ limit)
    (ordinary : steps_lists.step_map h memo place a b = ok (step,out)) :
    ∃ writes, MapWrites h.cells.val.length limit writes ∧ ∃ next,
      (steps_lists.try_step_map (steps_lists.MapBuffer.Blanket host) h memo place a b state =
        ok (.Ok step,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps_lists.try_step_map (steps_lists.MapBuffer.Blanket host)
        h memo place a b state = ok (.Err reason,partialHeap,next) ∧
        HeapExtends h partialHeap ∧ WfHeap nodes partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  unfold steps_lists.step_map steps_lists.try_step_map at ordinary
  unfold steps_lists.try_step_map
  have space := ListRoom.of_stepRoom room small
  rcases list_operand_spec h memo es place.frame a Φ le stored valid program frame src space with
    ⟨_,_,_,_,bad⟩ | read
  · simp [bad] at ordinary
  obtain ⟨⟨lr,h1⟩,pick,eq,matchRead⟩ := spec_imp_exists read
  change h1 = h at eq
  subst h1
  simp only [pick,bind_ok,uncurry] at ordinary ⊢
  cases lr with
  | Need p =>
    simp only [uncurry,bind_ok] at ordinary
    cases ok_injective ordinary
    exact ⟨[],.none,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | Pass p o =>
    obtain ⟨rs,reads,next,⟨run,pass⟩ | ⟨reason,run,stop⟩⟩ := c.one_read width here paid p
    · simp only [reads,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
      cases ok_injective ordinary
      exact ⟨_,.read c.placeSize,next,.inl ⟨by simp [run,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],pass⟩⟩
    · exact ⟨_,.read c.placeSize,next,.inr ⟨reason,h,by simp [run,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        heapExtends_refl _,valid,stop⟩⟩
  | Elements p value n =>
    obtain ⟨rs,reads,s1,⟨readRun,alive,pass⟩ | ⟨reason,readRun,stop⟩⟩ := c.one_read width here paid p
    case inr =>
      exact ⟨_,.read c.placeSize,s1,.inr ⟨reason,h,by simp [readRun,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        heapExtends_refl _,valid,stop⟩⟩
    cases hit : Memo.ofEntries es ⟨Φ,le⟩ with
    | none => rw [hit] at matchRead; exact matchRead.elim
    | some res =>
    cases res with
    | violation => rw [hit] at matchRead; exact matchRead.elim
    | val x =>
    rw [hit] at matchRead
    obtain ⟨_,rep,ts,list,len,short⟩ := matchRead
    have few := sizes _ _ hit
    rw [Lemma.Machine.listLen_val,list] at few
    change ts.length ≤ limit at few
    have reserve := space.traversal rep list
    obtain ⟨s2,⟨buffer,alive2,pass2⟩ | ⟨reason,buffer,bytes,denied⟩⟩ :=
      CopyTrace.checked_fresh c.collect.fresh width ⟨alive,pass⟩ n
    all_goals change plan.premises.TableBuffer.Blanket.fresh Usize host s1 n = _ at buffer
    all_goals simp only [readRun,uncurry,bind_ok,buffer,core.result.Result.Insts.CoreOpsTry.branch]
    case inr =>
      refine ⟨_,.items c.placeSize few (.start c.collect.itemSize),s2,
        .inr ⟨reason,h,?_,heapExtends_refl _,valid,?_⟩⟩
      · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      · rw [← List.append_assoc]
        rw [len] at denied
        rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
    rw [len] at alive2 pass2
    obtain ⟨_,direct,h2,thunks,rfl,grew,storedThunks⟩ := spec_imp_exists
      (step_map_loop_spec h place.frame place.expr b value n x ts (.map le be) be Φ
        program (by omega) frame oper code rep list len h (alloc.vec.Vec.new _)
        0#usize (by simp) ((Grew.refl valid).mono (by simp)) (by simp [ids]))
    obtain ⟨_,charge,s3,⟨loopRun,alive3,pass3⟩ | ⟨reason,partialHeap,loopRun,ext,wf,stop⟩⟩ :=
      c.collect.map_items (length := ts.length) (bound := h.cells.val.length + 4 * ts.length)
        (place := place) (i := 0#usize) (items := alloc.vec.Vec.new _)
        width alive2 pass2 program frame oper code rep list len (by omega) le_rfl
        ((Grew.refl valid).mono (by simp)) direct
    all_goals simp only [steps_lists.map_items,loopRun,uncurry,bind_ok]
    case inr =>
      refine ⟨_,.items c.placeSize few (.append (.start c.collect.itemSize) charge),s3,
        .inr ⟨reason,partialHeap,?_,ext,wf,by rwa [← List.append_assoc,← List.append_assoc]⟩⟩
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    have added := grew.2.2.1
    have room2 : h2.cells.val.length + 2 ≤ Usize.max := by omega
    obtain ⟨⟨id,dst⟩,make,_⟩ := spec_imp_exists (value_list_ext h2 thunks _ grew.2.1 room2 storedThunks)
    unfold cells.value_list at make
    simp only [reads,steps_lists.map_items,direct,
      plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
      plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer.list,
      core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,make] at ordinary
    cases ok_injective ordinary
    have total : thunks.deref.len.val = ts.length := by
      simpa [ids,deref_val] using storedThunks.length_eq
    obtain ⟨_,last,next,result⟩ := c.collect.complete (bound := h.cells.val.length + 4 * ts.length)
      width alive3 pass3 room2 added grew.2.1.inv.few.1 total (list_payload thunks.deref) make
    refine ⟨_,.items c.placeSize few (.append (.append (.start c.collect.itemSize) charge) last),next,?_⟩
    rw [← List.append_assoc,← List.append_assoc,← List.append_assoc]
    rcases result with ⟨run,passed⟩ | ⟨reason,run,stop⟩
    · exact .inl ⟨by simp [steps.ListBuffer.Blanket.list,heap.Heap.try_list,run,uncurry],passed⟩
    · exact .inr ⟨reason,h2,by simp [steps.ListBuffer.Blanket.list,heap.Heap.try_list,run,uncurry,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from],
        grew.1,grew.2.1,stop⟩

end Lemma.Ir.Execution
