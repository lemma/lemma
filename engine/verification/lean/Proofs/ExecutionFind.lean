module
public import Proofs.ExecutionFindLoop

/-! The search inherits the caller's history even when reading the
list itself suspends or propagates a violation. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists Cursor

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {es : List Entry} {memo : outcome.Memo} {place src : outcome.Place}
    {e v n k : Usize} {Φ : Frame} {op le ce : Expr} {step : outcome.Stepped}
    {x : Value} {ts : List Thunk} {limit : Nat}

theorem StrictHost.find_step {a : Usize} (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h)
    (stored : MemoReads ctx.program.exprs.nodes.val h memo es)
    (frame : FrameRep ctx.program.exprs.nodes.val h place.frame.val Φ)
    (src : ExprRep ctx.program.exprs.nodes.val a.val le)
    (code : ExprRep ctx.program.exprs.nodes.val e.val ce)
    (oper : ExprRep ctx.program.exprs.nodes.val place.expr.val op)
    (room : HeapStepRoom h) (small : CellsSmall h)
    (sizes : ∀ q o, Memo.ofEntries es q = some o → o.listLen ≤ limit)
    (plain : steps_lists.step_find ctx h memo place a e k = ok (step,out)) :
    ∃ writes, FindWrites h.cells.val.length limit writes ∧ ∃ next,
      (steps_lists.try_step_find (steps_lists.FindBuffer.Blanket host)
        ctx h memo place ⟨a,e⟩ k state = ok (.Ok step,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps_lists.try_step_find (steps_lists.FindBuffer.Blanket host)
        ctx h memo place ⟨a,e⟩ k state = ok (.Err reason,partialHeap,next) ∧
        HeapExtends h partialHeap ∧ WfHeap ctx.program.exprs.nodes.val partialHeap ∧
        GrowthStop m (prior ++ writes) reason := by
  have valid := wf.2.2.1
  have program := wf.1.1
  unfold steps_lists.step_find steps_lists.try_step_find at plain
  unfold steps_lists.try_step_find
  obtain ⟨⟨answer,dst,u⟩,ordinary,eq⟩ := (bind_eq_ok ..).mp plain
  cases answer with
  | Err => simp [uncurry] at eq
  | Ok _ =>
  cases ok_injective eq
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
    cases ok_injective ordinary
    exact ⟨[],.bodies .none,state,.inl ⟨rfl,by simpa using here,by simpa using paid⟩⟩
  | Pass p o =>
    obtain ⟨rs,reads,next,⟨run,alive,pass⟩ | ⟨reason,run,stop⟩⟩ := b.one_read width here paid p
    · simp only [reads,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
      cases ok_injective ordinary
      exact ⟨_,.bodies (.buffer b.placeSize (Nat.le_add_left _ limit)),next,.inl ⟨by simp [run,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch],alive,pass⟩⟩
    · exact ⟨_,.bodies (.buffer b.placeSize (Nat.le_add_left _ limit)),next,.inr ⟨reason,h,by simp [run,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
        heapExtends_refl _,valid,stop⟩⟩
  | Elements p value n =>
    cases hit : Memo.ofEntries es ⟨Φ,le⟩ with
    | none => rw [hit] at matchRead; exact matchRead.elim
    | some res =>
    cases res with
    | violation => rw [hit] at matchRead; exact matchRead.elim
    | val x =>
    rw [hit] at matchRead
    obtain ⟨pp,rep,ts,list,len,short⟩ := matchRead
    have few := sizes _ _ hit
    rw [Lemma.Machine.listLen_val,list] at few
    change ts.length ≤ limit at few
    exact b.find_loop width here paid env wf space stored frame oper code pp rep list len few ordinary

end Lemma.Ir.Execution
