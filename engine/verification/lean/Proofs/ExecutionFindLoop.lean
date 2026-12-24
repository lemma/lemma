module
public import Proofs.ExecutionFindExit

/-! Each row consults its predicate at the current cursor. Only the
first absent place may extend the heap, even when resuming later. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lists Cursor

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {es : List Entry} {memo : outcome.Memo} {place src : outcome.Place}
    {e v n k : Usize} {Φ : Frame} {op le ce : Expr} {step : outcome.Stepped}
    {x : Value} {ts : List Thunk} {limit : Nat}

theorem StrictHost.find_loop {state : M} {prior : List Event} {k : Usize} (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : CtxRep ctx h c) (wf : WfCtx ctx h) (room : ListRoom h)
    (stored : MemoReads ctx.program.exprs.nodes.val h memo es)
    (frame : FrameRep ctx.program.exprs.nodes.val h place.frame.val Φ)
    (oper : ExprRep ctx.program.exprs.nodes.val place.expr.val op)
    (code : ExprRep ctx.program.exprs.nodes.val e.val ce)
    (source : PlaceRep ctx.program.exprs.nodes.val h src ⟨Φ,le⟩)
    (hx : ValueRep ctx.program.exprs.nodes.val h v.val x)
    (hts : x.asList? = some ts) (len : n.val = ts.length)
    (small : ts.length ≤ limit)
    (ordinary : steps_lists.try_step_find_loop directFind .Nothing ctx.program ctx.annotations
        ctx.tables ctx.request h memo place.frame place.expr e () src v n k = ok (.Ok step,out,())) :
    ∃ writes, FindWrites h.cells.val.length limit writes ∧ ∃ next,
      (steps_lists.try_step_find_loop (steps_lists.FindBuffer.Blanket host) .Nothing ctx.program
        ctx.annotations ctx.tables ctx.request h memo place.frame place.expr e state src v n k =
        ok (.Ok step,out,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialHeap, steps_lists.try_step_find_loop (steps_lists.FindBuffer.Blanket host)
        .Nothing ctx.program ctx.annotations ctx.tables ctx.request h memo place.frame place.expr e state
        src v n k = ok (.Err reason,partialHeap,next) ∧ HeapExtends h partialHeap ∧
        WfHeap ctx.program.exprs.nodes.val partialHeap ∧ GrowthStop m (prior ++ writes) reason := by
  have valid := wf.2.2.1
  have program := wf.1.1
  by_cases lt : k < n
  case neg =>
    exact b.find_exit width here paid env wf room stored frame oper code source hx
      hts len small (.exhausted lt) ordinary
  have inside : k.val < ts.length := by scalar_tac
  obtain ⟨t,h₁,i,q,h₂,pick,inc,hi,bound,added,rep,stored₂,same⟩ :=
    lb_elem_place h memo es place v k e Φ op ce x ts stored valid program room frame
      oper code hx hts (room.asList_len hx hts) inside
  have row := direct_body (p := place) pick inc bound
  obtain ⟨result,read,meaning⟩ := spec_imp_exists (s1_get_spec added.2.1 program stored₂ rep)
  obtain ⟨_,cost,mid,actual⟩ := b.collect.body_place width here paid valid (by have := room.slack; omega) frame
    hx hts inside pick inc bound
  rcases actual with ⟨call,active,pass⟩ | ⟨reason,partialHeap,call,ext,wf',denied⟩
  case inr =>
    refine ⟨_,.bodies (.scan cost),mid,.inr ⟨reason,partialHeap,?_,ext,wf',denied⟩⟩
    unfold steps_lists.try_step_find_loop
    apply lc_loop_done
    simp [steps_lists.try_step_find_loop.body,lt,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  unfold steps_lists.try_step_find_loop at ordinary
  rw [cursor_loop_eq] at ordinary
  obtain ⟨stepR,progress,ordinary⟩ := (bind_eq_ok ..).mp ordinary
  simp only [steps_lists.try_step_find_loop.body,lt,ite_true,row,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,read] at progress
  cases result with
  | none =>
    cases ok_injective progress
    cases ok_injective ordinary
    refine ⟨_,.bodies (.scan cost),mid,.inl ⟨?_,active,pass⟩⟩
    unfold steps_lists.try_step_find_loop
    apply lc_loop_done
    simp [steps_lists.try_step_find_loop.body,lt,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,read]
  | some value =>
    cases hit : Memo.ofEntries es ⟨Φ.extend op ts[k.val] (k.val + 1), ce⟩ with
    | none => rw [hit] at meaning; exact meaning.elim
    | some o =>
    rw [hit] at meaning
    obtain ⟨eqPick,eqHeap,_⟩ := same (by rw [hit]; simp)
    subst h₁ h₂
    have yes := s1_is_bool _ meaning true
    have no := s1_is_bool _ meaning false
    have bound' : i.val ≤ n.val := by omega
    have move : ∃ stop, (stop = steps_lists.FindStop.Nothing ∨ FindExit h v n stop i) ∧
        steps_lists.try_step_find_loop directFind stop ctx.program ctx.annotations ctx.tables
          ctx.request h memo place.frame place.expr e () src v n i = ok (.Ok step,out,()) ∧
        steps_lists.try_step_find_loop (steps_lists.FindBuffer.Blanket host) .Nothing ctx.program
          ctx.annotations ctx.tables ctx.request h memo place.frame place.expr e state src v n k =
        steps_lists.try_step_find_loop (steps_lists.FindBuffer.Blanket host) stop ctx.program
          ctx.annotations ctx.tables ctx.request h memo place.frame place.expr e mid src v n i := by
      cases ht : o.IsBool true with
      | true =>
        refine ⟨_,.inr (.selected pick inc bound'),?_,?_⟩
        · simp only [yes,ht,bind_ok,ite_true] at progress
          cases ok_injective progress
          exact ordinary
        · unfold steps_lists.try_step_find_loop
          apply lc_loop_cont
          simp [steps_lists.try_step_find_loop.body,lt,call,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch,read,yes,ht]
      | false =>
        cases hf : o.IsBool false with
        | true =>
          refine ⟨_,.inl rfl,?_,?_⟩
          · simp only [yes,ht,no,hf,bind_ok,Bool.false_eq_true,↓reduceIte] at progress
            cases ok_injective progress
            exact ordinary
          · unfold steps_lists.try_step_find_loop
            apply lc_loop_cont
            simp [steps_lists.try_step_find_loop.body,lt,call,uncurry,
              core.result.Result.Insts.CoreOpsTry.branch,read,yes,ht,no,hf]
        | false =>
          simp only [yes,ht,no,hf,bind_ok,Bool.false_eq_true,↓reduceIte] at progress
          cases value with
          | Val => simp at progress
          | Violation vs =>
            cases ok_injective progress
            refine ⟨_,.inr (.failed (o := .Violation vs) inc bound'),ordinary,?_⟩
            unfold steps_lists.try_step_find_loop
            apply lc_loop_cont
            simp [steps_lists.try_step_find_loop.body,lt,call,uncurry,
              core.result.Result.Insts.CoreOpsTry.branch,read,yes,ht,no,hf]
    obtain ⟨stop,kind,tail,advance⟩ := move
    rw [advance]
    rcases kind with rfl | exit
    · obtain ⟨_,cost',next,result⟩ := b.find_loop width active pass env wf room stored frame oper
        code source hx hts len small tail
      exact ⟨_,.append (.bodies (.scan cost)) cost',next,by rwa [← List.append_assoc]⟩
    · obtain ⟨_,cost',next,result⟩ := b.find_exit width active pass env wf room stored frame oper
        code source hx hts len small exit tail
      exact ⟨_,.append (.bodies (.scan cost)) cost',next,by rwa [← List.append_assoc]⟩
termination_by n.val - k.val
decreasing_by omega

end Lemma.Ir.Execution
