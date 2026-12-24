module
public import Proofs.Runtime
public import Proofs.Unbounded.EvalRoots
public import Proofs.Unbounded.RootSpace
import Proofs.PlacedLaw

/-! The calls that evaluate the roots, stated without a premise on a size: `eval` and `sweep`, the
checked root evaluator `evaluate_reserved`, and the response of the runtime
(`try_intake`, `try_root_space`, `try_eval_with_roots`).

For every program and request, with the premises that the statements of `Proofs/Runtime.lean` have
on the representation (`CtxRep`, `WfCtx`, `CellsSmall`, the host contract `EvalHost`) and none on
the work of an answer, on room, on a layout or on what the host grants: the extracted call returns
`ok`, with the answer that the existing theorems specify or with a stop. A stop `Refused` or
`Layout` is a request of the run that the machine did not meet (`RootStopAt`, with
`rootStop_refused` and `rootStop_layout`). A stop `Index` is a request whose index the machine
word does not hold (`rootStop_index`), or a check of a length that the run holds (`Found`).

`layout_cause`, `index_cause` (`Proofs/Unbounded/EvalHeld.lean`) and `append_stop` say the cause of
a stop of one request. `eval_model_ends` and `sweep_model_ends` say of the functions of
`Answering` that a run returns or stops, with the work as the cause of the stop and not as a
premise.

The proofs are those of `Proofs/Machine/Eval.lean` and `Proofs/Runtime.lean` over the lemmas of
`Proofs/Unbounded/EvalRoots.lean`: no step of them uses the work of an answer to exclude an
overflow. The work is still named where the existing definitions name it (`RootStopAt`, the
budget of `WorkFor`): there it bounds a count from above and is no premise. -/

@[expose] public section

namespace Lemma.Unbounded

section Storage

open Aeneas Aeneas.Std Result WP

/-- `storage::append` on a vector of the run: a layout stop only when one more than its length,
times the bytes of an item, is at least half of the address space; an index stop only when one more
than its length is not a `usize`. The premises are those of `append_spec`: the layout that the host
reports and its answer to a request that fits. No premise is on a size. -/
theorem append_stop {T M : Type} (host : Lemma.eval.storage.Storage M) (state : M)
    (cells : alloc.vec.Vec T) (value : T) (capacity stride : Usize)
    {m : Lemma.Ir.Execution.Machine} {prior : List Lemma.Ir.Execution.Event}
    (passed : Lemma.Ir.Execution.Passed m prior) (width : m.bits = Usize.numBits)
    (layout : host.layout false state cells = ok ((capacity,stride),cells))
    (grant : ∀ count : Usize, count.val = cells.val.length+1 → capacity.val < cells.val.length+1 →
      (cells.val.length+1) * stride.val < 2 ^ (m.bits - 1) →
      ∃ next, host.grow state cells count = ok
        (m.grants (prior ++ [.index (cells.val.length+1)]) ((cells.val.length+1)*stride.val),next,cells)) :
    Lemma.eval.storage.append host state cells value ⦃ r =>
      (r.1 = .Err .Layout → 2 ^ (m.bits - 1) ≤ (cells.val.length + 1) * stride.val) ∧
      (r.1 = .Err .Index → 2 ^ m.bits ≤ cells.val.length + 1) ⦄ := by
  refine spec_mono (Lemma.Ir.Execution.append_spec host state cells value capacity stride passed
    width layout grant) ?_
  rintro ⟨out, next, v⟩ post
  dsimp only at post ⊢
  cases out with
  | Ok k => constructor <;> intro h <;> simp at h
  | Err reason =>
    have fail := post.2 []
    cases reason with
    | Layout =>
      refine ⟨fun _ => layout_cause fail, ?_⟩
      intro h; simp at h
    | Index =>
      refine ⟨?_, fun _ => index_cause fail⟩
      intro h; simp at h
    | Refused => constructor <;> intro h <;> simp at h

end Storage

section Machine

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Machine

/-- `evaluate_roots`, as `Lemma.Machine.evaluate_roots_sized` has it, with the stop for the indices
said of what the run holds (`Found`): the cells of the heap of the call at `start_room`, or a check
of the run from the roots. -/
theorem evaluate_roots_sized_found (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : EvalLaw c E)
    {S : Type} {ops : eval.stacks.WorkStack S} (model : WorkModel ops) (stack : S)
    (fresh : eval.stacks.PlaceStack.new = ok (model.view stack)) (active : model.live stack) :
    eval.evaluate_roots ops ctx heap stack ⦃ r => match r.1 with
      | .Err reason => (model.failed E (workFromCells c E heap.cells.val.length) reason ∨
          model.startup (rootMembers c) reason) ∨
          Found c E heap reason
      | .Ok (m, roots) => ∃ (es : List Entry) (ps : List Place),
        r.2.1.cells.val.length ≤ heap.cells.val.length + rootMembers c + 1 + c.requestPaths +
          entryRate c E * E.length + supSum c E ∧
        model.live r.2.2 ∧ HeapExtends heap r.2.1 ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) roots.val ps ∧
        (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
          ps = memberPlaces (.mk c.prog.root [] []) D.members) ∧
        (∀ π, c.RootPlace π ↔ π ∈ ps) ∧
        AnswerEnv ctx r.2.1 c m es ∧ EvalLaw c es ⦄ := by
  have hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i :=
    fun i e h => (hE.2.2 i e h).imp_left .root
  have hDB := Lemma.F1.f1_dimBounded_answer hset hE.1 hall
  have hNum := numsFit_answer hset hE.1 hall
  have hHas := placesInProgram_answer hset hE.1 hall
  have valid := ratesOf_valid (hdet c) hE.1
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold eval.evaluate_roots
  obtain ⟨r0, hr0, hpost0⟩ := start_room_spec hrep hrepr
  rw [hr0]
  cases r0 with
  | Err s =>
    have hstop : Found c E heap s := Found.cells hpost0.1 hpost0.2
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using Or.inr hstop
  | Ok u =>
    obtain ⟨roots, heap1, psR, hrp, hext, hwf1, hcs1, hlen1, hpsR, order, hiff⟩ :=
      start_roots_ordered hrep hwf small hpost0 hrepr hset
    obtain ⟨m0, hm0, hm0e, hm0x, hm0s⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
    have henv0 := start_env hrep hwf hrepr hδ hset hext hwf1 hcs1 hm0e hm0x hm0s
    have rootBound : roots.len.val ≤ rootMembers c := by
      obtain ⟨D,hD,eq⟩ := order
      rw [alloc.vec.Vec.len_val, alloc.vec.Vec.length, List.Forall₂.length_eq hpsR]
      simp [rootMembers,hD,eq,memberPlaces]
    obtain ⟨count,read,size⟩ := root_count_spec hrep hset.planned.htyped.1
    unfold eval.context.Ctx.root_places at hrp
    simp only [read, bind_ok, alloc.vec.Vec.with_capacity] at hrp
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,read]
    refine spec_bind (model.places stack count (rootMembers c) active size.le) ?_
    rintro ⟨opening,allocated⟩ result
    cases opening
    case Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact .inl (.inr result)
    dsimp only at result ⊢
    obtain ⟨rfl,available,aligned⟩ := result
    have start := model.beginMemo allocated roots.len (rootMembers c) m0 available rootBound
      (by rw [MemoSpec.memo_capacity_eq,hm0])
    simp only [hrp,bind_ok,uncurry]
    refine spec_bind start ?_
    rintro ⟨opening,started⟩ result
    cases opening
    case Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact .inl (.inr result)
    dsimp only at result ⊢
    obtain ⟨eq,ready,same⟩ := result
    rename_i opened
    subst opened
    have hs0 := stack_new
    rw [fresh, ← aligned, ← same, spec_ok] at hs0
    obtain ⟨-, hs2, hs3⟩ := hs0
    have hbud := workFromCells_budget c E (start := heap.cells.val.length)
      (cells := heap1.cells.val.length) hlen1
    have hrun := run_roots_found (rustNamed hS hC) (hdet c) hE.1 hall hDB hNum hHas valid
      ((machineWork_for c E).mono (Nat.le_add_right _ _)) henv0
      (wanted := c.RootPlace) (fun _ _ h => by simp at h) (by simp) hbud
      (roots := alloc.vec.Vec.deref roots) (psR := psR)
      (by simpa [alloc.vec.Vec.deref] using hpsR) (fun π h => (hiff π).mpr h)
      (fun π h => hasEntry_idx (hE.2.1 π ((hiff π).mpr h)))
      model started ready (by refine ⟨?_, ?_⟩ <;> simp [hs2, hs3]) hs2
    obtain ⟨⟨result, h2, m2, st⟩, call, post⟩ := spec_imp_exists hrun
    simp only [call, bind_ok, uncurry]
    cases result with
    | Err reason =>
      simpa [workFromCells, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] using (post.imp_right (Found.from hext)).imp_left Or.inl
    | Ok v =>
      obtain ⟨⟨es, hext2, used, henv, sub, hhas, hcl, -⟩, alive⟩ := post
      simp only [bind_ok, spec_ok]
      have answer := henv.2.2.2.2.2.2.1
      have count : es.length ≤ E.length := by
        have subset : es.map Entry.place ⊆ E.map Entry.place := by
          intro π member
          obtain ⟨e,he,rfl⟩ := List.mem_map.mp member
          exact List.mem_map.mpr (sub e he)
        simpa using (answer.1.subperm subset).length_le
      have bound := used.trans (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add_right hlen1 _) (Nat.mul_le_mul_left _ count))
          (supSum_le_ref answer.1 sub))
      exact ⟨es, psR, bound, alive, HeapSpec.heapExtends_trans hext hext2, placesMono hext2 hpsR, order,
        hiff, henv, henv.2.2.2.2.2.2.1, fun π hπ => hhas π ((hiff π).mp hπ), hcl⟩

/-- The run from the root places, against an answer of the law of `eval`: it stops only for a
check of what it holds (`Found`) or when the work stack does, and what it returns is the memo of an
answer of the law, with the root places. -/
theorem evaluate_roots_found (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : EvalLaw c E)
    {S : Type} {ops : eval.stacks.WorkStack S} (model : WorkModel ops) (stack : S)
    (fresh : eval.stacks.PlaceStack.new = ok (model.view stack)) (active : model.live stack) :
    eval.evaluate_roots ops ctx heap stack ⦃ r => match r.1 with
      | .Err reason => (model.failed E (workFromCells c E heap.cells.val.length) reason ∨
          model.startup (rootMembers c) reason) ∨
          Found c E heap reason
      | .Ok (m, roots) => ∃ (es : List Entry) (ps : List Place),
        model.live r.2.2 ∧ HeapExtends heap r.2.1 ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) roots.val ps ∧
        (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
          ps = memberPlaces (.mk c.prog.root [] []) D.members) ∧
        (∀ π, c.RootPlace π ↔ π ∈ ps) ∧
        AnswerEnv ctx r.2.1 c m es ∧ EvalLaw c es ⦄ := by
  refine spec_mono (evaluate_roots_sized_found hS hC hdet hrep hwf small hrepr hδ hset hE
    model stack fresh active) ?_
  rintro ⟨decision,h,st⟩ post
  cases decision with
  | Err => exact post
  | Ok pair =>
    obtain ⟨memo,roots⟩ := pair
    obtain ⟨es,ps,_,result⟩ := post
    exact ⟨es,ps,result⟩

/-- Keep the returned stack and host until their allocation history has
been linked to the request that preceded evaluation. -/
theorem checked_roots_from_found (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    {prior : List Execution.Event} (passed : Execution.Passed machine prior)
    (physical : Execution.EvalHost host (machine.after prior) initial)
    (width : machine.bits = Usize.numBits)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : EvalLaw c E)
    {stack : eval.stacks.PlaceStack} (fresh : eval.stacks.PlaceStack.new = ok stack) :
    eval.evaluate_roots (eval.stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
      ctx heap ⟨stack, initial⟩ ⦃ r => match r.1 with
      | .Err reason => RootStopAt host (machine.after prior) initial c E
          (workFromCells c E heap.cells.val.length) reason ∨
          Found c E heap reason
      | .Ok (memo, roots) => (∃ events,
          Execution.StackHistory host (machine.after prior) initial false r.2.2.host r.2.2.stack events ∧
          Execution.Passed machine (prior ++ events)) ∧ ∃ es ps,
        (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
          ps = memberPlaces (.mk c.prog.root [] []) D.members) ∧
        HeapExtends heap r.2.1 ∧ AnswerEnv ctx r.2.1 c memo es ∧ EvalLaw c es ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) roots.val ps ∧
        ∀ π, c.RootPlace π ↔ π ∈ ps ⦄ := by
  let model := checkedWork host (machine.after prior) initial physical width
  refine spec_mono (evaluate_roots_found hS hC hdet hrep hwf small hrepr hδ hset hE
    model ⟨stack, initial⟩ fresh ⟨[], Execution.StackHistory.start fresh⟩) ?_
  rintro ⟨result, h, st⟩ post
  cases result with
  | Err =>
    refine post.imp_left ?_
    rintro ((stackStop | write | inspect) | start)
    · exact .inl stackStop
    · exact .inr (.inl (write.mono (Nat.le_max_left ..)))
    · exact .inr (.inr inspect)
    · exact .inr (.inl (start.mono (Nat.le_max_right ..)))
  | Ok pair =>
    obtain ⟨memo, roots⟩ := pair
    obtain ⟨es, ps, ⟨events,hist⟩, ext, places, order, iff, env, law⟩ := post
    exact ⟨⟨events,hist,passed.after_iff.mp hist.passed⟩,es,ps,order,ext,env,law,places,iff⟩

/-- What the checked root evaluator gives, as `Lemma.Machine.RootRun` has it, with the stop for the
indices said of what the run holds (`Found`). A stop is one of two kinds. A request of the run that
the machine did not meet (`RootStopAt`): a push on the stack of pending places, a write of the memo
or a write of a rule, after the events of the caller and of the run so far, with the first event
of it that fails; the work that `RootStopAt` names only bounds the count of the write from above.
Or a check of a length that the run holds (`Found`). -/
abbrev RootFound {M : Type} (host : eval.storage.Storage M) (machine : Execution.Machine)
    (initial : M) (prior : List Execution.Event) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (E : List Entry) : Prop :=
    eval.evaluate_reserved host ctx heap initial ⦃ r => match r.1 with
      | .Err reason => (RootStopAt host (machine.after prior) initial c E
          (workFromCells c E heap.cells.val.length) reason ∧
          ∃ events cause, Execution.ResourceFailureAt machine (prior ++ events) cause ∧
            (match reason, cause with
            | .Refused, .refused _ | .Index, .index _ | .Layout, .layout _ => True
            | _, _ => False)) ∨ Found c E heap reason
      | .Ok (memo, roots) => (∃ start final events,
          eval.stacks.PlaceStack.new = ok start ∧
          eval.evaluate_roots (eval.stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
            ctx heap ⟨start,initial⟩ = ok (.Ok (memo,roots),r.2,final) ∧
          Execution.StackHistory host (machine.after prior) initial false final.host final.stack events ∧
          Execution.Passed machine (prior ++ events)) ∧ ∃ es ps,
        (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
          ps = memberPlaces (.mk c.prog.root [] []) D.members) ∧
        HeapExtends heap r.2 ∧ AnswerEnv ctx r.2 c memo es ∧ EvalLaw c es ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2) roots.val ps ∧
        ∀ π, c.RootPlace π ↔ π ∈ ps ⦄

/-- The checked root evaluator returns for every request: `Lemma.Machine.checked_roots_history`
with the stop for the indices said of what the run holds. -/
theorem checked_roots_found (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    {prior : List Execution.Event} (passed : Execution.Passed machine prior)
    (physical : Execution.EvalHost host (machine.after prior) initial)
    (width : machine.bits = Usize.numBits)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : EvalLaw c E) :
    RootFound host machine initial prior ctx heap c E := by
  obtain ⟨stack, fresh, -⟩ := spec_imp_exists stack_new
  obtain ⟨⟨result,h,st⟩,call,post⟩ := spec_imp_exists
    (checked_roots_from_found hS hC hdet passed physical width hrep hwf small hrepr hδ hset hE fresh)
  unfold RootFound eval.evaluate_reserved
  simp only [fresh, bind_ok, call, uncurry, spec_ok]
  cases result with
  | Err reason =>
    rcases post with failed | indices
    · refine .inl ⟨failed,?_⟩
      rcases failed with stackStop | written | written
      · obtain ⟨_,s,events,b,_,_,_,_,cause⟩ := stackStop.from_prefix passed
        refine ⟨events ++ b.events s.top,Execution.stopAt (s.top.val+1) b.stride reason,
          by simpa only [List.append_nil,List.append_assoc] using cause [],?_⟩
        cases reason <;> trivial
      all_goals
        obtain ⟨_,_,events,_,_,writes,_,_,_,stop⟩ := written
        cases reason <;> simp only [PlanRoom.GrowthStop] at stop
        all_goals
          obtain ⟨bytes,cause⟩ := stop
          exact ⟨events ++ writes,_,passed.failure_after.mp cause,trivial⟩
    exact .inr indices
  | Ok pair =>
    obtain ⟨memo,roots⟩ := pair
    obtain ⟨⟨events,hist,okEvents⟩,facts⟩ := post
    exact ⟨⟨stack,st,events,rfl,call,hist,okEvents⟩,facts⟩

/-- **`eval` returns for every request.** The direct form of the root evaluator returns `ok`: the
memo of an answer of `EvalLaw`, as `EvalRefines` has it, or a stop, which is for the indices. The
stop names its check: the stack of pending places, which holds fewer places than the answer `E`
has entries, is above an eighth of the indices (`storage::room` of the top of the stack, stated
with the entries of `E`), or a check of a length that the run holds (`Found`). The direct form has
no host: it has no stop `Refused` or `Layout`. No premise is on the work of the answer. -/
theorem eval_returns {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : EvalLaw c E) :
    ∃ r heap', eval.eval ctx heap = ok (r, heap') ∧
      match r with
      | .Err reason => reason = .Index ∧ (heapRoom < E.length ∨ Found c E heap reason)
      | .Ok memo => WfHeap ctx.program.exprs.nodes.val heap' ∧
        (∃ es', MemoRep c ctx.program.exprs.nodes.val heap' memo es') ∧
        ∀ es', MemoRep c ctx.program.exprs.nodes.val heap' memo es' → EvalLaw c es' := by
  obtain ⟨stack, fresh, -⟩ := spec_imp_exists stack_new
  obtain ⟨⟨result, h, st⟩, call, post⟩ := spec_imp_exists
    (evaluate_roots_found stepRefines stepCursor_proof determinism hrep hwf small hrepr hδ hset hE
      boundedWork stack fresh trivial)
  unfold eval.eval eval.eval_with_roots
  rw [fresh]
  simp only [bind_ok, call, uncurry]
  cases result with
  | Err reason =>
    refine ⟨.Err reason, h, by
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from], ?_⟩
    rcases post with (hst | impossible) | hst
    · exact ⟨hst.1, .inl hst.2⟩
    · exact False.elim impossible
    · exact ⟨hst.1, .inr hst⟩
  | Ok v =>
    obtain ⟨m, roots⟩ := v
    obtain ⟨es, ps, -, -, -, -, -, henv, hlaw⟩ := post
    refine ⟨.Ok m, h, by simp [core.result.Result.Insts.CoreOpsTry.branch], ?_⟩
    refine ⟨henv.2.1.2.2.1, ⟨es, henv.2.2.2.2.2.1⟩, fun es' hes' => ?_⟩
    rw [memoRep_fun hes' henv.2.2.2.2.2.1]
    exact hlaw

/-- **`sweep` returns for every request.** The direct form with the sweep returns `ok`: the memo of
an answer of `SweepLaw`, as `SweepRefines` has it, or a stop, which is for the indices. No premise
is on the work of the answer. What the stop has found is not stated here: `Found` covers the run
from the roots, and the loop over the queue of swept places has checks of its own. -/
theorem sweep_returns {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hinit : InitialHeap c heap)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : SweepLaw c E) :
    ∃ r heap', eval.sweep ctx heap = ok (r, heap') ∧
      match r with
      | .Err reason => reason = .Index
      | .Ok memo => WfHeap ctx.program.exprs.nodes.val heap' ∧
        (∃ es', MemoRep c ctx.program.exprs.nodes.val heap' memo es') ∧
        ∀ es', MemoRep c ctx.program.exprs.nodes.val heap' memo es' → SweepLaw c es' := by
  obtain ⟨r, heap', run, returns⟩ := sweep_proof stepRefines stepCursor_proof determinism
    (W := rustWorks) (fun _ _ => rfl) ctx heap c E hrep hwf hinit hrepr hδ hset hE
  refine ⟨r, heap', run, ?_⟩
  cases r with
  | Err reason => exact returns.1.1
  | Ok memo => exact returns.1

/-- **The checked root evaluator returns for every request.** `evaluate_reserved`, the call of the
runtime, returns `ok` on every heap and from every host state that meets the host contract: the
evaluation with the root places, or a stop (`RootFound`). No premise is on the work of the answer,
on a layout or on what the host grants. -/
theorem checkedRoots {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine}
    {initial : M} {prior : List Execution.Event} (passed : Execution.Passed machine prior)
    (physical : Execution.EvalHost host (machine.after prior) initial)
    (width : machine.bits = Usize.numBits)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (small : CellsSmall heap)
    (hc : c.Fits) (hd : c.δ = δRust) (setup : Setup c c.ann) (law : EvalLaw c E) :
    RootFound host machine initial prior ctx heap c E :=
  checked_roots_found stepRefines stepCursor_proof determinism passed physical width rep wf small
    hc hd setup law

/-- The call does not fail and does not diverge: it has a result. -/
theorem checkedRoots_returns {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {initial : M} {prior : List Execution.Event}
    (passed : Execution.Passed machine prior)
    (physical : Execution.EvalHost host (machine.after prior) initial)
    (width : machine.bits = Usize.numBits)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (small : CellsSmall heap)
    (hc : c.Fits) (hd : c.δ = δRust) (setup : Setup c c.ann) (law : EvalLaw c E) :
    ∃ r h, eval.evaluate_reserved host ctx heap initial = ok (r, h) := by
  obtain ⟨⟨r, h⟩, call, -⟩ := spec_imp_exists
    (checkedRoots passed physical width rep wf small hc hd setup law)
  exact ⟨r, h, call⟩

/-- **The checked call of the runtime after admission, for every request.** After `plan` accepts,
no list is missing and `intake` takes the request, `evaluate_reserved` returns `ok` with the
evaluation and the root places or with a stop (`RootFound`). The room for the program is what
`plan` has checked (`admitted_fits`); no premise is on the work of the answer or on the cells of
the heap. -/
theorem admitted_runtime {d : PlanData} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (planRep : PlanRep d c.prog c.ann)
    (planned : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (small : CellsSmall heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake.intake ctx heap = ok true)
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    {prior : List Execution.Event} (passed : Execution.Passed machine prior)
    (physical : Execution.EvalHost host (machine.after prior) initial)
    (width : machine.bits = Usize.numBits) :
    ∃ E, EvalLaw c E ∧ RootFound host machine initial prior ctx heap c E := by
  obtain ⟨-, setup⟩ := Lemma.Proofs.admitted_setup planRep planned lists rep wf hc intake
  have hc := admitted_fits planRep planned hc
  obtain ⟨E, hE⟩ := setup.structural.evaluate
  exact ⟨E, hE, checkedRoots passed physical width rep wf small hc hd setup hE⟩

open Lemma.Ir.Execution in
/-- **A stop `Refused` names a request of the call that the host denied.** The run made the events
`events` after the state `initial`, the write that stopped it made `writes`, and among these is an
allocation of `bytes`, below half of the address space, after events that the machine all met,
which the host denied at that history. -/
theorem rootStop_refused {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {initial : M} {c : Ctx} {E : List Entry} {work : Nat}
    (stop : RootStopAt host m initial c E work .Refused) :
    ∃ state s events, ∃ writes : List Event, StackHistory host m initial false state s events ∧
      ∃ (before : List Event) (bytes : Nat) (after : List Event),
        events ++ writes = before ++ Event.allocate bytes :: after ∧
        Execution.Passed m before ∧ bytes < 2 ^ (m.bits - 1) ∧
        m.grants before bytes = false := by
  rcases stop with ⟨state, s, events, b, hist, -, -, failed⟩ |
    ⟨state, s, events, _, _, writes, hist, -, -, failed⟩ |
    ⟨state, s, events, _, _, writes, hist, -, -, failed⟩
  · have failure := failed []
    rw [List.append_nil] at failure
    obtain ⟨before, after, eq, passed, fits, denied⟩ := refused_names failure
    exact ⟨state, s, events, b.events s.top, hist, before, _, after, eq, passed, fits, denied⟩
  all_goals
    simp only [PlanRoom.GrowthStop] at failed
    obtain ⟨bytes, cause⟩ := failed
    obtain ⟨before, after, eq, passed, fits, denied⟩ := refused_names cause
    exact ⟨state, s, events, writes, hist, before, bytes, after, eq, passed, fits, denied⟩

open Lemma.Ir.Execution in
/-- **A stop `Layout` names a byte count that the call asks.** Among the events of the run and of
the write that stopped it is an allocation of `bytes`, after events that the machine all met, and
`bytes` is at least half of the address space (`reserve_for` of `core/eval/storage.rs`). -/
theorem rootStop_layout {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {initial : M} {c : Ctx} {E : List Entry} {work : Nat}
    (stop : RootStopAt host m initial c E work .Layout) :
    ∃ state s events, ∃ writes : List Event, StackHistory host m initial false state s events ∧
      ∃ (before : List Event) (bytes : Nat) (after : List Event),
        events ++ writes = before ++ Event.allocate bytes :: after ∧
        Execution.Passed m before ∧ 2 ^ (m.bits - 1) ≤ bytes := by
  rcases stop with ⟨state, s, events, b, hist, -, -, failed⟩ |
    ⟨state, s, events, _, _, writes, hist, -, -, failed⟩ |
    ⟨state, s, events, _, _, writes, hist, -, -, failed⟩
  · have failure := failed []
    rw [List.append_nil] at failure
    obtain ⟨before, after, eq, passed, large⟩ := layout_names failure
    exact ⟨state, s, events, b.events s.top, hist, before, _, after, eq, passed, large⟩
  all_goals
    simp only [PlanRoom.GrowthStop] at failed
    obtain ⟨bytes, cause⟩ := failed
    obtain ⟨before, after, eq, passed, large⟩ := layout_names cause
    exact ⟨state, s, events, writes, hist, before, bytes, after, eq, passed, large⟩

open Lemma.Ir.Execution in
/-- **A stop `Index` of a request names a length that the run holds.** It is the push on the stack
of pending places: the stack holds `s.top` places, and one more than that is not an index of the
machine word. The writes of the memo and of a rule have no stop for the indices. -/
theorem rootStop_index {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {initial : M} {c : Ctx} {E : List Entry} {work : Nat}
    (stop : RootStopAt host m initial c E work .Index) :
    ∃ state s events, StackHistory host m initial false state s events ∧
      2 ^ m.bits ≤ s.top.val + 1 := by
  rcases stop with ⟨state, s, events, _, hist, -, -, failed⟩ |
    ⟨_, _, _, _, _, _, -, -, -, failed⟩ |
    ⟨_, _, _, _, _, _, -, -, -, failed⟩
  · exact ⟨state, s, events, hist, index_cause (failed [])⟩
  all_goals
    simp only [PlanRoom.GrowthStop] at failed

end Machine

section Runtime

open Lemma.Proofs Lemma.Link Lemma.Ir

open Aeneas Aeneas.Std Result WP Execution PathsSpec Lemma.Machine in
/-- The response of the runtime, as `Lemma.Proofs.CheckedResponse` has it, at every size. The root
run is that of `RootFound`: a stop of the root evaluator for the indices is said of what the run
holds. `writes` are the events of the reservation of the root cells. Where four times the cells
with the root members is an index, they are the events of `RootBuffers` and the space is backed.
The reservation stops for the indices only when the cells with the members have no index left. -/
def FoundResponse {M : Type} {host : eval.storage.Storage M}
    {m : Execution.Machine} {live : M → List Event → Prop}
    (b : IntakeHost host m live) (state : M) (prior : List Event)
    (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) : Prop :=
    eval.try_intake host ctx heap state ⦃ r => match r.1 with
      | .Err reason => IntakeStop b state prior r.2 reason
      | .Ok accepted => (accepted = true ↔ c.Intake) ∧ ∃ history,
          IntakeHistory b state prior r.2 history ∧ (accepted = true →
          ∃ E n, EvalLaw c E ∧ ctx.root_count = ok n ∧ n.val = rootMembers c ∧
          ∃ slots : RootBuffers, slots.At host m live r.2 history heap (rootMembers c) ∧
            heap.try_root_space host n r.2 ⦃ t => t.2.1 = heap ∧ ∃ writes,
              (4 * (heap.cells.val.length + rootMembers c + 1) ≤ Usize.max →
                writes = slots.events heap (rootMembers c)) ∧
              match t.1 with
              | .Err reason => ((reason = .Index ∧
                    Usize.max ≤ heap.cells.val.length + rootMembers c) ∨
                  PlanRoom.GrowthStop m (history ++ writes) reason) ∧
                  eval.try_eval_with_roots host ctx heap r.2 = ok (.Err reason,heap)
              | .Ok _ => eval.try_eval_with_roots host ctx heap r.2 =
                  eval.evaluate_reserved host ctx heap t.2.2 ∧
                live t.2.2 (history ++ writes) ∧ Passed m (history ++ writes) ∧
                (4 * (heap.cells.val.length + rootMembers c + 1) ≤ Usize.max →
                  RootBacking host r.2 t.2.2 heap (heap.cells.val.length + rootMembers c + 1)
                    slots.available slots.headers slots.capacity) ∧
                RootFound host m t.2.2 (history ++ writes) ctx heap c E ∧
                ExplainsRoots host m t.2.2 (history ++ writes) ctx heap c ∧
                SelectsFamily host m t.2.2 (history ++ writes) ctx heap c ⦄) ⦄

open Aeneas Aeneas.Std Result WP Execution PathsSpec Lemma.Machine in
/-- `Lemma.Proofs.checkedEvaluation` with no premise on a size: intake, the reservation of the root
cells and the root evaluator return for every request. `vectors` says that the host answers for the
three vectors of the reservation. -/
theorem checkedEvaluation {M : Type} {host : eval.storage.Storage M}
    {m : Execution.Machine} {live : M → List Event → Prop} {state : M} {prior : List Event}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (b : IntakeHost host m live) (here : live state prior) (passed : Passed m prior)
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap)
    (hc : c.Fits) (hd : c.δ = δRust) (plan : Planned c.prog c.ann)
    (paths : RequestPaths heap) (vectors : RootVectors host m live)
    (buffers : ∀ {s events}, IntakeHistory b state prior s events →
      ∃ slots : RootBuffers, slots.At host m live s events heap (rootMembers c))
    (physical : ∀ {s events}, live s events → Passed m events → EvalHost host (m.after events) s) :
    FoundResponse b state prior ctx heap c := by
  refine spec_mono (checked_intake b here passed rep wf plan) ?_
  rintro ⟨decision,s⟩ result
  cases decision with
  | Err reason => exact result
  | Ok accepted =>
    obtain ⟨⟨history,steps⟩,valid⟩ := result
    refine ⟨valid,history,steps,?_⟩
    intro yes
    have setup : Setup c c.ann := ⟨plan,rfl,valid.mp yes⟩
    obtain ⟨E,law⟩ := setup.structural.evaluate
    obtain ⟨slots,backing⟩ := buffers steps
    obtain ⟨n,get,eq⟩ := root_count_spec rep setup.planned.htyped.1
    have index := paths.valid.inv.index
    obtain ⟨choice,next,writes,reserveCall,exact',post⟩ : ∃ out next writes,
        heap.try_root_space host n s = ok (out,heap,next) ∧
        (4 * (heap.cells.val.length + rootMembers c + 1) ≤ Usize.max →
          writes = slots.events heap (rootMembers c)) ∧ match out with
        | .Ok _ => live next (history ++ writes) ∧ Passed m (history ++ writes) ∧
            (4 * (heap.cells.val.length + rootMembers c + 1) ≤ Usize.max →
              RootBacking host s next heap (heap.cells.val.length + rootMembers c + 1)
                slots.available slots.headers slots.capacity)
        | .Err reason => (reason = .Index ∧
              Usize.max ≤ heap.cells.val.length + rootMembers c) ∨
            PlanRoom.GrowthStop m (history ++ writes) reason := by
      by_cases room : 4 * (heap.cells.val.length + rootMembers c + 1) ≤ Usize.max
      · have step := root_space_checked (host := host) (n := n) (cell := slots.cell)
          (word := slots.word) (chunk := slots.chunk) (available := slots.available)
          (headers := slots.headers) (capacity := slots.capacity) b.width steps.current.1
          steps.current.2 index
        rw [eq] at step
        obtain ⟨⟨out,h,next⟩,call,same,post⟩ :=
          spec_imp_exists (step room backing.cells backing.args backing.index)
        change h = heap at same
        subst h
        refine ⟨out,next,slots.events heap (rootMembers c),call,fun _ => rfl,?_⟩
        cases out with
        | Err reason => exact .inr post
        | Ok => exact ⟨post.1,post.2.1,fun _ => post.2.2⟩
      · obtain ⟨out,next,writes,call,post⟩ := root_space_ends vectors b.width steps.current.1
          steps.current.2 (h := heap) (Nat.zero_lt_of_lt index.1) n
        rw [eq] at post
        refine ⟨out,next,writes,call,fun h => absurd h room,?_⟩
        cases out with
        | Err reason => exact post
        | Ok => exact ⟨post.1,post.2,fun h => absurd h room⟩
    refine ⟨E,n,law,get,eq,slots,backing,?_⟩
    rw [reserveCall,spec_ok]
    refine ⟨rfl,writes,exact',?_⟩
    cases choice with
    | Err reason =>
      refine ⟨post,?_⟩
      simp [eval.try_eval_with_roots,get,reserveCall,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok =>
      refine ⟨?_,?_⟩
      · simp [eval.try_eval_with_roots,get,reserveCall,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨alive,okEvents,backed⟩ := post
      have run := checked_roots_history stepRefines stepCursor_proof
        determinism okEvents (physical alive okEvents) b.width rep wf paths.small hc hd setup law
      exact ⟨alive,okEvents,backed,
        checked_roots_found stepRefines stepCursor_proof determinism okEvents
          (physical alive okEvents) b.width rep wf paths.small hc hd setup law,
        run.explain b.width stepRefines stepCursor_proof determinism,
        run.select b.width stepRefines stepCursor_proof determinism⟩

open Aeneas Aeneas.Std Result WP Execution PathsSpec Lemma.Machine in
/-- `Lemma.Proofs.checkedInput` with no premise on a size after the delivery of the request. -/
theorem checkedInput {M : Type} {host : eval.storage.Storage M}
    {m : Execution.Machine} {live : M → List Event → Prop} {state : M} {prior : List Event}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {cell word entry : Usize}
    {parts : PathParts} {prefixes : Slice (Option Usize)} {rows : RawBindings}
    {resolve : ResolveValues} {next : M} {history : List Event}
    (b : IntakeHost host m live)
    (receipt : Delivered host m live cell word entry parts prefixes rows resolve
      state prior heap ctx.request next history)
    (meaning : InputMatches parts prefixes rows resolve heap c.req)
    (prog : ProgramRep ctx.program c.prog) (sizes : SizeNodesRust ctx.program c.prog)
    (ann : AnnRep ctx.annotations c.prog c.ann)
    (code : WfProgram ctx.program) (anns : WfAnnotations ctx.annotations)
    (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (hc : c.Fits) (hd : c.δ = δRust) (plan : Planned c.prog c.ann)
    (vectors : RootVectors host m live)
    (buffers : ∀ {s events}, IntakeHistory b next history s events →
      ∃ slots : RootBuffers, slots.At host m live s events heap (rootMembers c))
    (physical : ∀ {s events}, live s events → Passed m events → EvalHost host (m.after events) s) :
    prior <+: history ∧ FoundResponse b next history ctx heap c := by
  obtain ⟨sub,here,paid,data,rep,wf⟩ := receipt.valid meaning prog sizes ann code anns tables
  exact ⟨sub,checkedEvaluation b here paid rep wf hc hd plan data.toRequestPaths
    vectors buffers physical⟩

/-- A run that meets the contract of an amount of work is not broken. It returns a value of the
law, or it stops for the index of that work, which the machine does not have. The work is not a
premise. -/
theorem meets_ends {α : Type} {run : Lemma.Ir.Execution.Run α} {m : Lemma.Ir.Execution.Machine}
    {work : Nat} {law : α → Prop}
    (h : run.Meets m (Lemma.Ir.Execution.demand work) law) :
    (∃ a, run = .returned a ∧ law a) ∨
      (run = .stopped (.index (64 * work)) ∧ ¬ 64 * work < 2 ^ m.bits) := by
  cases hr : run with
  | returned a => exact .inl ⟨a, rfl, h.sound a hr⟩
  | broken => exact absurd hr h.safe
  | stopped cause =>
    right
    obtain ⟨prior, e, rest, he, hc, _⟩ := h.stopped cause hr
    have hl := congrArg List.length he
    simp [Lemma.Ir.Execution.demand] at hl
    have hp : prior = [] := List.length_eq_zero_iff.mp (by omega)
    subst hp
    simp [Lemma.Ir.Execution.demand] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only [Lemma.Ir.Execution.Event.check] at hc
    split at hc
    · cases hc
    · cases hc; exact ⟨rfl, by assumption⟩

/-- **`eval` of the functions returns or stops.** For functions that meet `Answering`, and so for
those of the Rust (`answering`): the run of `eval` is not broken. It returns an answer of
`EvalLaw`, or it stops for the index of the work of an answer of the law, which the machine does
not have. The work is not a premise. -/
theorem eval_model_ends {F : Functions} {W : Works} (h : Answering F W)
    (c : Ctx) (A : Annotations) (hδ : c.δ = F.precision)
    (hr : c.Representable) (hs : Setup c A) :
    ∃ es, EvalLaw c es ∧
      ((∃ a, F.eval c A = .returned a ∧ EvalLaw c a) ∨
       (F.eval c A = .stopped (.index (64 * W.answer c es)) ∧
         ¬ 64 * W.answer c es < 2 ^ F.machine.bits)) := by
  obtain ⟨es, law, meets⟩ := (h.2.2.2.2.1 c A hδ hr hs).1
  exact ⟨es, law, meets_ends meets⟩

/-- **`sweep` of the functions returns or stops.** As `eval_model_ends`, with `SweepLaw`. -/
theorem sweep_model_ends {F : Functions} {W : Works} (h : Answering F W)
    (c : Ctx) (A : Annotations) (hδ : c.δ = F.precision)
    (hr : c.Representable) (hs : Setup c A) :
    ∃ es, SweepLaw c es ∧
      ((∃ a, F.sweep c A = .returned a ∧ SweepLaw c a) ∨
       (F.sweep c A = .stopped (.index (64 * W.answer c es)) ∧
         ¬ 64 * W.answer c es < 2 ^ F.machine.bits)) := by
  obtain ⟨es, law, meets⟩ := (h.2.2.2.2.1 c A hδ hr hs).2.1
  exact ⟨es, law, meets_ends meets⟩

end Runtime

end Lemma.Unbounded
