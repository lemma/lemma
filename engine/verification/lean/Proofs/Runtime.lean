module
public import Proofs.Theorems
public import Proofs.Plan.CheckedCalls
public import Proofs.Machine.Eval
public import Proofs.Machine.Extend
public import Proofs.Machine.Response
public import Proofs.ExecutionSchedule

/-! The calls that the runtime makes (`engine/src/runtime/mod.rs`): `plan`, the list check and
`intake`, then the checked evaluation of the roots, and on its memo `explain`, `total`, `query` and
`must`. They are stated here apart from `Proofs/Theorems.lean` because they speak of the machine
(`Proofs/Machine`). A theorem whose proof is missing has the body `sorry`. -/

@[expose] public section

open Lemma.Link Lemma.Ir

namespace Lemma.Proofs

/-- The checked root evaluator of the runtime returns an evaluation, stops for the work of the
answer, or reports a refused or unrepresentable push of the stack. -/
theorem checkedRoots {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {initial : M}
    (physical : Execution.StackHost host machine initial)
    (width : machine.bits = Aeneas.Std.Usize.numBits) :
    Lemma.Machine.CheckedRoots host machine initial :=
  Lemma.Machine.checked_roots stepRefines stepCursor_proof determinism physical width

open Aeneas Aeneas.Std Result WP in
/-- A pending frame consists of three machine words. If the work of evaluation fits,
the checked stack can stop only for a growth denied by the host. -/
theorem checkedRoots_growth {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {initial : M}
    (physical : Execution.StackHost host machine initial)
    (width : machine.bits = Usize.numBits)
    (stride : ∀ {state s events} {b : Execution.Buffer},
      Execution.StackHistory host machine initial state s events →
      b.At host state s.items s.top machine events → b.stride.val ≤ 24)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap c heap)
    (hc : c.Fits) (hd : c.δ = δRust) (setup : Setup c c.ann) (law : EvalLaw c E)
    (work : 64 * Lemma.Machine.machineWork c E < 2 ^ machine.bits) :
    eval.try_eval_with_roots host ctx heap initial ⦃ r => match r.1 with
      | .Err reason => reason = .Refused ∧ ∃ state s events, ∃ b : Execution.Buffer,
          Execution.StackHistory host machine initial state s events ∧
          b.At host state s.items s.top machine events ∧
          s.top.val < E.length ∧ b.capacity.val < s.top.val+1 ∧
          machine.grants (events ++ [.index (s.top.val+1)]) ((s.top.val+1)*b.stride.val) = false
      | .Ok (memo, roots) => ∃ es ps,
          Lemma.Machine.AnswerEnv ctx r.2 c memo es ∧ EvalLaw c es ∧
          List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2) roots.val ps ∧
          ∀ π, c.RootPlace π ↔ π ∈ ps ⦄ := by
  refine spec_mono (checkedRoots physical width rep wf init hc hd setup law) ?_
  rintro ⟨result,h⟩ post
  cases result with
  | Ok pair =>
    obtain ⟨es,ps,-,-,facts⟩ := post
    exact ⟨es,ps,facts⟩
  | Err reason =>
    rcases post with failed | indices
    · have length : 64 * E.length < 2 ^ machine.bits := by
        unfold Lemma.Machine.machineWork Lemma.Machine.answerWork at work
        omega
      refine failed.refused (by omega) ?_
      intro state s events b hist observed
      have small := Nat.mul_le_mul_left E.length (stride hist observed)
      have half : 2 ^ machine.bits = 2 ^ (machine.bits - 1) * 2 := by
        have positive := machine.positive
        rw [← Nat.pow_succ]
        congr 1
        omega
      omega
    · rw [width] at work
      exact absurd work (Lemma.Machine.stopFor_of_stopped indices).2

section
open Aeneas Aeneas.Std Result Execution PlanRoom

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {live : M → List Event → Prop} {word entry header root stride app spot : Usize} {g : Execution.WalkGrowth} {edges : Execution.Growth}
    {initial : M} {prior : List Event} {d : PlanData} {P : Program} {A : Annotations}

/-- The checked planner accepts exactly the same programs and preserves the
complete report set. A stopped call identifies the first denied buffer or
a work demand too large for the target. -/
theorem checkedPlan (physical : PlannerHost host m live word entry header root stride app spot g edges)
    (here : live initial prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (sized : PlanSized d.program d.annotations P A)
    (hp : P.Representable) (ha : Annotations.Representable P A) :
    let events := prior ++ roomEvents d.program d.annotations word entry ++
      reportStorage d.program d.annotations P A word entry header root stride app spot g edges
    (runChecked m events (planWork P A) (plan.try_plan host d.program d.annotations initial)).Meets
      m (events ++ demand (planWork P A)) (fun verdict =>
        (verdict = .Ok () ↔ Accepted P A) ∧
        ∀ rs, verdict = .Err rs → (∃ xs, List.Forall₂ ReportRep rs.val xs) ∧
          ∀ xs, List.Forall₂ ReportRep rs.val xs →
            xs.Nodup ∧ xs ≠ [] ∧ ∀ x, x ∈ xs ↔ x ∈ Reports P A) := by
  obtain ⟨r,old,post⟩ := planRefines d P A rep hp ha
  apply (checked_calls physical here passed rep hp ha).1.meets physical.counting.width old
  cases r with
  | Err reason => exact ⟨post.1,post.2 sized⟩
  | Ok verdict =>
    cases verdict with
    | Ok u =>
      cases u
      exact ⟨⟨fun _ => post.1,fun _ => rfl⟩,fun _ h => nomatch h⟩
    | Err rs =>
      exact ⟨iff_of_false (by simp) post.1,fun _ h => by cases h; exact post.2⟩

theorem checkedLists (physical : PlannerHost host m live word entry header root stride app spot g edges)
    (here : live initial prior) (passed : Passed m prior)
    (rep : PlanRep d P A) (sized : PlanSized d.program d.annotations P A)
    (hp : P.Representable) (ha : Annotations.Representable P A) (accepted : Accepted P A) :
    let events := prior ++ roomEvents d.program d.annotations word entry
    (runChecked m events (planWork P A)
      (plan.input_lists.try_missing_list_fallback host d.program d.annotations initial)).Meets
      m (events ++ demand (planWork P A)) (fun found => found = none ↔ ListsNeverMissing P A) := by
  obtain ⟨r,old,post⟩ := listsRefines d P A rep hp ha accepted
  apply (checked_calls physical here passed rep hp ha).2.1.meets physical.counting.width old
  cases r with
  | Err reason => exact ⟨post.1,post.2 sized⟩
  | Ok => exact post

theorem checkedPrepared {data : CtxData} {c : Ctx}
    (physical : PlannerHost host m live word entry header root stride app spot g edges)
    (here : live initial prior) (passed : Passed m prior)
    (rep : CtxDataRep data c) (sized : PlanSized data.program data.annotations c.prog c.ann)
    (hc : c.Representable) (accepted : Accepted c.prog c.ann) :
    let events := prior ++ roomEvents data.program data.annotations word entry
    (runChecked m events (planWork c.prog c.ann)
      (eval.context.Prepared.try_new host data.program data.annotations initial)).Meets
      m (events ++ demand (planWork c.prog c.ann)) (fun prepared => c.Fits ∧
        ∃ ctx, eval.context.Ctx.new prepared data.request = ok ctx ∧
          CtxRep ctx data.heap c ∧ WfCtx ctx data.heap) := by
  have input : PlanRep ⟨data.program,data.annotations⟩ c.prog c.ann :=
    ⟨rep.1,rep.2.1,rep.2.2.1,rep.2.2.2.1,rep.2.2.2.2.1⟩
  obtain ⟨r,old,post⟩ := Encode.newRefines data c rep hc accepted
  apply (checked_calls physical here passed input hc.1 hc.2.1).2.2.meets physical.counting.width old
  cases r with
  | Err reason => exact ⟨post.1,post.2 sized⟩
  | Ok => exact post

end

open Aeneas Aeneas.Std Result Execution PlanRoom in
/-- Each successful admission stage supplies the history for the next. The
prepared value is exactly the one used by the context and evaluation proofs. -/
theorem checkedPreparation {M : Type} {host : eval.storage.Storage M}
    {m : Execution.Machine} {live : M → List Event → Prop} {word entry header root stride app spot : Usize} {g : Execution.WalkGrowth} {edges : Execution.Growth}
    {initial planned listed ready : M} {prior : List Event} {d : CtxData} {c : Ctx}
    {p : eval.context.Prepared}
    (physical : PlannerHost host m live word entry header root stride app spot g edges)
    (here : live initial prior) (passed : Passed m prior)
    (rep : CtxDataRep d c) (hc : c.Representable)
    (verdict : plan.try_plan host d.program d.annotations initial = ok (.Ok (.Ok ()),planned))
    (lists : plan.input_lists.try_missing_list_fallback host d.program d.annotations planned =
      ok (.Ok none,listed))
    (prepared : eval.context.Prepared.try_new host d.program d.annotations listed =
      ok (.Ok p,ready)) :
    let events := roomEvents d.program d.annotations word entry
    let history := prior ++ events ++ reportStorage d.program d.annotations c.prog c.ann word entry header root stride app spot g edges ++ events ++ events
    live ready history ∧ Passed m history ∧
    plan.plan d.program d.annotations = ok (.Ok (.Ok ())) ∧
    plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none) ∧
    eval.context.Prepared.new d.program d.annotations = ok (.Ok p) ∧
    Accepted c.prog c.ann ∧ ListsNeverMissing c.prog c.ann ∧ c.Fits ∧
    ∃ ctx, eval.context.Ctx.new p d.request = ok ctx ∧ CtxRep ctx d.heap c ∧ WfCtx ctx d.heap := by
  let data : PlanData := ⟨d.program,d.annotations⟩
  have input : PlanRep data c.prog c.ann :=
    ⟨rep.1,rep.2.1,rep.2.2.1,rep.2.2.2.1,rep.2.2.2.2.1⟩
  obtain ⟨r,old,valid⟩ := planRefines data c.prog c.ann input hc.1 hc.2.1
  obtain ⟨first,live1,pass1⟩ :=
    (checked_calls physical here passed input hc.1 hc.2.1).1.success old verdict
  rw [first,ok.injEq] at old
  subst r
  have accepted : Accepted c.prog c.ann := valid.1
  obtain ⟨q,priorList,found⟩ := listsRefines data c.prog c.ann input hc.1 hc.2.1 accepted
  obtain ⟨second,live2,pass2⟩ :=
    (checked_calls physical live1 pass1 input hc.1 hc.2.1).2.1.success priorList lists
  rw [second,ok.injEq] at priorList
  subst q
  obtain ⟨r,make,post⟩ := Encode.newRefines d c rep hc accepted
  obtain ⟨third,live3,pass3⟩ :=
    (checked_calls physical live2 pass2 input hc.1 hc.2.1).2.2.success make prepared
  change eval.context.Prepared.new d.program d.annotations = ok (.Ok p) at third
  rw [third,ok.injEq] at make
  subst r
  exact ⟨live3,pass3,first,second,third,accepted,found.mp rfl,post⟩

open Aeneas Aeneas.Std Result in
/-- A successful planner call establishes room for the program and evidence
used by the runtime. No bound on the width of the machine is needed. -/
theorem admitted_fits {d : PlanData} {c : Ctx} (rep : PlanRep d c.prog c.ann)
    (planned : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (hc : c.Representable) : c.Fits := by
  obtain ⟨r, call, post⟩ := roomRefines d.program d.annotations c.prog c.ann
    rep.1 rep.2.1 rep.2.2.1 rep.2.2.2.1 hc.1 hc.2.1
  cases r with
  | Ok u => exact ⟨post.1, post.2.1, hc.2.2⟩
  | Err s =>
    simp [plan.plan, call, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, ok.injEq] at planned

open Aeneas Aeneas.Std Result in
/-- What the runtime checks before it evaluates: `plan` accepts, no list is missing, and `intake`
takes the request. Then no list is missing in the specification and the request is one of the
plan. -/
theorem admitted_setup {d : PlanData} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (planRep : PlanRep d c.prog c.ann)
    (planned : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (hc : c.Representable)
    (intake : eval.intake.intake ctx heap = ok true) :
    ListsNeverMissing c.prog c.ann ∧ Setup c c.ann := by
  obtain ⟨r, call, post⟩ := planRefines d c.prog c.ann planRep hc.1 hc.2.1
  rw [planned] at call
  obtain rfl := Result.ok_injective call
  have acc : Accepted c.prog c.ann := post.1
  obtain ⟨r2, run, iff⟩ := listsRefines d c.prog c.ann planRep hc.1 hc.2.1 acc
  rw [lists] at run
  obtain rfl := Result.ok_injective run
  have hl : ListsNeverMissing c.prog c.ann := iff.mp rfl
  have pl : Planned c.prog c.ann := { toAccepted := acc, hlists := hl }
  have hc := admitted_fits planRep planned hc
  obtain ⟨b, ib, legal⟩ := Encode.intakeRefines ctx heap c rep wf hc pl
  rw [show eval.intake ctx heap = eval.intake.intake ctx heap from rfl, intake] at ib
  obtain rfl := Result.ok_injective ib
  exact ⟨hl, ⟨pl, rfl, legal.mp rfl⟩⟩

open Aeneas Aeneas.Std Result WP in
/-- The checked call of the runtime after admission: it returns the evaluation with the root
places, or stops for the work of an answer, or reports a refused or unrepresentable push of the
stack below the length of an answer. -/
theorem admitted_runtime {d : PlanData} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (planRep : PlanRep d c.prog c.ann)
    (planned : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap c heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake.intake ctx heap = ok true)
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    (physical : Execution.StackHost host machine initial)
    (width : machine.bits = Usize.numBits) :
    ∃ E, EvalLaw c E ∧
    eval.try_eval_with_roots host ctx heap initial ⦃ r => match r.1 with
      | .Err reason => Execution.StackStop host machine initial E.length reason ∨
          Lemma.Machine.Stopped (Lemma.Machine.machineWork c E) reason
      | .Ok (memo, roots) => ∃ es ps,
        HeapExtends heap r.2 ∧ MemoRep c ctx.program.exprs.nodes.val r.2 memo es ∧
        EvalLaw c es ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2) roots.val ps ∧
        ∀ π, c.RootPlace π ↔ π ∈ ps ⦄ := by
  obtain ⟨-, setup⟩ := admitted_setup planRep planned lists rep wf hc intake
  have hc := admitted_fits planRep planned hc
  obtain ⟨E, hE⟩ := setup.structural.evaluate
  refine ⟨E, hE, spec_mono (checkedRoots physical width rep wf init hc hd setup hE) ?_⟩
  rintro ⟨result, h⟩ post
  cases result with
  | Err reason => exact post
  | Ok pair =>
    obtain ⟨memo, roots⟩ := pair
    obtain ⟨es, ps, -, ext, env, law, places, root⟩ := post
    exact ⟨es, ps, ext, env.2.2.2.2.2.1, law, places, root⟩

open Aeneas Aeneas.Std Result in
/-- `total` of the Rust on the heap of an admitted request: it returns the memo of the answer for
every place of the request, which holds every entry of an evaluation, or stops for the work of the
answer. -/
theorem admitted_total {d : PlanData} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (planRep : PlanRep d c.prog c.ann)
    (planned : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap c heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake.intake ctx heap = ok true) :
    ∃ T, TotalLaw c T ∧ ∃ r h, eval.total ctx heap = ok (r, h) ∧
      match r with
      | .Err reason => Lemma.Machine.Stopped (Lemma.Machine.machineWork c T) reason
      | .Ok memo => ∃ es, MemoRep c ctx.program.exprs.nodes.val h memo es ∧ TotalLaw c es ∧
          ∀ roots, EvalLaw c roots → roots ⊆ es := by
  obtain ⟨-, setup⟩ := admitted_setup planRep planned lists rep wf hc intake
  have hc := admitted_fits planRep planned hc
  obtain ⟨T, hT⟩ := setup.structural.total
  obtain ⟨r, h, run, post⟩ := Lemma.Machine.total_run stepRefines stepCursor_proof determinism
    rep wf init hc hd setup hT
  refine ⟨T, hT, r, h, run, ?_⟩
  cases r with
  | Err reason => exact post
  | Ok memo =>
    obtain ⟨es, env, law, -⟩ := post
    obtain ⟨ss, sweep⟩ := setup.structural.sweep
    exact ⟨es, env.2.2.2.2.2.1, law,
      fun roots hr => List.Subset.trans (hr.in_sweep sweep) (sweep.in_total law)⟩

open Aeneas Aeneas.Std Result in
/-- `query` and `must` of the Rust at a root place, on the memo of `total`: each returns what
`Needed`, `Known` and `Must` say of the place, or stops for its work. -/
def RootDependencies (W : Works) (ctx : eval.context.Ctx) (c : Ctx)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo) : Prop :=
  ∀ (place : eval.outcome.Place) (π : Place),
    PlaceRep ctx.program.exprs.nodes.val heap place π → c.RootPlace π →
    (∃ r next, eval.query ctx heap memo place = ok (r, next) ∧
      match r with
      | .Err reason => Lemma.Machine.Stopped (heap.cells.val.length + W.query c c.ann π) reason
      | .Ok (gn, gk) =>
        (∀ k, Needed c c.ann π k ↔ (decodeGraph gn).Spells k) ∧
        (∀ k, Known c c.ann π k ↔ (decodeGraph gk).Spells k)) ∧
    (∃ r next, eval.must ctx heap memo place = ok (r, next) ∧
      match r with
      | .Err reason => Lemma.Machine.Stopped (heap.cells.val.length + W.must c c.ann π) reason
      | .Ok .All => ∀ k, Must c c.ann π k
      | .Ok (.Keys ks) =>
        (∃ xs, List.Forall₂ (fun i k => PathRep next i.val k) ks.val xs) ∧
        ∀ xs, List.Forall₂ (fun i k => PathRep next i.val k) ks.val xs →
          ∀ k, Must c c.ann π k ↔ k ∈ xs)

open Aeneas Aeneas.Std Result in
/-- `query` and `must` of the Rust answer at every root place on the memo of an answer for every
place of the request, in any heap of the context whose cells are small: the heap that the runtime
keeps after an evaluation and an explanation. -/
theorem rootDependencies : ∀ {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {total : eval.outcome.Memo} {all : List Entry},
    CtxRep ctx heap c → WfCtx ctx heap → CellsSmall heap → c.Fits → c.δ = δRust →
    Setup c c.ann → MemoRep c ctx.program.exprs.nodes.val heap total all → TotalLaw c all →
    RootDependencies rustWorks ctx c heap total := by
  intro ctx heap c total all hrep hwf hsm hrepr hδ hS hmemo hT place π hplace hroot
  have hin : QueryInputs ctx heap c total all place π :=
    ⟨hrep, hwf, hsm, hrepr, hδ, hS, hmemo, hT, hplace, hT.2.1 π (.root hroot)⟩
  have hb : Usize.max + 1 = 2 ^ Usize.numBits := by simp [Usize.max, Usize.numBits]
  constructor
  · obtain ⟨r, next, run, good⟩ := queryCorrect _ _ _ _ _ _ _ hin
    refine ⟨r, next, run, ?_⟩
    cases r with
    | Ok g => exact good
    | Err s =>
      refine ⟨good, ?_⟩
      by_contra h
      obtain ⟨_, h'⟩ := queryWork _ _ _ _ _ _ _ hin (by simp only [rustWorks] at h ⊢; omega) _ _ run
      cases h'
  · obtain ⟨r, next, run, good⟩ := mustCorrect _ _ _ _ _ _ _ hin
    refine ⟨r, next, run, ?_⟩
    cases r with
    | Ok mk =>
      cases mk with
      | All => exact good
      | Keys ks => exact good
    | Err s =>
      refine ⟨good, ?_⟩
      by_contra h
      obtain ⟨_, h'⟩ := mustWork _ _ _ _ _ _ _ hin (by simp only [rustWorks] at h ⊢; omega) _ _ run
      cases h'

open Aeneas Aeneas.Std Result in
/-- Completing a response on the heap `start`, which extends the heap of the evaluation: `total`
returns the memo of every place of the request, or stops for the work of the answer. The root
places and the memo of the evaluation keep their meaning in the heap that it returns, the memo of
`total` holds every entry of the evaluation, the roots are found in it, and `query` and `must`
answer at every root. -/
def CompletesResponse (W : Works) (ctx : eval.context.Ctx) (c : Ctx)
    (start : eval.heap.Heap) (memo : eval.outcome.Memo) (es : List Entry)
    (roots : List eval.outcome.Place) (ps : List Place) : Prop :=
  ∃ T, TotalLaw c T ∧ ∃ r dst, eval.total ctx start = ok (r, dst) ∧
    match r with
    | .Err reason =>
      Lemma.Machine.Stopped (start.cells.val.length + Lemma.Machine.machineWork c T) reason
    | .Ok total => ∃ all, HeapExtends start dst ∧
      MemoRep c ctx.program.exprs.nodes.val dst memo es ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val dst) roots ps ∧
      MemoRep c ctx.program.exprs.nodes.val dst total all ∧ TotalLaw c all ∧ es ⊆ all ∧
      Lemma.Machine.RootLookup ctx dst c roots total all ∧ RootDependencies W ctx c dst total

open Aeneas Aeneas.Std Result WP in
/-- What the runtime does with the memo of a successful checked evaluation: it finds the roots in
it, it explains a root from it, and it completes the response in place, directly or after an
explanation. No size of the heap is a premise. -/
theorem admitted_completion {d : PlanData} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} (planRep : PlanRep d c.prog c.ann)
    (planned : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap c heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake.intake ctx heap = ok true)
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    (physical : Execution.StackHost host machine initial)
    (width : machine.bits = Usize.numBits)
    {memo : eval.outcome.Memo} {roots} {finished : eval.heap.Heap}
    (call : eval.try_eval_with_roots host ctx heap initial = ok (.Ok (memo, roots), finished)) :
    ∃ es ps, EvalLaw c es ∧
      MemoRep c ctx.program.exprs.nodes.val finished memo es ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val finished) roots.val ps ∧
      (∀ π, c.RootPlace π ↔ π ∈ ps) ∧
      Lemma.Machine.RootLookup ctx finished c roots.val memo es ∧
      CompletesResponse rustWorks ctx c finished memo es roots.val ps ∧
      ∀ place π, PlaceRep ctx.program.exprs.nodes.val finished place π → c.RootPlace π →
        ∃ r replay, eval.explain ctx finished memo place = ok (r, replay) ∧
          match r with
          | .Err reason =>
            Lemma.Machine.Stopped (finished.cells.val.length + Lemma.Machine.machineWork c es) reason
          | .Ok xs => ∃ entries,
            List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val replay) xs.val entries ∧
            ExplainLaw c π entries ∧
            CompletesResponse rustWorks ctx c replay memo es roots.val ps := by
  obtain ⟨-, setup⟩ := admitted_setup planRep planned lists rep wf hc intake
  have hc := admitted_fits planRep planned hc
  obtain ⟨E, hE⟩ := setup.structural.evaluate
  have check := checkedRoots physical width rep wf init hc hd setup hE
  rw [call, spec_ok] at check
  obtain ⟨es, ps, order, -, env, law, places, rootsOk⟩ := check
  have first := env.2.2.2.2.2.1
  have complete : ∀ start, HeapExtends finished start →
      WfHeap ctx.program.exprs.nodes.val start → CellsSmall start →
      CompletesResponse rustWorks ctx c start memo es roots.val ps := by
    intro start ext valid small
    have ctxRep := Lemma.Machine.ctxRep_mono ext env.2.1 env.1
    have well := Lemma.Machine.wfCtx_mono ext valid env.2.1
    obtain ⟨T, hT⟩ := setup.structural.total
    obtain ⟨r, dst, run, post⟩ := Lemma.Machine.total_from stepRefines stepCursor_proof
      determinism ctxRep well small hc hd setup hT
    refine ⟨T, hT, r, dst, run, ?_⟩
    cases r with
    | Err reason => exact post
    | Ok total =>
      obtain ⟨all, grow, last, result⟩ := post
      have combined := HeapSpec.heapExtends_trans ext grow
      obtain ⟨ss, sweep⟩ := setup.structural.sweep
      have includes : es ⊆ all := List.Subset.trans (law.in_sweep sweep) (sweep.in_total result)
      have placed := Lists.placesMono combined places
      refine ⟨all, grow, HeapSpec.heapExtends_memo combined first, placed,
        last.2.2.2.2.2.1, result, includes,
        Lemma.Machine.root_lookup last.1 last.2.1 order placed last.2.2.2.2.2.1 ?_,
        rootDependencies last.1 last.2.1 last.2.2.2.2.2.2.2.1 hc hd setup last.2.2.2.2.2.1 result⟩
      intro π root
      obtain ⟨e, found, here⟩ := law.2.1 π root
      exact ⟨e, includes found, here⟩
  refine ⟨es, ps, law, first, places, rootsOk,
    Lemma.Machine.root_lookup env.1 env.2.1 order places first law.2.1,
    complete finished (HeapSpec.heapExtends_refl _) env.2.1.2.2.1 env.2.2.2.2.2.2.2.1, ?_⟩
  intro place π atPlace root
  obtain ⟨⟨r, replay⟩, run, ext, valid, post⟩ := spec_imp_exists
    (Lemma.Machine.explain_eval stepRefines stepCursor_proof determinism env law atPlace
      (law.2.1 π root))
  refine ⟨r, replay, run, ?_⟩
  cases r with
  | Err reason => exact post
  | Ok xs =>
    obtain ⟨small, entries, decoded, explains⟩ := post
    exact ⟨entries, decoded, explains, complete replay ext valid small⟩

end Lemma.Proofs
