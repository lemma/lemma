module
public import Proofs.ExecutionTrace
public import Proofs.Theorems
public import Proofs.Plan.CheckedLoad
public import Proofs.Plan.RowStorage
public import Proofs.Machine.Eval
public import Proofs.Machine.Extend
public import Proofs.Machine.ExplainResume
public import Proofs.Machine.FamilyResponse
public import Proofs.Machine.TotalResponse
public import Proofs.Machine.Response
public import Proofs.ExecutionSchedule
public import Proofs.ExecutionHeap
public import Proofs.ExecutionDeliveryCalls
public import Proofs.ExecutionPath
public import Proofs.ExecutionVetoStep
public import Proofs.VetoConservative
public import Proofs.ExecutionRoots
public import Proofs.Machine.RootRoom
public import Proofs.ExecutionIntake

/-! The calls that the runtime makes (`engine/src/runtime/mod.rs`): `plan`, the list check and
`intake`, then the checked evaluation of the roots, and on its memo `explain`, `total`, `query` and
`must`. They are stated here apart from `Proofs/Theorems.lean` because they speak of the machine
(`Proofs/Machine`). -/

@[expose] public section

open Lemma.Link Lemma.Ir

namespace Lemma.Proofs

/-- The checked root evaluator of the runtime returns an evaluation, stops for the work of the
answer, or reports a refused or unrepresentable root, stack or memo growth. -/
theorem checkedRoots {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {initial : M}
    (physical : Execution.EvalHost host machine initial)
    (width : machine.bits = Aeneas.Std.Usize.numBits) :
    Lemma.Machine.CheckedRoots host machine initial :=
  Lemma.Machine.checked_roots stepRefines stepCursor_proof determinism physical width

open Aeneas Aeneas.Std Execution Lemma.Machine in
/-- An arbitrary caller-supplied stack history needs a resumption law.
For a root call, `StrictVectors.checked_answer` instead derives the live
state from the actual execution. -/
structure StackTotalStorage {M : Type} (host : eval.storage.Storage M)
    (machine : Execution.Machine) (live : M → List Event → Prop) (word entry place : Usize)
    extends TotalStorage host machine live word entry place where
  resume : ∀ {initial prior next stack events}, live initial prior →
    StackHistory host (machine.after prior) initial false next stack events →
    live next (prior ++ events)

open Aeneas Aeneas.Std Execution Lemma.Machine in
def StackTotalStorage.ofVisit {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {live : M → List Event → Prop} {word entry place : Usize}
    (places : PlaceHost host machine live word entry place)
    (strict : StrictHost host machine live)
    (visit : ∀ {state prior}, live state prior → Passed machine prior →
      VisitHost host (machine.after prior) state)
    (resume : ∀ {state prior next stack events tracing}, live state prior →
      StackHistory host (machine.after prior) state tracing next stack events →
      live next (prior ++ events)) :
    StackTotalStorage host machine live word entry place :=
  ⟨TotalStorage.ofVisit places strict visit resume,fun here hist => resume here hist⟩

open Aeneas Aeneas.Std Result WP Execution Lemma.Machine in
/-- Total evaluation can start at the last host of either the root run
or a selected family. The successful memo covers every root evaluation. -/
theorem checkedTotal {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {live : M → List Event → Prop}
    {word entry place cell item : Usize} {initial state : M} {prior events : List Event}
    {stack : eval.stacks.PlaceStack} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo} {base : List Entry}
    (access : StackTotalStorage host machine live word entry place)
    (frames : FrameHost host machine live cell word)
    (entries : FreshHost eval.outcome.Entry host machine live item)
    (width : machine.bits = Usize.numBits) (here : live initial prior)
    (hist : StackHistory host (machine.after prior) initial false state stack events)
    (paid : Passed machine (prior ++ events)) (env : AnswerEnv ctx heap c memo base) :
    ∃ T, TotalLaw c T ∧ eval.try_total host ctx heap state ⦃ r => match r.1 with
      | .Err reason => Stopped (workFromCells c T heap.cells.val.length) reason ∨
          ExplainFailure machine (prior ++ events) reason
      | .Ok table => HeapExtends heap r.2 ∧ ∃ es, AnswerEnv ctx r.2 c table es ∧ TotalLaw c es ∧
          ∀ roots, EvalLaw c roots → roots ⊆ es ⦄ := by
  obtain ⟨rep,wf,fits,precision,setup,_,_,small,_⟩ := env
  obtain ⟨T,law⟩ := setup.structural.total
  refine ⟨T,law,spec_mono (checked_total_from stepRefines stepCursor_proof determinism
    access.toTotalStorage frames entries width (access.resume here hist) paid rep wf small fits precision setup law) ?_⟩
  rintro ⟨result,out⟩ post
  cases result with
  | Err => exact post
  | Ok =>
    obtain ⟨ext,⟨es,valid,total⟩,_⟩ := post
    obtain ⟨ss,sweep⟩ := setup.structural.sweep
    exact ⟨ext,es,valid,total,fun roots hr => List.Subset.trans (hr.in_sweep sweep) (sweep.in_total total)⟩

open Aeneas Aeneas.Std Result WP Execution Lemma.Machine in
/-- With room for the total traversal, every stop identifies a refused
allocation after the history already consumed by the response. -/
theorem checkedTotal_space {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {live : M → List Event → Prop}
    {word entry place cell item : Usize} {initial state : M} {prior events : List Event}
    {stack : eval.stacks.PlaceStack} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo} {base : List Entry}
    (access : StackTotalStorage host machine live word entry place)
    (frames : FrameHost host machine live cell word)
    (entries : FreshHost eval.outcome.Entry host machine live item)
    (width : machine.bits = Usize.numBits) (here : live initial prior)
    (hist : StackHistory host (machine.after prior) initial false state stack events)
    (paid : Passed machine (prior ++ events)) (env : AnswerEnv ctx heap c memo base)
    {T : List Entry} (law : TotalLaw c T) (size : item.val ≤ 32)
    (room : TotalRoom host machine c T (workFromCells c T heap.cells.val.length)) :
    eval.try_total host ctx heap state ⦃ r => match r.1 with
      | .Err reason => reason = .Refused ∧ ∃ before bytes, prior ++ events <+: before ∧
          Passed machine before ∧ bytes < 2 ^ (machine.bits - 1) ∧ machine.grants before bytes = false
      | .Ok table => TotalResult ctx r.2 c table heap ∧
          TotalContinuation host machine live state (prior ++ events) ctx heap table r.2 ⦄ := by
  obtain ⟨rep,wf,fits,precision,setup,_,_,small,_⟩ := env
  refine spec_mono (checked_total_resume stepRefines stepCursor_proof determinism
    access.toTotalStorage frames entries width (access.resume here hist) paid rep wf small fits precision setup law) ?_
  rintro ⟨result,out⟩ post
  cases result with
  | Err reason =>
    have refused := (post.2 room size).1
    subst reason
    refine ⟨rfl,?_⟩
    rcases post.1 with limit | failed
    · exact absurd limit.1 (by intro eq; cases eq)
    exact failed.first_refused paid
  | Ok => exact post

open Aeneas Aeneas.Std Result WP Execution Lemma.Machine in
/-- Granting the allocations that fit the layout of the machine, at the histories that extend
this response and passed, suffices. No condition is needed on a history that does not extend the
prefix or did not pass, or on a size that the machine cannot lay out. The premise still ranges
over more than the requests of this run: the stop of the total evaluation
(`checkedTotal_space`) names a history and a size, not the call that asks for it. -/
theorem checkedTotal_returns_passed {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {live : M → List Event → Prop}
    {word entry place cell item : Usize} {initial state : M} {prior events : List Event}
    {stack : eval.stacks.PlaceStack} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo} {base : List Entry}
    (access : StackTotalStorage host machine live word entry place)
    (frames : FrameHost host machine live cell word)
    (entries : FreshHost eval.outcome.Entry host machine live item)
    (width : machine.bits = Usize.numBits) (here : live initial prior)
    (hist : StackHistory host (machine.after prior) initial false state stack events)
    (paid : Passed machine (prior ++ events)) (env : AnswerEnv ctx heap c memo base)
    {T : List Entry} (law : TotalLaw c T) (size : item.val ≤ 32)
    (room : TotalRoom host machine c T (workFromCells c T heap.cells.val.length))
    (grant : ∀ history bytes, prior ++ events <+: history → Passed machine history →
      bytes < 2 ^ (machine.bits - 1) → machine.grants history bytes = true) :
    ∃ table out, eval.try_total host ctx heap state = ok (.Ok table,out) ∧
      HeapExtends heap out ∧ ∃ es, AnswerEnv ctx out c table es ∧ TotalLaw c es ∧
      (∀ roots, EvalLaw c roots → roots ⊆ es) ∧
      ∃ next history, eval.total_with_host host ctx heap state = ok (.Ok (table,next),out) ∧
        prior ++ events <+: history ∧ live next history ∧ Passed machine history ∧
        ∀ root π, PlaceRep ctx.program.exprs.nodes.val out root π → HasEntry es π →
          ExplainFrom host machine next history ctx out c table es root π ∧
          ∀ {index result : Usize},
            ExplanationHost host (machine.after history) next
              (fun s xs => live s (history ++ xs)) index result →
            VisitRoom host (machine.after history) next c es
              (out.cells.val.length + machineWork c es) →
            ∃ xs replay, eval.try_explain host ctx out table root next = ok (.Ok xs,replay) ∧
              HeapExtends out replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
              ExplanationOk host (machine.after history) next (fun s xs => live s (history ++ xs))
                index.val result.val ctx c table es π replay xs := by
  obtain ⟨⟨decision,out⟩,call,post⟩ := spec_imp_exists (checkedTotal_space access frames entries
    width here hist paid env law size room)
  cases decision with
  | Err =>
    obtain ⟨_,history,bytes,pre,passed,fits,denied⟩ := post
    have yes := grant history bytes pre passed fits
    simp [yes] at denied
  | Ok table =>
    obtain ⟨⟨ext,⟨es,valid,total⟩,_⟩,next,history,terminal,pre,alive,pass⟩ := post
    obtain ⟨ss,sweep⟩ := env.2.2.2.2.1.structural.sweep
    refine ⟨table,out,call,ext,es,valid,total,?_,next,history,terminal,pre,alive,pass,?_⟩
    · exact fun roots hr => List.Subset.trans (hr.in_sweep sweep) (sweep.in_total total)
    intro root π rep member
    constructor
    · obtain ⟨_,_,_,_,checked⟩ := spec_imp_exists (explain_answer stepRefines stepCursor_proof
        determinism valid total.placedIn rep member)
      exact checked.from_prefix host next pass width
    · intro index result physical enough
      exact explain_after_passed stepRefines stepCursor_proof determinism valid total.placedIn
        rep member physical width pass enough
        (fun h bytes ext passed fits => grant h bytes (pre.trans ext) passed fits)

open Aeneas Aeneas.Std Result WP Execution Lemma.Machine in
/-- Granting all allocations after this response suffices. No condition
is needed on histories that do not extend its prefix. -/
theorem checkedTotal_returns {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {live : M → List Event → Prop}
    {word entry place cell item : Usize} {initial state : M} {prior events : List Event}
    {stack : eval.stacks.PlaceStack} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo} {base : List Entry}
    (access : StackTotalStorage host machine live word entry place)
    (frames : FrameHost host machine live cell word)
    (entries : FreshHost eval.outcome.Entry host machine live item)
    (width : machine.bits = Usize.numBits) (here : live initial prior)
    (hist : StackHistory host (machine.after prior) initial false state stack events)
    (paid : Passed machine (prior ++ events)) (env : AnswerEnv ctx heap c memo base)
    {T : List Entry} (law : TotalLaw c T) (size : item.val ≤ 32)
    (room : TotalRoom host machine c T (workFromCells c T heap.cells.val.length))
    (grant : ∀ history bytes, prior ++ events <+: history → machine.grants history bytes = true) :
    ∃ table out, eval.try_total host ctx heap state = ok (.Ok table,out) ∧
      HeapExtends heap out ∧ ∃ es, AnswerEnv ctx out c table es ∧ TotalLaw c es ∧
      (∀ roots, EvalLaw c roots → roots ⊆ es) ∧
      ∃ next history, eval.total_with_host host ctx heap state = ok (.Ok (table,next),out) ∧
        prior ++ events <+: history ∧ live next history ∧ Passed machine history ∧
        ∀ root π, PlaceRep ctx.program.exprs.nodes.val out root π → HasEntry es π →
          ExplainFrom host machine next history ctx out c table es root π ∧
          ∀ {index result : Usize},
            ExplanationHost host (machine.after history) next
              (fun s xs => live s (history ++ xs)) index result →
            VisitRoom host (machine.after history) next c es
              (out.cells.val.length + machineWork c es) →
            ∃ xs replay, eval.try_explain host ctx out table root next = ok (.Ok xs,replay) ∧
              HeapExtends out replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
              ExplanationOk host (machine.after history) next (fun s xs => live s (history ++ xs))
                index.val result.val ctx c table es π replay xs :=
  checkedTotal_returns_passed access frames entries width here hist paid env law size room
    (fun history bytes pre _ _ => grant history bytes pre)

open Aeneas Aeneas.Std Result WP in
/-- The extra paths stored by an input contribute to the index charge.
The number of entries and the number of pending frames are unchanged. -/
theorem checkedRoots_growth_from {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {initial : M}
    (physical : Execution.EvalHost host machine initial)
    (width : machine.bits = Usize.numBits)
    (stride : ∀ {state s events} {b : Execution.Buffer},
      Execution.StackHistory host machine initial false state s events →
      b.At host state s.items s.top machine events → b.stride.val ≤ 24)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (small : CellsSmall heap)
    (hc : c.Fits) (hd : c.δ = δRust) (setup : Setup c c.ann) (law : EvalLaw c E)
    (layout : Execution.StepLayout machine.bits E (Lemma.Machine.workFromCells c E heap.cells.val.length))
    (work : 64 * Lemma.Machine.workFromCells c E heap.cells.val.length < 2 ^ machine.bits) :
    eval.evaluate_reserved host ctx heap initial ⦃ r => match r.1 with
      | .Err reason => reason = .Refused ∧ ((∃ state s events, ∃ b : Execution.Buffer,
          Execution.StackHistory host machine initial false state s events ∧
          b.At host state s.items s.top machine events ∧
          s.top.val < E.length ∧ b.capacity.val < s.top.val+1 ∧
          machine.grants (events ++ [.index (s.top.val+1)]) ((s.top.val+1)*b.stride.val) = false) ∨
          (∃ state s events next n writes,
            Execution.StackHistory host machine initial false state s events ∧
            n ≤ max E.length (Lemma.Machine.rootMembers c) ∧
            Execution.MemoAction host machine state events next n writes (some reason) ∧
            ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
              machine.grants (events ++ before) bytes = false) ∨
          ∃ state s events next n writes,
            Execution.StackHistory host machine initial false state s events ∧
            n ≤ Lemma.Machine.workFromCells c E heap.cells.val.length ∧
            (∃ e ∈ E, Execution.StepAction host machine state events next e.place n writes (some reason)) ∧
            ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
              machine.grants (events ++ before) bytes = false)
      | .Ok (memo, roots) => ∃ es ps,
          Lemma.Machine.AnswerEnv ctx r.2 c memo es ∧ EvalLaw c es ∧
          List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2) roots.val ps ∧
          ∀ π, c.RootPlace π ↔ π ∈ ps ⦄ := by
  have empty : Execution.Passed machine [] := by simp [Execution.Passed]
  refine spec_mono (Lemma.Machine.checked_roots_history stepRefines stepCursor_proof
    determinism empty physical width rep wf small hc hd setup law) ?_
  have usual : 64 * Lemma.Machine.machineWork c E < 2 ^ machine.bits := by
    unfold Lemma.Machine.workFromCells at work
    omega
  rintro ⟨result,h⟩ post
  cases result with
  | Ok pair =>
    obtain ⟨_,es,ps,-,-,facts⟩ := post
    exact ⟨es,ps,facts⟩
  | Err reason =>
    rcases post with ⟨failed | memo | inspection,_⟩ | indices
    · change Execution.StackStop host machine initial E.length reason at failed
      have length : 64 * E.length < 2 ^ machine.bits := by
        unfold Lemma.Machine.machineWork Lemma.Machine.answerWork at usual
        omega
      refine And.imp_right Or.inl (failed.refused (by omega) ?_)
      intro state s events b hist observed
      have small := Nat.mul_le_mul_left E.length (stride hist observed)
      have half : 2 ^ machine.bits = 2 ^ (machine.bits - 1) * 2 := by
        have positive := machine.positive
        rw [← Nat.pow_succ]
        congr 1
        omega
      omega
    · obtain ⟨fits,minRoom⟩ := Lemma.Machine.memo_work_fits width usual
      exact And.imp_right (Or.inr ∘ Or.inl) (memo.refused fits minRoom)
    · exact And.imp_right (Or.inr ∘ Or.inr) (inspection.refused layout)
    · rw [width] at work
      exact absurd work (Lemma.Machine.stopFor_of_stopped indices).2

open Aeneas Aeneas.Std Result WP in
/-- A pending frame consists of three machine words. If the work of evaluation fits,
checked root, stack, memo and expression storage can stop only on refusal. -/
theorem checkedRoots_growth {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {initial : M}
    (physical : Execution.EvalHost host machine initial)
    (width : machine.bits = Usize.numBits)
    (stride : ∀ {state s events} {b : Execution.Buffer},
      Execution.StackHistory host machine initial false state s events →
      b.At host state s.items s.top machine events → b.stride.val ≤ 24)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap c heap)
    (hc : c.Fits) (hd : c.δ = δRust) (setup : Setup c c.ann) (law : EvalLaw c E)
    (layout : Execution.StepLayout machine.bits E (Lemma.Machine.machineWork c E))
    (work : 64 * Lemma.Machine.machineWork c E < 2 ^ machine.bits) :
    eval.evaluate_reserved host ctx heap initial ⦃ r => match r.1 with
      | .Err reason => reason = .Refused ∧ ((∃ state s events, ∃ b : Execution.Buffer,
          Execution.StackHistory host machine initial false state s events ∧
          b.At host state s.items s.top machine events ∧
          s.top.val < E.length ∧ b.capacity.val < s.top.val+1 ∧
          machine.grants (events ++ [.index (s.top.val+1)]) ((s.top.val+1)*b.stride.val) = false) ∨
          (∃ state s events next n writes,
            Execution.StackHistory host machine initial false state s events ∧
            n ≤ max E.length (Lemma.Machine.rootMembers c) ∧
            Execution.MemoAction host machine state events next n writes (some reason) ∧
            ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
              machine.grants (events ++ before) bytes = false) ∨
          ∃ state s events next n writes,
            Execution.StackHistory host machine initial false state s events ∧
            n ≤ Lemma.Machine.machineWork c E ∧
            (∃ e ∈ E, Execution.StepAction host machine state events next e.place n writes (some reason)) ∧
            ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
              machine.grants (events ++ before) bytes = false)
      | .Ok (memo, roots) => ∃ es ps,
          Lemma.Machine.AnswerEnv ctx r.2 c memo es ∧ EvalLaw c es ∧
          List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2) roots.val ps ∧
          ∀ π, c.RootPlace π ↔ π ∈ ps ⦄ := by
  simpa only [Lemma.Machine.workFromCells_initial E init] using
    checkedRoots_growth_from physical width stride rep wf init.2 hc hd setup law
      (by rwa [Lemma.Machine.workFromCells_initial E init])
      (by rwa [Lemma.Machine.workFromCells_initial E init])

open Aeneas Aeneas.Std Result WP Execution PathsSpec Lemma.Machine in
/-- The runtime returns the intake decision first. Only an accepted
request proceeds to the root and family runs and their explanations. -/
def CheckedResponse {M : Type} {host : eval.storage.Storage M}
    {m : Execution.Machine} {live : M → List Event → Prop}
    (b : IntakeHost host m live) (state : M) (prior : List Event)
    (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) : Prop :=
    eval.try_intake host ctx heap state ⦃ r => match r.1 with
      | .Err reason => IntakeStop b state prior r.2 reason
      | .Ok accepted => (accepted = true ↔ c.Intake) ∧ ∃ history,
          IntakeHistory b state prior r.2 history ∧ (accepted = true →
          ∃ E n, EvalLaw c E ∧ ctx.root_count = ok n ∧ n.val = rootMembers c ∧
          ∃ slots : RootBuffers, slots.At host m live r.2 history heap (rootMembers c) ∧
            let events := history ++ slots.events heap (rootMembers c)
            heap.try_root_space host n r.2 ⦃ t => t.2.1 = heap ∧ match t.1 with
              | .Err reason => PlanRoom.GrowthStop m events reason ∧
                  eval.try_eval_with_roots host ctx heap r.2 = ok (.Err reason,heap)
              | .Ok _ => eval.try_eval_with_roots host ctx heap r.2 =
                  eval.evaluate_reserved host ctx heap t.2.2 ∧
                live t.2.2 events ∧ Passed m events ∧
                RootBacking host r.2 t.2.2 heap (heap.cells.val.length + rootMembers c + 1)
                  slots.available slots.headers slots.capacity ∧
                RootRun host m t.2.2 events ctx heap c E ∧
                ExplainsRoots host m t.2.2 events ctx heap c ∧
                SelectsFamily host m t.2.2 events ctx heap c ⦄) ⦄

open Aeneas Aeneas.Std Result WP Execution PathsSpec Lemma.Machine in
/-- Intake and checked root evaluation share a host after input delivery. Rejection
finishes at intake. The root evaluator starts after the last successful
heap reservation, even when some vectors already had enough capacity. -/
theorem checkedEvaluation {M : Type} {host : eval.storage.Storage M}
    {m : Execution.Machine} {live : M → List Event → Prop} {state : M} {prior : List Event}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (b : IntakeHost host m live) (here : live state prior) (passed : Passed m prior)
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap)
    (hc : c.Fits) (hd : c.δ = δRust) (plan : Planned c.prog c.ann)
    (paths : RequestPaths heap)
    (input : 4 * heap.cells.val.length < 2 ^ (m.bits - 1))
    (members : 4 * rootMembers c < 2 ^ (m.bits - 1))
    (buffers : ∀ {s events}, IntakeHistory b state prior s events →
      ∃ slots : RootBuffers, slots.At host m live s events heap (rootMembers c))
    (physical : ∀ {s events}, live s events → Passed m events → EvalHost host (m.after events) s) :
    CheckedResponse b state prior ctx heap c := by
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
    obtain ⟨n,get,eq,_,reserve⟩ :=
      paths.reserve_roots rep setup b.width steps.current.1 steps.current.2 input members backing
    obtain ⟨⟨choice,h,next⟩,reserveCall,same,post⟩ := spec_imp_exists reserve
    change h = heap at same
    subst h
    refine ⟨E,n,law,get,eq,slots,backing,?_⟩
    rw [reserveCall,spec_ok]
    refine ⟨rfl,?_⟩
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
      exact ⟨alive,okEvents,backed,run,run.explain b.width stepRefines stepCursor_proof determinism,
        run.select b.width stepRefines stepCursor_proof determinism⟩

open Aeneas Aeneas.Std Result WP Execution PathsSpec Lemma.Machine in
/-- Start intake with the heap, request, host state and allocation history
of a successful input delivery. Unused and aliased paths are permitted. -/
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
    (members : 4 * rootMembers c < 2 ^ (m.bits - 1))
    (buffers : ∀ {s events}, IntakeHistory b next history s events →
      ∃ slots : RootBuffers, slots.At host m live s events heap (rootMembers c))
    (physical : ∀ {s events}, live s events → Passed m events → EvalHost host (m.after events) s) :
    prior <+: history ∧ CheckedResponse b next history ctx heap c := by
  obtain ⟨sub,here,paid,data,rep,wf⟩ := receipt.valid meaning prog sizes ann code anns tables
  exact ⟨sub,checkedEvaluation b here paid rep wf hc hd plan data.toRequestPaths data.size
    members buffers physical⟩

open Aeneas Aeneas.Std Result WP Execution PathsSpec Lemma.Machine in
/-- The actual path heap determines the room needed for the root cells. If the work and layouts
fit and the host grants the requests that this run makes, all three calls return. The requests are
named by the calls that make them, at the histories that granted calls reach: the writes of each
action of intake (`intakeGrants`), the reservation of the root cells at the history at which
intake ends (`rootGrants`), and after that reservation the requests of the checked evaluation of
the roots (`runGrants`, `RunGranted`). `IntakeHistory` and `StackHistory` hold for every sequence
of such calls, so the premises cover the requests of each of them, of which this run is one. No
decision of the host on a history that no such sequence reaches, or on a size that no such call
asks, is a premise. -/
theorem checkedEvaluation_returns_requests {M : Type} {host : eval.storage.Storage M}
    {m : Execution.Machine} {live : M → List Event → Prop} {state : M} {prior : List Event}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (b : IntakeHost host m live) (here : live state prior) (passed : Passed m prior)
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap)
    (hc : c.Fits) (hd : c.δ = δRust) (setup : Setup c c.ann) (law : EvalLaw c E)
    (paths : RequestPaths heap)
    (room : (heap.cells.val.length + rootMembers c + 1) * 96 < 2 ^ (m.bits - 1))
    (layout : StepLayout m.bits E (workFromCells c E heap.cells.val.length))
    (work : 64 * workFromCells c E heap.cells.val.length < 2 ^ m.bits)
    (space : ∀ {s events next writes result}, IntakeHistory b state prior s events →
      IntakeAction b s events next writes result → Addressable m.bits writes)
    (buffers : ∀ {s events}, IntakeHistory b state prior s events →
      ∃ slots : RootBuffers, slots.At host m live s events heap (rootMembers c))
    (physical : ∀ {s events}, live s events → Passed m events → EvalHost host (m.after events) s)
    (stride : ∀ {s prior t stack events} {frame : Buffer}, live s prior →
      StackHistory host (m.after prior) s false t stack events →
      frame.At host t stack.items stack.top (m.after prior) events → frame.stride.val ≤ 24)
    (intakeGrants : ∀ {s events next writes result}, IntakeHistory b state prior s events →
      IntakeAction b s events next writes result → Granted (m.after events) writes)
    (rootGrants : ∀ {s events} {slots : RootBuffers}, IntakeHistory b state prior s events →
      slots.At host m live s events heap (rootMembers c) →
      Granted (m.after events) (slots.events heap (rootMembers c)))
    (runGrants : ∀ {s events n next} {slots : RootBuffers},
      IntakeHistory b state prior s events →
      slots.At host m live s events heap (rootMembers c) →
      heap.try_root_space host n s = ok (.Ok (),heap,next) →
      RunGranted host (m.after (events ++ slots.events heap (rootMembers c))) next E E.length
        (max E.length (rootMembers c)) (workFromCells c E heap.cells.val.length) false) :
    ∃ s history n next memo roots h es ps,
      eval.try_intake host ctx heap state = ok (.Ok true,s) ∧
      IntakeHistory b state prior s history ∧ ctx.root_count = ok n ∧ n.val = rootMembers c ∧
      heap.try_root_space host n s = ok (.Ok (),heap,next) ∧
      eval.try_eval_with_roots host ctx heap s = ok (.Ok (memo,roots),h) ∧
      eval.evaluate_reserved host ctx heap next = ok (.Ok (memo,roots),h) ∧
      (∃ (slots : RootBuffers), ∃ start final visits,
        slots.At host m live s history heap (rootMembers c) ∧
        let priorEvents := history ++ slots.events heap (rootMembers c)
        live next priorEvents ∧ Passed m priorEvents ∧ eval.stacks.PlaceStack.new = ok start ∧
        eval.evaluate_roots (eval.stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
          ctx heap ⟨start,next⟩ = ok (.Ok (memo,roots),h,final) ∧
        StackHistory host (m.after priorEvents) next false final.host final.stack visits ∧
        Passed m (priorEvents ++ visits)) ∧
      AnswerEnv ctx h c memo es ∧ EvalLaw c es ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) roots.val ps ∧
      ∀ π, c.RootPlace π ↔ π ∈ ps := by
  obtain ⟨accepted,s,history,check,valid,steps,active,okInput⟩ :=
    intake_completes_requests b here passed rep wf setup.planned space intakeGrants
  obtain rfl := valid.mpr setup.intake
  obtain ⟨slots,backing⟩ := buffers steps
  obtain ⟨n,next,get,eq,reserve,alive,okHeap,_⟩ :=
    paths.roots_granted_for rep setup b.width active okInput room backing
      (rootGrants steps backing)
  have granted := runGrants steps backing reserve
  obtain ⟨⟨decision,h⟩,call,post⟩ := spec_imp_exists
    (checkedRoots_growth_from (physical alive okHeap) b.width (fun hist obs => stride alive hist obs)
      rep wf paths.small hc hd setup law layout work)
  cases decision with
  | Err reason =>
    obtain ⟨_,denial⟩ := post
    rcases denial with ⟨_,_,_,_,hist,seen,lt,grow,no⟩ |
      ⟨_,_,_,_,_,_,hist,le,act,before,bytes,after,split,no⟩ |
      ⟨_,_,_,_,_,_,hist,le,act,before,bytes,after,split,no⟩
    · exact absurd ((granted.stack hist seen lt grow).symm.trans no) (by decide)
    · exact absurd ((granted.memo hist le act before bytes after split).symm.trans no) (by decide)
    · exact absurd ((granted.step hist le act before bytes after split).symm.trans no) (by decide)
  | Ok pair =>
    obtain ⟨memo,roots⟩ := pair
    obtain ⟨es,ps,facts⟩ := post
    refine ⟨s,history,n,next,memo,roots,h,es,ps,check,steps,get,eq,reserve,?_,call,?_,facts⟩
    · simp [eval.try_eval_with_roots,get,reserve,core.result.Result.Insts.CoreOpsTry.branch,call]
    have run := checked_roots_history stepRefines stepCursor_proof determinism okHeap
      (physical alive okHeap) b.width rep wf paths.small hc hd setup law
    unfold RootRun at run
    rw [call,spec_ok] at run
    obtain ⟨start,final,visits,new,execution,hist,paid⟩ := run.1
    exact ⟨slots,start,final,visits,backing,alive,okHeap,new,execution,hist,paid⟩

open Aeneas Aeneas.Std Result WP Execution PathsSpec Lemma.Machine in
/-- The actual path heap determines the room needed for the root cells.
If the work and layouts fit and every request is granted, all three calls
return. For encoded inputs `root_return_room` supplies the root layout and index bounds.
Additional layouts apply to reached inspections and literals. -/
theorem checkedEvaluation_returns {M : Type} {host : eval.storage.Storage M}
    {m : Execution.Machine} {live : M → List Event → Prop} {state : M} {prior : List Event}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (b : IntakeHost host m live) (here : live state prior) (passed : Passed m prior)
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap)
    (hc : c.Fits) (hd : c.δ = δRust) (setup : Setup c c.ann) (law : EvalLaw c E)
    (paths : RequestPaths heap)
    (room : (heap.cells.val.length + rootMembers c + 1) * 96 < 2 ^ (m.bits - 1))
    (layout : StepLayout m.bits E (workFromCells c E heap.cells.val.length))
    (work : 64 * workFromCells c E heap.cells.val.length < 2 ^ m.bits)
    (space : ∀ {s events next writes result}, IntakeHistory b state prior s events →
      IntakeAction b s events next writes result → Addressable m.bits writes)
    (buffers : ∀ {s events}, IntakeHistory b state prior s events →
      ∃ slots : RootBuffers, slots.At host m live s events heap (rootMembers c))
    (physical : ∀ {s events}, live s events → Passed m events → EvalHost host (m.after events) s)
    (stride : ∀ {s prior t stack events} {frame : Buffer}, live s prior →
      StackHistory host (m.after prior) s false t stack events →
      frame.At host t stack.items stack.top (m.after prior) events → frame.stride.val ≤ 24)
    (grants : ∀ history bytes, m.grants history bytes = true) :
    ∃ s history n next memo roots h es ps,
      eval.try_intake host ctx heap state = ok (.Ok true,s) ∧
      IntakeHistory b state prior s history ∧ ctx.root_count = ok n ∧ n.val = rootMembers c ∧
      heap.try_root_space host n s = ok (.Ok (),heap,next) ∧
      eval.try_eval_with_roots host ctx heap s = ok (.Ok (memo,roots),h) ∧
      eval.evaluate_reserved host ctx heap next = ok (.Ok (memo,roots),h) ∧
      (∃ (slots : RootBuffers), ∃ start final visits,
        slots.At host m live s history heap (rootMembers c) ∧
        let priorEvents := history ++ slots.events heap (rootMembers c)
        live next priorEvents ∧ Passed m priorEvents ∧ eval.stacks.PlaceStack.new = ok start ∧
        eval.evaluate_roots (eval.stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
          ctx heap ⟨start,next⟩ = ok (.Ok (memo,roots),h,final) ∧
        StackHistory host (m.after priorEvents) next false final.host final.stack visits ∧
        Passed m (priorEvents ++ visits)) ∧
      AnswerEnv ctx h c memo es ∧ EvalLaw c es ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) roots.val ps ∧
      ∀ π, c.RootPlace π ↔ π ∈ ps :=
  checkedEvaluation_returns_requests b here passed rep wf hc hd setup law paths room layout work
    space buffers physical stride (fun _ _ => granted_of_all grants _ _)
    (fun _ _ => granted_of_all grants _ _)
    (fun _ _ _ => RunGranted.of_all (fun _ _ => grants _ _))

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
  have hl : ListsNeverMissing c.prog c.ann := iff.1.mp rfl
  have pl : Planned c.prog c.ann := { toAccepted := acc, hlists := hl }
  have hc := admitted_fits planRep planned hc
  obtain ⟨b, ib, legal⟩ := Encode.intakeRefines ctx heap c rep wf hc pl
  rw [show eval.intake ctx heap = eval.intake.intake ctx heap from rfl, intake] at ib
  obtain rfl := Result.ok_injective ib
  exact ⟨hl, ⟨pl, rfl, legal.mp rfl⟩⟩

open Aeneas Aeneas.Std Result WP in
/-- The checked call of the runtime after admission: it returns the evaluation with the root
places, or stops for the work of an answer, or reports a refused or unrepresentable growth of the
stack or memo. -/
theorem admitted_runtime {d : PlanData} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (planRep : PlanRep d c.prog c.ann)
    (planned : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap c heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake.intake ctx heap = ok true)
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    (physical : Execution.EvalHost host machine initial)
    (width : machine.bits = Usize.numBits) :
    ∃ E, EvalLaw c E ∧
    eval.evaluate_reserved host ctx heap initial ⦃ r => match r.1 with
      | .Err reason => Lemma.Machine.RootStop host machine initial c E reason ∨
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
`GuardedDemand`, `Known` and `RequiredKey` say of the place, or stops for its work. -/
def RootDependencies (W : Works) (ctx : eval.context.Ctx) (c : Ctx)
    (heap : eval.heap.Heap) (memo : eval.outcome.Memo) : Prop :=
  ∀ (place : eval.outcome.Place) (π : Place),
    PlaceRep ctx.program.exprs.nodes.val heap place π → c.RootPlace π →
    (∃ r next, eval.query ctx heap memo place = ok (r, next) ∧
      match r with
      | .Err reason => Lemma.Machine.Stopped (heap.cells.val.length + W.query c c.ann π) reason
      | .Ok (gn, gk) =>
        (∀ k, GuardedDemand c c.ann π Set.univ k ↔ (decodeGraph gn).Spells k) ∧
        (∀ k, Known c c.ann π k ↔ (decodeGraph gk).Spells k)) ∧
    (∃ r next, eval.must ctx heap memo place = ok (r, next) ∧
      match r with
      | .Err reason => Lemma.Machine.Stopped (heap.cells.val.length + W.must c c.ann π) reason
      | .Ok .All => ∀ k, RequiredKey c c.ann π k
      | .Ok (.Keys ks) =>
        (∃ xs, List.Forall₂ (fun i k => PathRep next i.val k) ks.val xs) ∧
        ∀ xs, List.Forall₂ (fun i k => PathRep next i.val k) ks.val xs →
          xs.Pairwise Key.Before ∧ ∀ k, RequiredKey c c.ann π k ↔ k ∈ xs)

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
    | Ok g =>
      obtain ⟨gn, gk⟩ := g
      exact ⟨good.1, good.2.1⟩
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
    (physical : Execution.EvalHost host machine initial)
    (width : machine.bits = Usize.numBits)
    {memo : eval.outcome.Memo} {roots} {finished : eval.heap.Heap}
    (call : eval.evaluate_reserved host ctx heap initial = ok (.Ok (memo, roots), finished)) :
    ∃ es ps, EvalLaw c es ∧
      MemoRep c ctx.program.exprs.nodes.val finished memo es ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val finished) roots.val ps ∧
      (∀ π, c.RootPlace π ↔ π ∈ ps) ∧
      Lemma.Machine.RootLookup ctx finished c roots.val memo es ∧
      CompletesResponse rustWorks ctx c finished memo es roots.val ps ∧
      ∀ place π, PlaceRep ctx.program.exprs.nodes.val finished place π → c.RootPlace π →
        ∃ r replay, eval.explain ctx finished memo place = ok (r, replay) ∧
          Lemma.Machine.outputCount r ≤ es.length ∧
          Lemma.Machine.CheckedExplanation ctx finished c memo es place π
            (finished.cells.val.length + Lemma.Machine.machineWork c es) ∧
          match r with
          | .Err reason =>
            Lemma.Machine.Stopped (finished.cells.val.length + Lemma.Machine.machineWork c es) reason
          | .Ok xs => ∃ entries,
            List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val replay) xs.val entries ∧
            ExplainLaw c π entries ∧ entries.Sublist es ∧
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
  obtain ⟨⟨r, replay⟩, run, ⟨ext, valid, post⟩, count, checked⟩ := spec_imp_exists
    (Lemma.Machine.explain_eval stepRefines stepCursor_proof determinism env law atPlace
      (law.2.1 π root))
  refine ⟨r, replay, run, count, checked, ?_⟩
  cases r with
  | Err reason => exact post
  | Ok xs =>
    obtain ⟨small, entries, decoded, explains, inOrder⟩ := post
    exact ⟨entries, decoded, explains, inOrder, complete replay ext valid small⟩

end Lemma.Proofs
