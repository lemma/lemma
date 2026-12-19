module
public import Proofs.Theorems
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

open Aeneas Aeneas.Std Result in
/-- What the runtime checks before it evaluates: `plan` accepts, no list is missing, and `intake`
takes the request. Then no list is missing in the specification and the request is one of the
plan. -/
theorem admitted_setup {d : PlanData} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (planRep : PlanRep d c.prog c.ann)
    (planned : plan.plan d.program d.annotations = ok (.Ok ()))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok none)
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
    (planned : plan.plan d.program d.annotations = ok (.Ok ()))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok none)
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
    (planned : plan.plan d.program d.annotations = ok (.Ok ()))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok none)
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap c heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake.intake ctx heap = ok true) :
    ∃ T, TotalLaw c T ∧ ∃ r h, eval.total ctx heap = ok (r, h) ∧
      match r with
      | .Err reason => Lemma.Machine.Stopped (Lemma.Machine.machineWork c T) reason
      | .Ok memo => ∃ es, MemoRep c ctx.program.exprs.nodes.val h memo es ∧ TotalLaw c es ∧
          ∀ roots, EvalLaw c roots → roots ⊆ es := by
  obtain ⟨-, setup⟩ := admitted_setup planRep planned lists rep wf hc intake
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
theorem rootDependencies : ∃ q m, ∀ {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {total : eval.outcome.Memo} {all : List Entry},
    CtxRep ctx heap c → WfCtx ctx heap → CellsSmall heap → c.Representable → c.δ = δRust →
    Setup c c.ann → MemoRep c ctx.program.exprs.nodes.val heap total all → TotalLaw c all →
    RootDependencies (rustWorks q m) ctx c heap total := by
  obtain ⟨q, hq⟩ := queryWork
  obtain ⟨m, hm⟩ := mustWork
  refine ⟨q, m, ?_⟩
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
      obtain ⟨_, h'⟩ := hq _ _ _ _ _ _ _ hin (by simp only [rustWorks] at h; omega) _ _ run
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
      obtain ⟨_, h'⟩ := hm _ _ _ _ _ _ _ hin (by simp only [rustWorks] at h; omega) _ _ run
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
    (planned : plan.plan d.program d.annotations = ok (.Ok ()))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok none)
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (init : InitialHeap c heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake.intake ctx heap = ok true)
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    (physical : Execution.StackHost host machine initial)
    (width : machine.bits = Usize.numBits)
    {memo : eval.outcome.Memo} {roots} {finished : eval.heap.Heap}
    (call : eval.try_eval_with_roots host ctx heap initial = ok (.Ok (memo, roots), finished)) :
    ∃ q m es ps, EvalLaw c es ∧
      MemoRep c ctx.program.exprs.nodes.val finished memo es ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val finished) roots.val ps ∧
      (∀ π, c.RootPlace π ↔ π ∈ ps) ∧
      Lemma.Machine.RootLookup ctx finished c roots.val memo es ∧
      CompletesResponse (rustWorks q m) ctx c finished memo es roots.val ps ∧
      ∀ place π, PlaceRep ctx.program.exprs.nodes.val finished place π → c.RootPlace π →
        ∃ r replay, eval.explain ctx finished memo place = ok (r, replay) ∧
          match r with
          | .Err reason =>
            Lemma.Machine.Stopped (finished.cells.val.length + Lemma.Machine.machineWork c es) reason
          | .Ok xs => ∃ entries,
            List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val replay) xs.val entries ∧
            ExplainLaw c π entries ∧
            CompletesResponse (rustWorks q m) ctx c replay memo es roots.val ps := by
  obtain ⟨-, setup⟩ := admitted_setup planRep planned lists rep wf hc intake
  obtain ⟨E, hE⟩ := setup.structural.evaluate
  have check := checkedRoots physical width rep wf init hc hd setup hE
  rw [call, spec_ok] at check
  obtain ⟨es, ps, order, -, env, law, places, rootsOk⟩ := check
  obtain ⟨q, m, deps⟩ := rootDependencies
  have first := env.2.2.2.2.2.1
  have complete : ∀ start, HeapExtends finished start →
      WfHeap ctx.program.exprs.nodes.val start → CellsSmall start →
      CompletesResponse (rustWorks q m) ctx c start memo es roots.val ps := by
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
        deps last.1 last.2.1 last.2.2.2.2.2.2.2.1 hc hd setup last.2.2.2.2.2.1 result⟩
      intro π root
      obtain ⟨e, found, here⟩ := law.2.1 π root
      exact ⟨e, includes found, here⟩
  refine ⟨q, m, es, ps, law, first, places, rootsOk,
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
