module
public import Proofs.Machine.Start
public import Proofs.Machine.NamedProof
public import Proofs.Machine.RunLoop0
public import Proofs.Machine.RunLoop1
public import Proofs.Machine.RunAll
import Proofs.PlacedLaw

/-! `eval` and `sweep` refine their laws: the run from the root places, and from the swept places,
for the work of an answer of the law (`machineWork`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem hasEntry_idx {E : List Entry} {π : Place} (h : HasEntry E π) :
    ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π := by
  obtain ⟨e, he, hp⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact ⟨i, e, hi, hp⟩

/-- What a function returns when it stops only for the work of the machine. -/
theorem returns_of_stopped {α : Type} {W : Nat} {r : core.result.Result α eval.storage.Stop}
    {good : α → Prop}
    (h : match r with
      | .Ok a => good a
      | .Err s => Stopped W s) : Returns W r good := by
  cases r with
  | Ok a => exact ⟨h, fun _ => ⟨a, rfl⟩⟩
  | Err s => exact ⟨stopFor_of_stopped h, fun hw => absurd hw (stopFor_of_stopped h).2⟩

theorem measures_room_spec (i : Usize) :
    eval.storage.measures_room i ⦃ r => match r with
      | .Ok _ => i.val ≤ measuresRoom
      | .Err s => s = .Index ∧ measuresRoom < i.val ⦄ := by
  unfold eval.storage.measures_room
  step as ⟨m, hm⟩
  have hmax : m.val = measuresRoom := by scalar_tac
  by_cases h : i > m
  · have : m.val < i.val := by scalar_tac
    simp only [h, ite_true, spec_ok]
    exact ⟨trivial, by omega⟩
  · have : i.val ≤ m.val := by scalar_tac
    simp only [h, ite_false, spec_ok]
    omega

/-- `run_room` has room for the measures of a program that the functions take. -/
theorem run_room_ok {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hrep : CtxRep ctx heap c) (hrepr : c.Representable) :
    eval.run_room ctx = ok (.Ok ()) := by
  have hmax := usizeMax_of hrepr
  have hlen := List.Forall₂.length_eq hrep.1.2.1
  have hn : c.prog.measures.length < nameLimit := hrepr.1.2.2.1.2.1
  unfold nameLimit at hn
  unfold eval.run_room
  obtain ⟨r, hr, hpost⟩ := spec_imp_exists
    (measures_room_spec (alloc.vec.Vec.len ctx.program.measures))
  rw [hr]
  cases r with
  | Ok u => rfl
  | Err s =>
    have := hpost.2
    simp only [alloc.vec.Vec.len_val] at this
    have h3 : ctx.program.measures.length = c.prog.measures.length := hlen
    omega

/-- `start_room`: the heap has room for the root places, or the request is more than the indices of
the machine hold. -/
theorem start_room_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hrep : CtxRep ctx heap c) (hrepr : c.Representable) :
    ∃ r, eval.start_room ctx heap = ok r ∧
      match r with
      | .Ok _ => heap.cells.val.length ≤ heapRoom
      | .Err s => s = .Index ∧ heapRoom < heap.cells.val.length := by
  unfold eval.start_room
  rw [run_room_ok hrep hrepr]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨r, hr, hpost⟩ := spec_imp_exists (room_spec (alloc.vec.Vec.len heap.cells))
  refine ⟨r, hr, ?_⟩
  cases r with
  | Ok u => simpa using hpost
  | Err s => simpa using hpost

/-- The run from the root places, against an answer of the law of `eval`: it stops only for the
work of the answer or when the work stack does, and what it returns is the memo of an answer of the
law, with the root places. -/
theorem evaluate_roots_spec (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hinit : InitialHeap c heap)
    (hrepr : c.Representable) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : EvalLaw c E)
    {S : Type} {ops : eval.stacks.WorkStack S} (model : WorkModel ops) (stack : S)
    (fresh : eval.stacks.PlaceStack.new = ok (model.view stack)) (active : model.live stack) :
    eval.evaluate_roots ops ctx heap stack ⦃ r => match r.1 with
      | .Err reason => model.stopped E.length reason ∨ Stopped (machineWork c E) reason
      | .Ok (m, roots) => ∃ (es : List Entry) (ps : List Place),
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
  have hmax := usizeMax_of hrepr
  unfold eval.evaluate_roots
  obtain ⟨r0, hr0, hpost0⟩ := start_room_spec hrep hrepr
  rw [hr0]
  cases r0 with
  | Err s =>
    have hstop : Stopped (machineWork c E) s := by
      refine ⟨hpost0.1, ?_⟩
      have h1 := hpost0.2
      have h2 := hinit.1
      have : c.requestCost + c.requestPaths ≤ machineWork c E := by
        unfold machineWork; omega
      omega
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using Or.inr hstop
  | Ok u =>
    obtain ⟨roots, heap1, psR, hrp, hext, hwf1, hcs1, hlen1, hpsR, order, hiff⟩ :=
      start_roots_ordered hrep hwf hinit.2 hpost0 hrepr hset
    obtain ⟨m0, hm0, hm0e, hm0x, hm0s⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
    have henv0 := start_env hrep hwf hrepr hδ hset hext hwf1 hcs1 hm0e hm0x hm0s
    have hs0 := stack_new
    rw [fresh, spec_ok] at hs0
    obtain ⟨-, hs2, hs3⟩ := hs0
    have hbud := machineWork_budget c E (cells := heap1.cells.val.length) (by
      have := hinit.1; omega)
    have hrun := run_roots_spec (rustNamed hS hC) (hdet c) hE.1 hall hDB hNum hHas valid
      (machineWork_for c E) henv0 hbud
      (roots := alloc.vec.Vec.deref roots) (psR := psR)
      (by simpa [alloc.vec.Vec.deref] using hpsR) (fun π h => (hiff π).mpr h)
      (fun π h => hasEntry_idx (hE.2.1 π ((hiff π).mpr h)))
      model stack active (by refine ⟨?_, ?_⟩ <;> simp [hs2, hs3]) hs2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hrp]
    simp only [MemoSpec.memo_capacity_eq, hm0, bind_ok]
    obtain ⟨⟨result, h2, m2, st⟩, call, post⟩ := spec_imp_exists hrun
    simp only [call, bind_ok, uncurry]
    cases result with
    | Err reason =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] using post
    | Ok v =>
      obtain ⟨⟨es, hext2, -, henv, -, hhas, hcl⟩, alive⟩ := post
      simp only [bind_ok, spec_ok]
      exact ⟨es, psR, alive, HeapSpec.heapExtends_trans hext hext2, placesMono hext2 hpsR, order,
        hiff, henv, henv.2.2.2.2.2.2.1, fun π hπ => hhas π ((hiff π).mp hπ), hcl⟩

/-- `eval` returns the memo of an answer of its law, or stops for the work of the answer
(`EvalRefines`, for works whose work of an answer is `machineWork`). -/
theorem eval_proof (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {W : Works} (hW : ∀ c es, W.answer c es = machineWork c es) : EvalRefines W := by
  intro ctx heap c E hrep hwf hinit hrepr hδ hset hE
  obtain ⟨stack, fresh, -⟩ := spec_imp_exists stack_new
  obtain ⟨⟨result, h, st⟩, call, post⟩ := spec_imp_exists
    (evaluate_roots_spec hS hC hdet hrep hwf hinit hrepr hδ hset hE boundedWork stack fresh trivial)
  unfold eval.eval eval.eval_with_roots
  rw [fresh]
  simp only [bind_ok, call, uncurry]
  rw [hW]
  cases result with
  | Err reason =>
    refine ⟨.Err reason, h, by
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from], returns_of_stopped ?_⟩
    rcases post with hst | hst
    · have := (machineWork_for c E).len
      exact ⟨hst.1, by have := hst.2; omega⟩
    · exact hst
  | Ok v =>
    obtain ⟨m, roots⟩ := v
    obtain ⟨es, ps, -, -, -, -, -, henv, hlaw⟩ := post
    refine ⟨.Ok m, h, by simp [core.result.Result.Insts.CoreOpsTry.branch],
      returns_of_stopped ⟨henv.2.1.2.2.1, ⟨es, henv.2.2.2.2.2.1⟩, fun es' hes' => ?_⟩⟩
    rw [memoRep_fun hes' henv.2.2.2.2.2.1]
    exact hlaw

/-- `sweep` returns the memo of an answer of its law, or stops for the work of the answer
(`SweepRefines`, for works whose work of an answer is `machineWork`). -/
theorem sweep_proof (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {W : Works} (hW : ∀ c es, W.answer c es = machineWork c es) : SweepRefines W := by
  intro ctx heap c E hrep hwf hinit hrepr hδ hset hE
  have hall := hE.placedIn
  have hDB := Lemma.F1.f1_dimBounded_answer hset hE.1 hall
  have hNum := numsFit_answer hset hE.1 hall
  have hHas := placesInProgram_answer hset hE.1 hall
  have valid := ratesOf_valid (hdet c) hE.1
  rw [hW]
  unfold eval.sweep
  obtain ⟨r0, hr0, hpost0⟩ := start_room_spec hrep hrepr
  rw [hr0]
  cases r0 with
  | Err s =>
    refine ⟨.Err s, heap, by
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from], returns_of_stopped ⟨hpost0.1, ?_⟩⟩
    have h1 := hpost0.2
    have h2 := hinit.1
    have : c.requestCost + c.requestPaths ≤ machineWork c E := by
      unfold machineWork; omega
    omega
  | Ok u =>
    obtain ⟨roots, heap1, psR, hrp, hext, hwf1, hcs1, hlen1, hpsR, ⟨D, hD, order⟩, hiff⟩ :=
      start_roots_ordered hrep hwf hinit.2 hpost0 hrepr hset
    obtain ⟨m0, hm0, hm0e, hm0x, hm0s⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
    have henv0 := start_env hrep hwf hrepr hδ hset hext hwf1 hcs1 hm0e hm0x hm0s
    have hroots : psR.length ≤ rootMembers c := by
      simp [rootMembers, hD, order, memberPlaces]
    have hbud := machineWork_sweep c E (cells := heap1.cells.val.length) (by
      have := hinit.1; omega) hroots
    obtain ⟨⟨result, h2, m2⟩, call, post⟩ := spec_imp_exists
      (run_sweep_spec (rustNamed hS hC) (hdet c) hE.1 hall hE.2.1 hDB hNum hHas valid
        (machineWork_for c E) (instDefined_answer hset) henv0
        (roots := alloc.vec.Vec.deref roots) (psR := psR)
        (by simpa [alloc.vec.Vec.deref] using hpsR) (fun π h => (hiff π).mpr h)
        (fun π h => (hiff π).mp h)
        (fun π h => hasEntry_idx (hE.2.1 π (Swept.root ((hiff π).mpr h)))) hbud)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hrp,
      MemoSpec.memo_capacity_eq, hm0, call, uncurry]
    cases result with
    | Err reason =>
      exact ⟨.Err reason, h2, by
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from], returns_of_stopped post⟩
    | Ok v =>
      obtain ⟨es, -, henv, -, hcl, hcover⟩ := post
      refine ⟨.Ok m2, h2, by simp,
        returns_of_stopped ⟨henv.2.1.2.2.1, ⟨es, henv.2.2.2.2.2.1⟩, fun es' hes' => ?_⟩⟩
      rw [memoRep_fun hes' henv.2.2.2.2.2.1]
      exact ⟨henv.2.2.2.2.2.2.1, hcover, hcl⟩

/-- `total` on an accepted request, against an answer of its law: it stops for the work of the
answer, or it returns the memo of an answer of the law, in a heap of at most the cells of the
request, of the root places, of the entries and of the places that their values gave. -/
theorem total_run (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hinit : InitialHeap c heap)
    (hrepr : c.Representable) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : TotalLaw c E) :
    ∃ r heap', eval.total ctx heap = ok (r, heap') ∧
      match r with
      | .Err s => Stopped (machineWork c E) s
      | .Ok memo => ∃ es, AnswerEnv ctx heap' c memo es ∧ TotalLaw c es ∧
          heap'.cells.val.length ≤ c.requestCost + 3 * c.requestPaths + rootMembers c + 1 +
            entryRate c E * es.length + supSum c es + 3 * E.length +
              2 * (E.length * E.length) := by
  have hall := hE.placedIn
  have hDB := Lemma.F1.f1_dimBounded_answer hset hE.1 hall
  have hNum := numsFit_answer hset hE.1 hall
  have hHas := placesInProgram_answer hset hE.1 hall
  have valid := ratesOf_valid (hdet c) hE.1
  unfold eval.total
  obtain ⟨r0, hr0, hpost0⟩ := start_room_spec hrep hrepr
  rw [hr0]
  cases r0 with
  | Err s =>
    refine ⟨.Err s, heap, by
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from], hpost0.1, ?_⟩
    have h1 := hpost0.2
    have h2 := hinit.1
    have : c.requestCost + c.requestPaths ≤ machineWork c E := by
      unfold machineWork; omega
    omega
  | Ok u =>
    obtain ⟨roots, heap1, psR, hrp, hext, hwf1, hcs1, hlen1, hpsR, ⟨D, hD, order⟩, hiff⟩ :=
      start_roots_ordered hrep hwf hinit.2 hpost0 hrepr hset
    obtain ⟨m0, hm0, hm0e, hm0x, hm0s⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
    have henv0 := start_env hrep hwf hrepr hδ hset hext hwf1 hcs1 hm0e hm0x hm0s
    have hroots : psR.length ≤ rootMembers c := by
      simp [rootMembers, hD, order, memberPlaces]
    have hbase : heap1.cells.val.length ≤ c.requestCost + c.requestPaths + rootMembers c + 1 := by
      have := hinit.1; omega
    have hbud := machineWork_total c E (cells := heap1.cells.val.length) hbase hroots
    obtain ⟨⟨result, h2, m2⟩, call, post⟩ := spec_imp_exists
      (run_total_spec (rustNamed hS hC) (hdet c) hE.1 hall hE.cover hDB hNum hHas valid
        (machineWork_for c E) (instDefined_placed hset) henv0
        (roots := alloc.vec.Vec.deref roots) (psR := psR)
        (by simpa [alloc.vec.Vec.deref] using hpsR) (fun π h => (hiff π).mpr h)
        (fun π h => (hiff π).mp h) hbud)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hrp,
      MemoSpec.memo_capacity_eq, hm0, call, uncurry]
    cases result with
    | Err reason =>
      exact ⟨.Err reason, h2, by
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from], post⟩
    | Ok v =>
      obtain ⟨es, -, hcells, henv, -, hcl, hcover⟩ := post
      refine ⟨.Ok m2, h2, by simp, es, henv,
        totalLaw_of_cover henv.2.2.2.2.2.2.1 hcl hcover, ?_⟩
      simp only [ratesOf] at hcells
      omega

/-- `total` returns the memo of an answer of its law, or stops for the work of the answer
(`TotalRefines`, for works whose work of an answer is `machineWork`). -/
theorem total_proof (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {W : Works} (hW : ∀ c es, W.answer c es = machineWork c es) : TotalRefines W := by
  intro ctx heap c E hrep hwf hinit hrepr hδ hset hE
  rw [hW]
  obtain ⟨r, heap', hrun, hpost⟩ := total_run hS hC hdet hrep hwf hinit hrepr hδ hset hE
  refine ⟨r, heap', hrun, returns_of_stopped ?_⟩
  cases r with
  | Err s => exact hpost
  | Ok memo =>
    obtain ⟨es, henv, hlaw, -⟩ := hpost
    refine ⟨henv.2.1.2.2.1, ⟨es, henv.2.2.2.2.2.1⟩, fun es' hes' => ?_⟩
    rw [memoRep_fun hes' henv.2.2.2.2.2.1]
    exact hlaw

/-- For an accepted request the checked root loop gives the evaluation and the root places, or it
stops for the work of the answer, or it reports a refused or unrepresentable push of the stack. -/
def CheckedRoots {M : Type} (host : eval.storage.Storage M)
    (machine : Execution.Machine) (initial : M) : Prop :=
  ∀ {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry},
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap c heap →
    c.Representable → c.δ = δRust → Setup c c.ann → EvalLaw c E →
    eval.try_eval_with_roots host ctx heap initial ⦃ r => match r.1 with
      | .Err reason => Execution.StackStop host machine initial E.length reason ∨
          Stopped (machineWork c E) reason
      | .Ok (memo, roots) => ∃ es ps,
        (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
          ps = memberPlaces (.mk c.prog.root [] []) D.members) ∧
        HeapExtends heap r.2 ∧ AnswerEnv ctx r.2 c memo es ∧ EvalLaw c es ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2) roots.val ps ∧
        ∀ π, c.RootPlace π ↔ π ∈ ps ⦄

theorem checked_roots (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    (physical : Execution.StackHost host machine initial) (width : machine.bits = Usize.numBits) :
    CheckedRoots host machine initial := by
  intro ctx heap c E hrep hwf hinit hrepr hδ hset hE
  obtain ⟨stack, fresh, -⟩ := spec_imp_exists stack_new
  let model := checkedWork host machine initial physical width
  have hrun := evaluate_roots_spec hS hC hdet hrep hwf hinit hrepr hδ hset hE
    model ⟨stack, initial⟩ fresh ⟨[], Execution.StackHistory.start fresh⟩
  unfold eval.try_eval_with_roots
  rw [fresh, bind_ok]
  refine spec_bind hrun ?_
  rintro ⟨result, h, st⟩ post
  apply (spec_ok _).mpr
  cases result with
  | Err => exact post
  | Ok pair =>
    obtain ⟨memo, roots⟩ := pair
    obtain ⟨es, ps, -, ext, places, order, iff, env, law⟩ := post
    exact ⟨es, ps, order, ext, env, law, places, iff⟩

/-- With room for the stack and the indices that the work of the answer asks, the checked root loop
returns. -/
theorem CheckedRoots.completes {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {initial : M} (checked : CheckedRoots host machine initial)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (room : Execution.StackRoom host machine initial E.length)
    (work : 64 * machineWork c E < 2 ^ Usize.numBits)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hinit : InitialHeap c heap)
    (hrepr : c.Representable) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : EvalLaw c E) :
    ∃ memo roots h es ps,
      eval.try_eval_with_roots host ctx heap initial = ok (.Ok (memo, roots), h) ∧
      AnswerEnv ctx h c memo es ∧ EvalLaw c es ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) roots.val ps ∧
      ∀ π, c.RootPlace π ↔ π ∈ ps := by
  obtain ⟨⟨result, h⟩, run, post⟩ := spec_imp_exists (checked hrep hwf hinit hrepr hδ hset hE)
  cases result with
  | Err reason =>
    rcases post with hst | hst
    · exact False.elim (room.no_stop reason hst)
    · exact absurd work (stopFor_of_stopped hst).2
  | Ok pair =>
    obtain ⟨memo, roots⟩ := pair
    obtain ⟨es, ps, -, -, facts⟩ := post
    exact ⟨memo, roots, h, es, ps, run, facts⟩

end Lemma.Machine
