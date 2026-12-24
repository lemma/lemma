module
public import Proofs.ExecutionContinuation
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
    (hrep : CtxRep ctx heap c) (hrepr : c.Fits) :
    eval.run_room ctx = ok (.Ok ()) := by
  have hlen := List.Forall₂.length_eq hrep.1.2.1
  have hn : c.prog.measures.length ≤ measuresRoom := MeasureRoom.of_fits hrepr.1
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
    (hrep : CtxRep ctx heap c) (hrepr : c.Fits) :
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

/-- The allocated cells include the root frames, paths materialized by
    reads and the charge for each evaluated place and supplied value. -/
theorem evaluate_roots_sized (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : EvalLaw c E)
    {S : Type} {ops : eval.stacks.WorkStack S} (model : WorkModel ops) (stack : S)
    (fresh : eval.stacks.PlaceStack.new = ok (model.view stack)) (active : model.live stack) :
    eval.evaluate_roots ops ctx heap stack ⦃ r => match r.1 with
      | .Err reason => (model.failed E (workFromCells c E heap.cells.val.length) reason ∨
          model.startup (rootMembers c) reason) ∨
          Stopped (workFromCells c E heap.cells.val.length) reason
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
    have hstop : Stopped (workFromCells c E heap.cells.val.length) s := by
      refine ⟨hpost0.1, ?_⟩
      have h1 := hpost0.2
      unfold workFromCells
      have : c.requestCost + c.requestPaths ≤ machineWork c E := by
        unfold machineWork answerWork; omega
      omega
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
    have hrun := run_roots_spec (rustNamed hS hC) (hdet c) hE.1 hall hDB hNum hHas valid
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
        core.convert.FromSame.from] using post.imp_left Or.inl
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

/-- The run from the root places, against an answer of the law of `eval`: it stops only for the
work of the answer or when the work stack does, and what it returns is the memo of an answer of the
law, with the root places. -/
theorem evaluate_roots_spec (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : EvalLaw c E)
    {S : Type} {ops : eval.stacks.WorkStack S} (model : WorkModel ops) (stack : S)
    (fresh : eval.stacks.PlaceStack.new = ok (model.view stack)) (active : model.live stack) :
    eval.evaluate_roots ops ctx heap stack ⦃ r => match r.1 with
      | .Err reason => (model.failed E (workFromCells c E heap.cells.val.length) reason ∨
          model.startup (rootMembers c) reason) ∨
          Stopped (workFromCells c E heap.cells.val.length) reason
      | .Ok (m, roots) => ∃ (es : List Entry) (ps : List Place),
        model.live r.2.2 ∧ HeapExtends heap r.2.1 ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) roots.val ps ∧
        (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
          ps = memberPlaces (.mk c.prog.root [] []) D.members) ∧
        (∀ π, c.RootPlace π ↔ π ∈ ps) ∧
        AnswerEnv ctx r.2.1 c m es ∧ EvalLaw c es ⦄ := by
  refine spec_mono (evaluate_roots_sized hS hC hdet hrep hwf small hrepr hδ hset hE
    model stack fresh active) ?_
  rintro ⟨decision,h,st⟩ post
  cases decision with
  | Err => exact post
  | Ok pair =>
    obtain ⟨memo,roots⟩ := pair
    obtain ⟨es,ps,_,result⟩ := post
    exact ⟨es,ps,result⟩

/-- `eval` returns the memo of an answer of its law, or stops for the work of the answer
(`EvalRefines`, for works whose work of an answer is `machineWork`). -/
theorem eval_proof (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {W : Works} (hW : ∀ c es, W.answer c es = machineWork c es) : EvalRefines W := by
  intro ctx heap c E hrep hwf hinit hrepr hδ hset hE
  obtain ⟨stack, fresh, -⟩ := spec_imp_exists stack_new
  obtain ⟨⟨result, h, st⟩, call, post⟩ := spec_imp_exists
    (evaluate_roots_spec hS hC hdet hrep hwf hinit.2 hrepr hδ hset hE boundedWork stack fresh trivial)
  rw [workFromCells_initial E hinit] at post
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
    rcases post with (hst | impossible) | hst
    · have := (machineWork_for c E).len
      exact ⟨hst.1, by have := hst.2; omega⟩
    · exact False.elim impossible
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
      unfold machineWork answerWork; omega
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
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : TotalLaw c E) :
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
      unfold machineWork answerWork; omega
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
        (roots := roots) (psR := psR)
        hpsR (fun π h => (hiff π).mpr h)
        (fun π h => (hiff π).mp h) hbud (directTotal E _) () trivial)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hrp,
      MemoSpec.memo_capacity_eq, hm0, call, uncurry]
    cases result with
    | Err reason =>
      exact ⟨.Err reason, h2, by
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from], post⟩
    | Ok v =>
      obtain ⟨es, -, hcells, henv, -, hcl, hcover⟩ := post.2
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

def RootStopAt {M : Type} (host : eval.storage.Storage M)
    (machine : Execution.Machine) (initial : M) (c : Ctx) (E : List Entry)
    (work : Nat) (reason : eval.storage.Stop) : Prop :=
  Execution.StackStop host machine initial E.length reason ∨
    Execution.MemoStop host machine initial (max E.length (rootMembers c)) reason ∨
    Execution.StepStop host machine initial E work reason

abbrev RootStop {M : Type} (host : eval.storage.Storage M)
    (machine : Execution.Machine) (initial : M) (c : Ctx) (E : List Entry) :=
  RootStopAt host machine initial c E (machineWork c E)

/-- For an accepted request the checked root loop gives the evaluation and the root places, or it
stops for the work of the answer, or it reports a refused or unrepresentable growth of the memo, stack or expression buffers. -/
def CheckedRoots {M : Type} (host : eval.storage.Storage M)
    (machine : Execution.Machine) (initial : M) : Prop :=
  ∀ {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry},
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap c heap →
    c.Fits → c.δ = δRust → Setup c c.ann → EvalLaw c E →
    eval.evaluate_reserved host ctx heap initial ⦃ r => match r.1 with
      | .Err reason => RootStop host machine initial c E reason ∨
          Stopped (machineWork c E) reason
      | .Ok (memo, roots) => ∃ es ps,
        (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
          ps = memberPlaces (.mk c.prog.root [] []) D.members) ∧
        HeapExtends heap r.2 ∧ AnswerEnv ctx r.2 c memo es ∧ EvalLaw c es ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2) roots.val ps ∧
        ∀ π, c.RootPlace π ↔ π ∈ ps ⦄

/-- Keep the returned stack and host until their allocation history has
been linked to the request that preceded evaluation. -/
theorem checked_roots_from (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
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
          Stopped (workFromCells c E heap.cells.val.length) reason
      | .Ok (memo, roots) => (∃ events,
          Execution.StackHistory host (machine.after prior) initial false r.2.2.host r.2.2.stack events ∧
          Execution.Passed machine (prior ++ events)) ∧ ∃ es ps,
        (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
          ps = memberPlaces (.mk c.prog.root [] []) D.members) ∧
        HeapExtends heap r.2.1 ∧ AnswerEnv ctx r.2.1 c memo es ∧ EvalLaw c es ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) roots.val ps ∧
        ∀ π, c.RootPlace π ↔ π ∈ ps ⦄ := by
  let model := checkedWork host (machine.after prior) initial physical width
  refine spec_mono (evaluate_roots_spec hS hC hdet hrep hwf small hrepr hδ hset hE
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

/-- The returned host, including the events before the first root is evaluated. -/
abbrev RootRun {M : Type} (host : eval.storage.Storage M) (machine : Execution.Machine)
    (initial : M) (prior : List Execution.Event) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (E : List Entry) : Prop :=
    eval.evaluate_reserved host ctx heap initial ⦃ r => match r.1 with
      | .Err reason => (RootStopAt host (machine.after prior) initial c E
          (workFromCells c E heap.cells.val.length) reason ∧
          ∃ events cause, Execution.ResourceFailureAt machine (prior ++ events) cause ∧
            (match reason, cause with
            | .Refused, .refused _ | .Index, .index _ | .Layout, .layout _ => True
            | _, _ => False)) ∨ Stopped (workFromCells c E heap.cells.val.length) reason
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

/-- A successful call yields the actual terminal host of the translated
loop. A refused growth identifies the first unmet request after the caller's
history, even though the public result omits the stack. -/
theorem checked_roots_history (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    {prior : List Execution.Event} (passed : Execution.Passed machine prior)
    (physical : Execution.EvalHost host (machine.after prior) initial)
    (width : machine.bits = Usize.numBits)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : EvalLaw c E) :
    RootRun host machine initial prior ctx heap c E := by
  obtain ⟨stack, fresh, -⟩ := spec_imp_exists stack_new
  obtain ⟨⟨result,h,st⟩,call,post⟩ := spec_imp_exists
    (checked_roots_from hS hC hdet passed physical width hrep hwf small hrepr hδ hset hE fresh)
  unfold RootRun eval.evaluate_reserved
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

theorem checked_roots (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {M : Type} {host : eval.storage.Storage M} {machine : Execution.Machine} {initial : M}
    (physical : Execution.EvalHost host machine initial) (width : machine.bits = Usize.numBits) :
    CheckedRoots host machine initial := by
  intro ctx heap c E hrep hwf hinit hrepr hδ hset hE
  have empty : Execution.Passed machine [] := by simp [Execution.Passed]
  refine spec_mono (checked_roots_history hS hC hdet empty physical width hrep hwf hinit.2 hrepr hδ hset hE) ?_
  rintro ⟨result, h⟩ post
  cases result with
  | Err =>
    rw [workFromCells_initial E hinit] at post
    exact Or.imp_left And.left post
  | Ok pair =>
    obtain ⟨memo,roots⟩ := pair
    exact post.2

theorem memo_work_fits {machine : Execution.Machine} {c : Ctx} {E : List Entry}
    (width : machine.bits = Usize.numBits)
    (work : 64 * machineWork c E < 2 ^ machine.bits) :
    32 * max E.length (rootMembers c) < 2 ^ (machine.bits - 1) ∧
    128 < 2 ^ (machine.bits - 1) := by
  have bits : machine.bits = 32 ∨ machine.bits = 64 := by
    rw [width,Usize.numBits,UScalarTy.Usize_numBits_eq]
    exact System.Platform.numBits_eq
  have half : 2 ^ machine.bits = 2 ^ (machine.bits - 1) * 2 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  unfold machineWork answerWork at work
  constructor
  · omega
  · rcases bits with narrow | wide
    · rw [narrow]; decide
    · rw [wide]; decide

/-- With room for the stack, memo and indices that the work of the answer asks, the checked root loop
returns. -/
theorem CheckedRoots.completes {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {initial : M} (checked : CheckedRoots host machine initial)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (room : Execution.StackRoom host machine initial E.length)
    (width : machine.bits = Usize.numBits)
    (grant : ∀ {state s events next n writes result},
      Execution.StackHistory host machine initial false state s events →
      n ≤ max E.length (rootMembers c) →
      Execution.MemoAction host machine state events next n writes result →
      Execution.Granted (machine.after events) writes)
    (layout : Execution.StepLayout machine.bits E (machineWork c E))
    (inspect : ∀ {state s events next n writes result},
      Execution.StackHistory host machine initial false state s events →
      n ≤ machineWork c E →
      (∃ e ∈ E, Execution.StepAction host machine state events next e.place n writes result) →
      Execution.Granted (machine.after events) writes)
    (work : 64 * machineWork c E < 2 ^ Usize.numBits)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hinit : InitialHeap c heap)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : EvalLaw c E) :
    ∃ memo roots h es ps,
      eval.evaluate_reserved host ctx heap initial = ok (.Ok (memo, roots), h) ∧
      AnswerEnv ctx h c memo es ∧ EvalLaw c es ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) roots.val ps ∧
      ∀ π, c.RootPlace π ↔ π ∈ ps := by
  obtain ⟨⟨result, h⟩, run, post⟩ := spec_imp_exists (checked hrep hwf hinit hrepr hδ hset hE)
  cases result with
  | Err reason =>
    rcases post with hst | hst
    · rcases hst with stackStop | memStop | failed
      · exact False.elim (room.no_stop reason stackStop)
      · obtain ⟨fits,minRoom⟩ := memo_work_fits (c := c) (E := E) width (by rwa [width])
        obtain ⟨_,_,_,_,_,_,_,hist,le,act,before,bytes,after,eq,no⟩ := memStop.refused fits minRoom
        have yes := grant hist le act before bytes after eq
        unfold Execution.Machine.after at yes
        simp [no] at yes
      obtain ⟨_,_,_,_,_,_,_,hist,le,act,before,bytes,after,eq,no⟩ := failed.refused layout
      have yes := inspect hist le act before bytes after eq
      unfold Execution.Machine.after at yes
      simp [no] at yes
    · exact absurd work (stopFor_of_stopped hst).2
  | Ok pair =>
    obtain ⟨memo, roots⟩ := pair
    obtain ⟨es, ps, -, -, facts⟩ := post
    exact ⟨memo, roots, h, es, ps, run, facts⟩

end Lemma.Machine
