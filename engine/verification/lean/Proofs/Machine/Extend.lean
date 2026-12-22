module
public import Proofs.Machine.Explain
public import Proofs.Machine.ExplainChecked

/-! `total` and `explain` on a heap that is not the one that holds only the request: the heap that an
evaluation leaves, which the runtime keeps (`engine/src/runtime/mod.rs`). Each returns what its law
says, or stops for the cells that the heap already holds and the work of the answer. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- `total` from any heap of the context whose cells are small: it returns the memo of an answer of
its law in a heap that extends the one it starts from, or it stops for the cells of that heap and
the work of the answer. -/
theorem total_from (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hcs : CellsSmall heap)
    (hrepr : c.Fits) (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : TotalLaw c E) :
    ∃ r heap', eval.total ctx heap = ok (r, heap') ∧
      match r with
      | .Err s => Stopped (heap.cells.val.length + machineWork c E) s
      | .Ok memo => ∃ es, HeapExtends heap heap' ∧ AnswerEnv ctx heap' c memo es ∧
          TotalLaw c es := by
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
    omega
  | Ok u =>
    obtain ⟨roots, heap1, psR, hrp, hext, hwf1, hcs1, hlen1, hpsR, ⟨D, hD, order⟩, hiff⟩ :=
      start_roots_ordered hrep hwf hcs hpost0 hrepr hset
    obtain ⟨m0, hm0, hm0e, hm0x, hm0s⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
    have henv0 := start_env hrep hwf hrepr hδ hset hext hwf1 hcs1 hm0e hm0x hm0s
    have hroots : psR.length ≤ rootMembers c := by
      simp [rootMembers, hD, order, memberPlaces]
    have hw0 := machineWork_total c E (cells := rootMembers c + 1) (by omega) hroots
    have hbud : heap1.cells.val.length + c.requestPaths + (ratesOf c E).entry * E.length +
        (ratesOf c E).supplied + (ratesOf c E).push * E.length + 6 * E.length +
        2 * (E.length * E.length) + psR.length ≤ heap.cells.val.length + machineWork c E := by
      omega
    obtain ⟨⟨result, h2, m2⟩, call, post⟩ := spec_imp_exists
      (run_total_spec (rustNamed hS hC) (hdet c) hE.1 hall hE.cover hDB hNum hHas valid
        ((machineWork_for c E).mono (Nat.le_add_left _ _)) (instDefined_placed hset) henv0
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
      obtain ⟨es, hext2, -, henv, -, hcl, hcover⟩ := post
      exact ⟨.Ok m2, h2, by simp, es, HeapSpec.heapExtends_trans hext hext2, henv,
        totalLaw_of_cover henv.2.2.2.2.2.2.1 hcl hcover⟩

theorem explain_answer (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} (env : AnswerEnv ctx heap c memo es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    {place : eval.outcome.Place} {π : Place}
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place π) (hentry : HasEntry es π) :
    eval.explain ctx heap memo place ⦃ r =>
      WalkOut ctx c heap π (heap.cells.val.length + machineWork c es) r ∧
      outputCount r.1 ≤ es.length ∧ CheckedExplanation ctx heap c memo es place π
        (heap.cells.val.length + machineWork c es) ⦄ := by
  have hset : Setup c c.ann := env.2.2.2.2.1
  have hA : IsAnswer c es := env.2.2.2.2.2.2.1
  have valid := ratesOf_valid (hdet c) hA
  have hcost : (es.map (explCost c)).sum ≤ entryRate c es * es.length + supSum c es := by
    refine sum_le_rate (g := fun e => suppliedCost c e.place) fun e he => ?_
    have h1 := valid.done es hA (fun x hx => ⟨x, hx, rfl⟩) e he
    simp only [ratesOf] at h1
    unfold explCost
    omega
  have hbud := machineWork_explain c es (cells := 0) (Nat.zero_le _)
  have F : WalkFix (rustNamed hS hC) ctx c memo es heap
      (heap.cells.val.length + machineWork c es) :=
    { allE := hall, db := Lemma.F1.f1_dimBounded_answer hset hA hall, num := numsFit_answer hset hA hall,
      has := placesInProgram_answer hset hA hall, env := env,
      work := (machineWork_for c es).mono (Nat.le_add_left _ _),
      room := by omega }
  obtain ⟨⟨r,replay⟩,call,post,count⟩ := spec_imp_exists
    (explain_place_spec (rustNamed hS hC) F place hpl hentry)
  rw [call, spec_ok]
  exact ⟨post,count,checked_explanation F hpl hentry⟩

/-- `explain` on the memo of an evaluation of the roots, in the heap that holds it: it returns the
explanation of a place of the evaluation, in a heap that extends that heap, or it stops for the
cells of that heap and the work of the evaluation. -/
theorem explain_eval (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} (env : AnswerEnv ctx heap c memo es) (law : EvalLaw c es)
    {place : eval.outcome.Place} {π : Place}
    (hpl : PlaceRep ctx.program.exprs.nodes.val heap place π) (hentry : HasEntry es π) :
    eval.explain ctx heap memo place ⦃ r =>
      WalkOut ctx c heap π (heap.cells.val.length + machineWork c es) r ∧
      outputCount r.1 ≤ es.length ∧ CheckedExplanation ctx heap c memo es place π
        (heap.cells.val.length + machineWork c es) ⦄ :=
  explain_answer hS hC hdet env
    (fun i e he => (law.2.2 i e he).imp_left PlacedIn.root) hpl hentry

end Lemma.Machine
