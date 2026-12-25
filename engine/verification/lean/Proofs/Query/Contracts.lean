module
public import Proofs.Query.QueryRefinement
public import Proofs.Query.ContractsBase

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryContract

open Lemma.Link Lemma.Ir Lemma.Link.QueryTop Lemma.Link.HeapSpec

/-- A successful query of a pending entry has also completed the widening search. -/
theorem query_with_solution :
    ∀ ctx heap c memo es place π, QueryInputs ctx heap c memo es place π →
      ∃ r heap2, eval.query ctx heap memo place = .ok (r, heap2) ∧
        match r with
        | .Ok g => QueryGood c π g ∧
            (MayBePresent (c.widening c.ann) π → CloseLoop.Solved ctx.program.exprs.nodes.val c π) ∧
            HeapExtends heap heap2 ∧ WfHeap ctx.program.exprs.nodes.val heap2 ∧ CellsSmall heap2
        | .Err s => s = .Index := by
  intro ctx heap1 c memo es place π hin
  obtain ⟨hrep1, hwf1c, hsm1, -⟩ := _root_.id hin
  have hwf1 : WfHeap ctx.program.exprs.nodes.val heap1 := hwf1c.2.2.1
  obtain ⟨target,ho,atTarget⟩ := hin.target_index
  have hroom := Machine.run_room_ok hin.rep hin.representable
  have hcw : CtxRep ctx heap1 (worldOf c .Widening).ctx := hrep1
  obtain ⟨W, hWn, hWctx, hWk, hW⟩ := spec_imp_exists
    (world_new_proof (heap := heap1) (c := c) .Widening hcw hwf1c hsm1 (fun h => by cases h))
  unfold eval.query
  simp only [ho,hroom,hWn,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨⟨r2, W1, heap2⟩, hc2, hres2⟩ :=
    spec_imp_exists (CloseLoop.pending_rows hin hW hWk (by rw [hWctx]))
  simp only [hc2, bind_ok, uncurry]
  cases r2 with
  | Err s =>
    exact ⟨.Err s, heap2, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from], hres2⟩
  | Ok cl =>
    obtain ⟨grown,ps2,step2,closed,retained⟩ := hres2
    have solved := retained.solved
    obtain ⟨after,call,selection⟩ := grown.refine_pending atTarget (step2.ctx.trans hWctx) cl retained
    obtain ⟨hext2, hwf2, hctx2, hkind2, -, -, hW2⟩ := step2
    obtain ⟨r1', hg1, hgood1⟩ := spec_imp_exists (refined_graph_spec hin hwf2 closed selection)
    obtain ⟨r1s, hg1s, shape1⟩ := spec_imp_exists (QueryGraph.open_graph_shape hwf2 after
      (selection.closure.trans closed.1) (fun g hg => by
        obtain ⟨_, _, -, -, _, hgs, _⟩ := closed
        obtain ⟨-, Φ, l, fb, -, -, hp, -⟩ := hgs g (selection.subset g hg)
        exact ⟨_, hp⟩))
    rw [hg1] at hg1s
    obtain rfl := Result.ok_injective hg1s
    simp only [call,hg1,bind_ok,uncurry]
    cases r1' with
    | Err s =>
      exact ⟨.Err s, heap2, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from], hgood1.1⟩
    | Ok g1 =>
    obtain ⟨⟨r3, W2, heap3⟩, hc3, hres3⟩ :=
      spec_imp_exists (close_spec (W := W1) (heap := heap2) hin hW2 (hctx2.trans hWctx) (hkind2.trans hWk) hext2 hwf2
        (place := place) .Reaches)
    simp only [hc3, bind_ok, uncurry]
    cases r3 with
    | Err s =>
      exact ⟨.Err s, heap3, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from], hres3⟩
    | Ok cl' =>
      obtain ⟨hext3, hwf3, hctx3, hkind3, ps3, -, hW3, hres3⟩ := hres3
      obtain ⟨⟨r5, W3⟩, hg2, hgood2⟩ := spec_imp_exists
        (known_graph_spec (W := W2) (heap := heap3) hin hW3 ((hctx3.trans hctx2).trans hWctx)
          ((hkind3.trans hkind2).trans hWk) hwf3 hres3)
      simp only [hg2, bind_ok]
      cases r5 with
      | Err s =>
        exact ⟨.Err s, heap3, by simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from], hgood2.1⟩
      | Ok g2 =>
        exact ⟨.Ok (g1, g2), heap3, by simp,
          ⟨hgood1, hgood2.2, shape1.2.1, hgood2.1, shape1.2.2⟩, solved,
          heapExtends_trans hext2 hext3, hwf3, hW3.small⟩

/-- **`query` is correct** (`QueryCorrect`), from the contracts of the functions it calls. -/
theorem queryCorrect_holds : QueryCorrect := by
  intro ctx heap c memo es place π hin
  obtain ⟨r,h,run,post⟩ := query_with_solution ctx heap c memo es place π hin
  refine ⟨r,h,run,?_⟩
  cases r with
  | Ok _ => exact post.1
  | Err _ => exact post

/-! ## `QueryRefines` and `RequiredRefines` -/

/-- `query` meets its contract for every work that covers the cells `total` leaves and those of
`q`. -/
theorem queryRefines_of {W : Works} {q : Ctx → Annotations → Place → Nat}
    (hW : ∀ c π, totalWork c + q c c.ann π ≤ W.query c c.ann π)
    (hc : QueryCorrect) (hw : QueryWork q) : QueryRefines W := by
  intro ctx heap heap1 c memo es place π h1 h2 h3 h4 h5 h6 h7 _ h9 h10 h11
  have hin := inputs_of_total h1 h2 h3 h4 h5 h6 h7 h9 h10 h11
  obtain ⟨r, heap2, hr, hg⟩ := hc _ _ _ _ _ _ _ hin
  have hlt : 64 * W.query c c.ann π < 2 ^ Usize.numBits → ∃ a, r = .Ok a := fun hlt =>
    hw _ _ _ _ _ _ _ hin (by
      have := total_cells h1 h2 h3 h4 h5 h6 h7
      have := hW c π
      omega) r heap2 hr
  refine ⟨r, heap2, hr, ?_, hlt⟩
  cases r with
  | Err s => exact ⟨hg, fun h => by obtain ⟨_, h'⟩ := hlt h; cases h'⟩
  | Ok g => exact ⟨hg.1, hg.2.1⟩

/-- `required` meets its contract for every work that covers the cells `total` leaves and those of
`m`. -/
theorem requiredRefines_of {W : Works} {m : Ctx → Annotations → Place → Nat}
    (hW : ∀ c π, totalWork c + m c c.ann π ≤ W.required c c.ann π)
    (hc : RequiredCorrect) (hw : RequiredWork m) : RequiredRefines W := by
  intro ctx heap heap1 c memo es place π h1 h2 h3 h4 h5 h6 h7 _ h9 h10 h11
  have hin := inputs_of_total h1 h2 h3 h4 h5 h6 h7 h9 h10 h11
  obtain ⟨r, heap2, hr, hg⟩ := hc _ _ _ _ _ _ _ hin
  have hlt : 64 * W.required c c.ann π < 2 ^ Usize.numBits → ∃ a, r = .Ok a := fun hlt =>
    hw _ _ _ _ _ _ _ hin (by
      have := total_cells h1 h2 h3 h4 h5 h6 h7
      have := hW c π
      omega) r heap2 hr
  refine ⟨r, heap2, hr, ?_, hlt⟩
  cases r with
  | Err s => exact ⟨hg, fun h => by obtain ⟨_, h'⟩ := hlt h; cases h'⟩
  | Ok mk =>
    cases mk with
    | All => exact hg
    | Keys ks => exact hg

end Lemma.Link.QueryContract
