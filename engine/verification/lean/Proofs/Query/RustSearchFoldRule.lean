module

public import Proofs.Query.RustSearchHyp

/-! Part C7a of goal 5 (item 6, folded makers): `strict_fold` with its search discharged.

`strict_fold_rule` is `strict_fold_facts_spec` with `FoldFacts` from `foldFacts_of` and the premise
`hs` from `strict_fold_hs`: the rep is exact for the closure of `StepOut`, the reads are those of
`AStep`, and `Err` is the first operand without a set (`strict_fold_rule_read`: read by a step of
the maker after outcomes of the world, `AStepErrRead`). The premises left are those of
`strict_fold_hs` (`StepAt` of the family, `RowsFixed`, `GoodP`, `SideCost` at the nodes, the cost
bounds, the rooms). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW
open Lemma.Ir.RecordJoin Lemma.Ir.QueryDepthW.Family
open Classical

/-- **`strict_fold` of a folded maker**, its search discharged; the error is read by a step of the
maker after outcomes of the world (`AStepErrRead`, part EP). -/
theorem strict_fold_rule_read {fam : Expr → Prop} (hSA : StepAt fam) {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {π : Place} {πs : List Place} {fold : eval.query.astep.Fold}
    {Cost Lim : Nat}
    (hC : CtxRep ctx heap w.ctx) (hWf : WfCtx ctx heap) (hR : w.ctx.Representable)
    (hδ : w.ctx.δ = δRust) (hn : WfExprs ctx.program.exprs.nodes.val) (hcs : CellsSmall heap)
    (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R) (hlimit : limit.val = w.depthLimit)
    (hfo : foldOperands w.ctx π = some πs)
    (ho : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) fold.operands.val πs)
    (hvio : fold.violate = foldViolate π.expr)
    (hsz : ∀ m u, π.expr = .sizeOf m u → π.frame = π.frame.instance.sizeFrame)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π)
    (hRF : TS.RowsFixed w)
    (hcost : ∀ fs, Reach (SK w.ctx R ps .values π) fs →
      TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) π)
    (hCost : ∀ fs rs o, Reach (SK w.ctx R ps .values π) fs →
      stepRes w.ctx π (nodeEntries [] fs) = .done rs o →
      16 + 4 * max rs.dedup.length o.listLen + suppliedCost w.ctx π + shapeCost π ≤ Cost)
    (hCostN : 16 + suppliedCost w.ctx π + shapeCost π ≤ Cost)
    (hroomL : FoldGate R π πs → LoopRoom (foldEnv ctx heap w R ps π πs Cost) Lim rr)
    (hLim : Lim + 2 ^ 45 ≤ Usize.max) (hroom : πs.dedup.length + 2 ≤ Usize.max) :
    eval.query.astep.strict_fold ctx heap depths limit rr place fold ⦃ r =>
      (HeapExtends heap r.2.1 ∧ WfHeap ctx.program.exprs.nodes.val r.2.1 ∧ CellsSmall r.2.1 ∧
      DepthRep ctx.program.exprs.nodes.val r.2.1 r.2.2 ∧
      (∀ q, r.1 = .Err q → ∃ k, fold.operands.val[k]? = some q ∧ FirstMissing ps πs k ∧
        ∃ σ, πs[k]? = some σ ∧ AStepErrRead w ps π σ) ∧
      (((∀ ρ ∈ πs, ρ ∈ ps) → ∃ res, r.1 = .Ok res) ∧ FoldDet ps R πs r.1) ∧
      ∀ res, r.1 = .Ok res → ∃ a rds, RepRep ctx.program.exprs.nodes.val r.2.1 res.rep a ∧
        Exact (Clo (StepOut w π)) a ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) res.reads.val rds ∧ rds.Nodup ∧
        ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
      r.2.1.cells.val.length ≤ heap.cells.val.length + foldGrowth R π πs (foldEnv ctx heap w R ps π πs Cost) ⦄ :=
  strict_fold_facts_spec hn hWf.2.2.1 hcs hD h ho (hvio ▸ foldFacts_of H hgπ hsz hfo) hA
    (fun maker => strict_fold_hs hSA H hann hC hWf hR hδ hn hcs hD h hlimit hfo hp hfam hfits hx hsz hA hg hgπ hRF
      hcost hCost hCostN hroomL hLim (hvio ▸ maker)) hroom

/-- **`strict_fold` of a folded maker**, its search discharged. -/
theorem strict_fold_rule {fam : Expr → Prop} (hSA : StepAt fam) {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {π : Place} {πs : List Place} {fold : eval.query.astep.Fold}
    {Cost Lim : Nat}
    (hC : CtxRep ctx heap w.ctx) (hWf : WfCtx ctx heap) (hR : w.ctx.Representable)
    (hδ : w.ctx.δ = δRust) (hn : WfExprs ctx.program.exprs.nodes.val) (hcs : CellsSmall heap)
    (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R) (hlimit : limit.val = w.depthLimit)
    (hfo : foldOperands w.ctx π = some πs)
    (ho : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) fold.operands.val πs)
    (hvio : fold.violate = foldViolate π.expr)
    (hsz : ∀ m u, π.expr = .sizeOf m u → π.frame = π.frame.instance.sizeFrame)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π)
    (hRF : TS.RowsFixed w)
    (hcost : ∀ fs, Reach (SK w.ctx R ps .values π) fs →
      TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) π)
    (hCost : ∀ fs rs o, Reach (SK w.ctx R ps .values π) fs →
      stepRes w.ctx π (nodeEntries [] fs) = .done rs o →
      16 + 4 * max rs.dedup.length o.listLen + suppliedCost w.ctx π + shapeCost π ≤ Cost)
    (hCostN : 16 + suppliedCost w.ctx π + shapeCost π ≤ Cost)
    (hroomL : FoldGate R π πs → LoopRoom (foldEnv ctx heap w R ps π πs Cost) Lim rr)
    (hLim : Lim + 2 ^ 45 ≤ Usize.max) (hroom : πs.dedup.length + 2 ≤ Usize.max) :
    eval.query.astep.strict_fold ctx heap depths limit rr place fold ⦃ r =>
      (HeapExtends heap r.2.1 ∧ WfHeap ctx.program.exprs.nodes.val r.2.1 ∧ CellsSmall r.2.1 ∧
      DepthRep ctx.program.exprs.nodes.val r.2.1 r.2.2 ∧
      (∀ q, r.1 = .Err q → ∃ k, fold.operands.val[k]? = some q ∧ FirstMissing ps πs k) ∧
      (((∀ ρ ∈ πs, ρ ∈ ps) → ∃ res, r.1 = .Ok res) ∧ FoldDet ps R πs r.1) ∧
      ∀ res, r.1 = .Ok res → ∃ a rds, RepRep ctx.program.exprs.nodes.val r.2.1 res.rep a ∧
        Exact (Clo (StepOut w π)) a ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) res.reads.val rds ∧ rds.Nodup ∧
        ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
      r.2.1.cells.val.length ≤ heap.cells.val.length + foldGrowth R π πs (foldEnv ctx heap w R ps π πs Cost) ⦄ := by
  refine spec_mono (strict_fold_rule_read hSA H hann hC hWf hR hδ hn hcs hD h hlimit hfo ho hvio hsz
    hp hfam hfits hx hA hg hgπ hRF hcost hCost hCostN hroomL hLim hroom) ?_
  rintro r ⟨⟨h1, h2, h3, h4, herr, hall, hok⟩, hcl⟩
  refine ⟨⟨h1, h2, h3, h4, fun q hq => ?_, hall, hok⟩, hcl⟩
  obtain ⟨k, hk, hm, -⟩ := herr q hq
  exact ⟨k, hk, hm⟩

end Lemma.Link.QuerySearch
