module

public import Proofs.Query.RustSearchPrefix
public import Proofs.Query.RustSearchHyp

/-! Part C7a of goal 5 (run 6, item 6): the rule of a searched place that is not a projection
(`abstract_step`: `search` in the mode `Pass`, `Cond` for `choose`), with B6's premises
(`searched_exact`).

- `searchStep_searched`: a searched rule is stepped by `search` (`TS.SearchStep` of its mode).
- `searchEnv`: the loop of that search (no fixed entries, reads bounded by `Cr`).
- `search_rule`: what `search` gives (`SearchPost`: `Err` of the first place missing, the others
  to `more`), and on `Ok` the rep exact for the closure of `StepPart`, `StepPart ⊆ MayOut`,
  `StepOut ⊆ StepPart ∪ GivenOut`, and the reads (each once) those of `AStepOwn`. The premise `hA`
  of `searched_exact` is discharged by `searched_hA` (from the `Ok`: no leaf misses a place). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW
open Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Classical

/-- **A searched rule is stepped by `search`** in its mode. -/
theorem searchStep_searched {π : Place} (hk : Searched π.expr) : TS.SearchStep (modeOf π.expr) π := by
  obtain ⟨Φ, e⟩ := π
  refine ⟨fun le => ⟨fun h => ?_, fun h => ?_⟩, fun hm => ?_⟩
  · simp only at h; subst h; exact hk.elim
  · simp only at h; subst h; exact hk.elim
  · cases e <;> simp_all [modeOf]

/-- The loop of the search of a searched rule at `π`: the mode of the rule, no fixed entries, the
reads of a done leaf bounded by `Cr`, the witnesses by `witB`. -/
noncomputable def searchEnv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (w : World)
    (R : Place → ARec) (ps : List Place) (π : Place) (Cr Cost : Nat) : LoopEnv where
  nodes := ctx.program.exprs.nodes.val
  heap0 := heap
  c := w.ctx
  R := R
  ps := ps
  m := modeOf π.expr
  S := stepRes w.ctx π
  fixedR := []
  fixedL := []
  lim := w.depthLimit
  Cr := Cr
  Cost := Cost
  B := witB w.ctx R ps (modeOf π.expr)

/-- **The rule of a searched place that is not a projection**: `search` in the mode of the rule.
On `Ok`, B6's premises: the rep exact for the closure of `StepPart`, which is in `MayOut`, every
outcome of `AStep` in `StepPart` or `GivenOut`, the reads (each once) those of `AStepOwn`. Premises
left: `StepAt` of the family, `SearchTotal`, G11 (`Sufficient`, and its prefix form
`PartSufficient`; both proven in the widening and the accepting world), `GoodP`, `SideCost` at the
nodes, the cost bounds, the bound `Cr` on the reads of a done leaf, and the rooms. -/
theorem search_rule {fam : Expr → Prop} (hSA : StepAt fam) {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {π : Place} {mode : eval.query.astep.Mode}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost Lim : Nat}
    (hC : CtxRep ctx heap w.ctx) (hWf : WfCtx ctx heap) (hR : w.ctx.Representable)
    (hδ : w.ctx.δ = δRust) (hn : WfExprs ctx.program.exprs.nodes.val) (hcs : CellsSmall heap)
    (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R) (hlimit : limit.val = w.depthLimit)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hk : Searched π.expr) (hnp : ∀ e l ds ty, π.expr ≠ .project e l ds ty)
    (hel : ¬ π.IsElement) (hmode : modeOf' mode = modeOf π.expr)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π)
    (hsuf : Sufficient w R π) (hps : PartSufficient w R ps π)
    (hTot : SearchTotal w.ctx π (SK w.ctx R ps (modeOf π.expr) π) [])
    (hcost : ∀ fs, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) π)
    (hCost : ∀ es rs o, stepRes w.ctx π es = .done rs o →
      16 + 4 * max rs.dedup.length o.listLen + suppliedCost w.ctx π + shapeCost π ≤ Cost)
    (hCostN : 16 + suppliedCost w.ctx π + shapeCost π ≤ Cost)
    (hCr : ∀ fs rs o, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      SK w.ctx R ps (modeOf π.expr) π fs = .leaf (.done rs o) → rs.length ≤ Cr)
    (hroom : LoopRoom (searchEnv ctx heap w R ps π Cr Cost) Lim rr)
    (hLim : Lim + 2 ^ 45 ≤ Usize.max)
    (hmore : more.val.length + (searchEnv ctx heap w R ps π Cr Cost).T ≤ Usize.max) :
    eval.query.astep.search heap depths { ctx := ctx, reps := rr, limit := limit } place mode
        (Array.to_slice (Std.Array.empty eval.outcome.Entry)) more ⦃ r =>
      SearchPost (searchEnv ctx heap w R ps π Cr Cost) more r ∧
      ∀ g, r.1 = .Ok g → ∃ sv rds, GatheredRep ctx.program.exprs.nodes.val r.2.1 g sv rds g.any ∧
        Exact (Clo (StepPart w π)) sv ∧ (∀ o, StepPart w π o → MayOut w π o) ∧
        (∀ o, StepOut w π o → StepPart w π o ∨ GivenOut w π o) ∧
        (∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
        sv.size + 2 ≤ Usize.max ⦄ := by
  set L := searchEnv ctx heap w R ps π Cr Cost with hL
  have HL : LoopHyp L Lim ctx.program ctx.annotations ctx.tables ctx.request place mode rr limit :=
    { nodes := rfl
      wfe := hn
      raise := ⟨hC.1, hWf.1, hδ, hWf.2.2.2.2⟩
      modeEq := hmode.symm
      values := fun hv => by
        subst hv
        exact absurd hmode.symm (by simp only [modeOf']; exact modeOf_ne_values π.expr)
      repsRep := h
      lim := hlimit
      wit := witB_le
      reads := hCr
      room := hroom
      node := nodeOk_search (LL := LL) hSA H hann (L := L) (ctx := ctx) rfl rfl rfl rfl hp hfam
        hfits hx hTot hC hWf hR hδ hLim hA hg hgπ (searchStep_searched hk) hcost hCost hCostN }
  have hfx' : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL := .nil
  refine spec_mono (search_spec HL depths _ more (by simp [Array.to_slice, Std.Array.empty]; rfl)
    hWf.2.2.1 hcs hD hfx' List.nodup_nil hmore) ?_
  rintro ⟨res, heap', depths', more'⟩ hpost
  refine ⟨hpost, fun g hres => ?_⟩
  simp only at hres
  subst hres
  have hroomT : L.T + 2 ≤ Usize.max := by have := hroom.rep; omega
  obtain ⟨-, -, -, -, sv, rds, hg', hex, hrd, -, hsz⟩ :=
    searchOk_of_post (w := w) (π := π) rfl rfl rfl rfl hA hel hTot hroomT hpost
  have hnm : ∀ fs q, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      SK w.ctx R ps (modeOf π.expr) π fs ≠ .leaf (.miss q) :=
    no_miss_of_missed hpost.2.2.2.2.2.2.1
  obtain ⟨hst, hmay, hout, hrds⟩ :=
    searched_exact H hk hnp hsuf (searched_hA hps hA hTot hnm) hex
  exact ⟨sv, rds, hg', hst, hmay, hout, fun ρ => (hrd ρ).trans (hrds ρ), hsz⟩

end Lemma.Link.QuerySearch
