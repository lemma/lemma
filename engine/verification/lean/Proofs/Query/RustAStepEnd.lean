module

public import Proofs.Query.RustAStepSearch
public import Proofs.Query.RustLists1ErrRead

/-! Part C7c of goal 5: **`abstract_step` at `first` and `last`**: `end` (`end_spec`). Over a list
place that may still change, the result is the second case of `AStepSets` (`TopPick`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch Lemma.Link.QueryLists
open Classical

theorem abstract_step_end {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {reps : eval.query.astep.ReadReps}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place}
    {first : Bool} {lI : Usize}
    (hel : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? =
      some (if first then .First lI else .Last lI)) :
    eval.query.astep.abstract_step ctx heap depths limit reps place more =
      eval.query.astep.lists.end ctx heap depths { ctx, reps, limit } place lI more := by
  unfold eval.query.astep.abstract_step
  rw [hel, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [s1_node_index ctx place _ hnode, bind_ok]
  cases first <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]

theorem endX_notGiven (first : Bool) (l : Expr) : ∀ l' fb, endX first l ≠ .given l' fb := by
  intro l' fb h
  cases first <;> cases h

/-- **`abstract_step` at `first` and `last`**: `end`. The premises are those of `end_spec` (the
search in the mode `Pass` as `LoopHyp`, the typed world, the rooms) but `RowsFixed`, which the
world of a query gives. -/
theorem astep_end_spec {L : LoopEnv} {Lim : Nat} {ctx : eval.context.Ctx}
    {rr : eval.query.astep.ReadReps} {limit : Usize}
    {place : eval.outcome.Place} {w : World} {A : Annotations} {LL : Limits} {Φ : Ir.Frame}
    {l : Expr} {first : Bool}
    (H : LoopHyp L Lim ctx.program ctx.annotations ctx.tables ctx.request place .Pass rr limit)
    (hW : QWorld w A)
    (hie : eval.query.astep.is_element ctx L.heap0 place = ok false)
    (depths : eval.query.table.DepthTable) (more : alloc.vec.Vec eval.outcome.Place)
    (hfR0 : L.fixedR = []) (hfx : L.fixedL = []) (hOb : L.Ob = [])
    (hw : WfHeap L.nodes L.heap0) (hcs : CellsSmall L.heap0)
    (hD : DepthRep L.nodes L.heap0 depths) (hmore : more.val.length + L.T ≤ Usize.max)
    (hc : L.c = w.ctx) (hS : L.S = stepRes L.c ⟨Φ, endX first l⟩) (hlim : L.lim = w.depthLimit)
    (hA : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ))
    (HW : TS.Hyp w A LL) (hgs : ∀ ρ ∈ L.ps, GoodP w A ρ)
    (hgπ : GoodP w A ⟨Φ, endX first l⟩)
    (hΦ : FrameRep L.nodes L.heap0 place.frame.val Φ)
    (hop : ExprRep L.nodes place.expr.val (endX first l))
    (hsz : ∀ ρ ∈ L.ps, (L.R ρ).rep.size + 2 ≤ Usize.max)
    (hroom : (⟨Φ, l⟩ : Place) ∈ L.ps → 6 * (L.heap0.cells.val.length + L.T * (L.Cost + 5) +
      2 * (repLists (L.R ⟨Φ, l⟩).rep).length) + L.ps.length + 4 ≤ Usize.max) :
    eval.query.astep.abstract_step ctx L.heap0 depths limit rr place more ⦃ r =>
      AStepFull L.nodes w L.ps ⟨Φ, endX first l⟩ L.heap0 more r ∧
      AStepGrow L.heap0 more (L.T * (L.Cost + 5) + 2 * opLists L.ps L.R ⟨Φ, l⟩) r ∧
      (∀ q, r.1 = .Err q → ¬ EndDone w L.ps L.R Φ l first) ∧
      (∀ res, r.1 = .Ok res → EndDone w L.ps L.R Φ l first) ⦄ := by
  obtain ⟨lI, ha, hl⟩ : ∃ lI : Usize, L.nodes[place.expr.val]? =
      some (if first then .First lI else .Last lI) ∧ ExprRep L.nodes lI.val l := by
    cases first
    · change ExprRep L.nodes _ (.last l) at hop
      cases hop with
      | last h hx => exact ⟨_, h, hx⟩
    · change ExprRep L.nodes _ (.first l) at hop
      cases hop with
      | first h hx => exact ⟨_, h, hx⟩
  have hnode : ctx.program.exprs.nodes.val[place.expr.val]? =
      some (if first then .First lI else .Last lI) := by rw [H.nodes]; exact ha
  rw [abstract_step_end hie hnode]
  refine spec_mono (end_spec (look := { ctx, reps := rr, limit }) H depths more hfR0 hfx hw hcs hD
    hmore hc hS hlim hA HW (qWorld_rowsFixed hW) hgs hgπ hΦ hop hl hsz hroom hOb) ?_
  rintro ⟨res, heap1, depths1, more1⟩ ⟨hx1, hw1, hcs1, hD1, hcells, herr, hok, hdet⟩
  have hT : L.T ≤ L.T * (L.Cost + 5) := Nat.le_mul_of_pos_right _ (by omega)
  have hmoreG : more1.val.length ≤ more.val.length +
      (L.T * (L.Cost + 5) + 2 * opLists L.ps L.R ⟨Φ, l⟩) := by
    cases res with
    | Ok r => have h := (hok r rfl).1; simp only at h; rw [h]; omega
    | Err q =>
      rcases herr q rfl with ⟨-, -, he⟩ | hs | ⟨hm, -⟩
      · simp only [Prod.mk.injEq] at he
        rw [he.2.2]; omega
      · obtain ⟨-, -, -, -, -, -, -, tl, -, -, -, hm, -, htl⟩ := hs
        rw [hm, List.length_append]; omega
      · simp only at hm; rw [hm]; omega
  refine ⟨⟨⟨hx1, hw1, hcs1, hD1, fun q hq => ?_, fun r hr => ?_⟩, fun q hq =>
    endErr_errPost (r := (.Err q, heap1, depths1, more1)) (place := place) (lI := lI) HW (qWorld_rowsFixed hW) H.modeEq hfx
      hc hS hA hgs hgπ ⟨hΦ, hl⟩ (herr q hq)⟩, ⟨by simp only at hcells ⊢; omega, hmoreG⟩, hdet⟩
  · rcases herr q hq with ⟨rfl, hnin, he⟩ | hs | ⟨rfl, j, ρ, -, hρ, hq', -⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -, rfl⟩ := he
      exact ⟨⟨Φ, l⟩, [], [], ⟨hΦ, hl⟩, hnin, by simp, .nil, (fun _ h => by cases h),
        List.nodup_singleton _⟩
    · obtain ⟨-, -, -, -, -, hrest⟩ := hs
      exact astepErr_of_search hrest
    · exact ⟨ρ, [], [], hq', hρ, by simp, .nil, (fun _ h => by cases h),
        List.nodup_singleton _⟩
  · obtain ⟨hm, -, -, sv, rds, hsv, hrds, hnd, -, hnt, htop⟩ := hok r hr
    refine ⟨by rw [hm], sv, rds, hsv, hrds, hnd, ?_⟩
    by_cases hmb : MayBePresent w ⟨Φ, l⟩
    · obtain ⟨hex, hrd⟩ := htop hmb
      exact Or.inr (Or.inl ⟨l, ⟨⟨first, rfl⟩, hmb⟩, hex, hrd⟩)
    · obtain ⟨hex, hrd⟩ := hnt hmb
      exact astepSets_stepOut (endX_notGiven first l) hex hrd

end Lemma.Link.QueryAStep
