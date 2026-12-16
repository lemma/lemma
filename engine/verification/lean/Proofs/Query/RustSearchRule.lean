module

public import Proofs.Query.RustSearchPrefix
public import Proofs.Query.RustSearchHyp

/-! The rule of a searched place that is not a projection
(`abstract_step`: `search` in the mode `Pass`, `Cond` for `choose`), with the representation premises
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
reads of a done leaf bounded by `Cr`, the witnesses by `witB`, the objects `Ob` (those
the cells of a node are charged against besides `Cost`; none by default). -/
noncomputable def searchEnv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (w : World)
    (R : Place → ARec) (ps : List Place) (π : Place) (Cr Cost : Nat)
    (Ob : List RoomLedger.SObj := []) : LoopEnv where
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
  Ob := Ob

/-- The rep of the Rust stands for reps of one size. -/
theorem repRep_size_eq {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {r : eval.query.table.Rep} {A B : ARep} (hA : RepRep nodes heap r A) (hB : RepRep nodes heap r B) :
    A.size = B.size := by
  have parts : ∀ {p : eval.query.table.Parts} {P Q : AParts}, PartsRep nodes heap p P →
      PartsRep nodes heap p Q → P.size = Q.size := by
    rintro p P Q ⟨⟨l1, hl1, fl1⟩, ⟨i1, hi1, fi1⟩, ⟨o1, ho1, fo1⟩⟩
      ⟨⟨l2, hl2, fl2⟩, ⟨i2, hi2, fi2⟩, ⟨o2, ho2, fo2⟩⟩
    have e1 : P.lists.length = Q.lists.length := by
      rw [← fl1.length_eq, ← fl2.length_eq, ← hl1.1, ← hl2.1]
    have e2 : P.insts.length = Q.insts.length := by
      rw [← fi1.length_eq, ← fi2.length_eq, ← hi1.1, ← hi2.1]
    have e3 : P.other.length = Q.other.length := by
      rw [← fo1.length_eq, ← fo2.length_eq, ← ho1.1, ← ho2.1]
    simp only [AParts.size, e1, e2, e3]
  cases r <;> cases A <;> cases B <;> simp only [RepRep] at hA hB
  · exact parts hA hB
  · rfl
  · exact parts hA.2 hB.2

/-- The usual uniform charges for a search node. A search can also
supply its proved node bound directly when its objects are shared. -/
structure NodePayment (w : World) (R : Place → ARec) (ps : List Place) (π : Place)
    (Cost : Nat) (Ob : List RoomLedger.SObj) : Prop where
  done : (∀ l fb, π.expr ≠ .given l fb) → ∀ fs rs o,
      Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      stepRes w.ctx π (nodeEntries [] fs) = .done rs o →
      searchStepCost π (16 + 4 * max rs.dedup.length o.listLen + shapeCost π) ≤ Cost
  need : NeedCost π Cost
  objects : ∀ fs, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      ∀ x ∈ GrowObjs.given w.ctx (Memo.ofEntries (nodeEntries [] fs)) π, x ∈ Ob

/-- **The search of a searched rule** (`search` in the mode of the rule, no fixed entries): what it
gives (`SearchPost`), and on `Ok` the rep exact for the closure of the outcomes of its complete
branches (`WitOut`), the reads (each once) those of the branches (`WitRead`), the records exact for
the reads of every valid step, and the room of the rep and of the reads. The part shared by
`search_rule` and `project_rule`. -/
theorem search_part {fam : Expr → Prop} (hSA : StepAt fam) (hGG : StepRefinesGrow.given) (hProj : StepRefinesGrow.project)
    (hNB : StepRefinesGrow.nameBinder)
    {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {π : Place} {mode : eval.query.astep.Mode}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost Lim : Nat} {Ob : List RoomLedger.SObj}
    (hC : CtxRep ctx heap w.ctx) (hWf : WfCtx ctx heap) (hR : w.ctx.Representable)
    (hδ : w.ctx.δ = δRust) (hn : WfExprs ctx.program.exprs.nodes.val) (hcs : CellsSmall heap)
    (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R) (hlimit : limit.val = w.depthLimit)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hk : Searched π.expr)
    (hel : ¬ π.IsElement) (hmode : modeOf' mode = modeOf π.expr)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π)
    (hps : PartSufficient w R ps π)
    (hRF : TS.RowsFixed w)
    (hcost : ∀ fs, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) π)
    (pay : NodePayment w R ps π Cost Ob ∨ NodeOk (searchEnv ctx heap w R ps π Cr Cost Ob) ctx place Lim)
    (hCr : ∀ fs rs o, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      SK w.ctx R ps (modeOf π.expr) π fs = .leaf (.done rs o) → rs.dedup.length ≤ Cr)
    (hroom : LoopRoom (searchEnv ctx heap w R ps π Cr Cost Ob) Lim rr)
    (hLim : Lim + 2 ^ 45 ≤ Usize.max)
    (hmore : more.val.length + (searchEnv ctx heap w R ps π Cr Cost Ob).T ≤ Usize.max) :
    eval.query.astep.search heap depths { ctx := ctx, reps := rr, limit := limit } place mode
        (Array.to_slice (Std.Array.empty eval.outcome.Entry)) more ⦃ r =>
      SearchPost (searchEnv ctx heap w R ps π Cr Cost Ob) more r ∧
      ∀ g, r.1 = .Ok g → ∃ sv rds, GatheredRep ctx.program.exprs.nodes.val r.2.1 g sv rds g.any ∧
        Exact (Clo (WitOut w R (modeOf π.expr) π)) sv ∧
        (∀ ρ, ρ ∈ rds ↔ WitRead w R (modeOf π.expr) π ρ) ∧
        (∀ M rs o, Step w.ctx M π rs o → Valid w M rs → ∀ ρ ∈ rs, ARec.Rep w ρ (R ρ)) ∧
        sv.size ≤ (searchEnv ctx heap w R ps π Cr Cost Ob).T ∧
        rds.length ≤ (searchEnv ctx heap w R ps π Cr Cost Ob).T * Cr ⦄ := by
  have hTot := searchTotal_searched H hRF hA hg hgπ hel hk
  set L := searchEnv ctx heap w R ps π Cr Cost Ob with hL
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
      wit := wit_of_ps witB_le
      reads := hCr
      room := hroom
      node := pay.elim (fun bill => nodeOk_searchG (LL := LL) hSA hGG hProj hNB H hann
        (L := L) (ctx := ctx) rfl rfl rfl rfl hp hfam hfits hx hTot hC hWf (.of_representable hR) hδ (.of_wide hLim) hA hg hgπ
        (searchStep_searched hk) hcost bill.done bill.need bill.objects) id }
  have hfx' : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL := .nil
  refine spec_mono (search_spec HL depths _ more (by simp [Array.to_slice, Std.Array.empty]; rfl)
    hWf.2.2.1 hcs hD hfx' List.nodup_nil hmore) ?_
  rintro ⟨res, heap', depths', more'⟩ hpost
  refine ⟨hpost, fun g hres => ?_⟩
  simp only at hres
  subst hres
  have hroomT : L.T + 2 ≤ Usize.max := by have := hroom.rep; omega
  obtain ⟨-, -, -, -, sv, rds, hg', hex, hrd, -, -⟩ :=
    searchOk_of_post (w := w) (π := π) rfl rfl rfl rfl hA hel H hRF hg hgπ (Or.inl (Or.inl hk))
      (searched_mode π) (searched_size hk) hroomT hpost
  have hnm : ∀ fs q, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      SK w.ctx R ps (modeOf π.expr) π fs ≠ .leaf (.miss q) :=
    no_miss_of_missed hpost.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, a, rs, any, hga, -, -, -, hasz, hrl⟩ := hpost
  refine ⟨sv, rds, hg', hex, hrd, searched_hA H hRF hps hA hg hgπ hel hk hnm, ?_, ?_⟩
  · rw [repRep_size_eq hg'.1 hga.1]
    exact hasz
  · rw [← hg'.2.1.1.length_eq, hga.2.1.1.length_eq]
    exact hrl

/-- **The rule of a searched place that is not a projection**: `search` in the mode of the rule.
On `Ok`, the representation premises: the rep exact for the closure of `StepPart`, which is in `MayOut`, every
outcome of `AStep` in `StepPart` or `GivenOut`, the reads (each once) those of `AStepOwn`. Premises
left: `StepAt` of the family, `RowsFixed` (for `SearchTotal`, proven in the widening and the
accepting world) (`Sufficient`, and its prefix form
`PartSufficient`; both proven in the widening and the accepting world), `GoodP`, `SideCost` at the
nodes, the cost bounds, the bound `Cr` on the reads of a done leaf, and the rooms. -/
theorem search_rule {fam : Expr → Prop} (hSA : StepAt fam) (hGG : StepRefinesGrow.given) (hProj : StepRefinesGrow.project)
    (hNB : StepRefinesGrow.nameBinder)
    {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {π : Place} {mode : eval.query.astep.Mode}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost Lim : Nat} {Ob : List RoomLedger.SObj}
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
    (hRF : TS.RowsFixed w)
    (hcost : ∀ fs, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) π)
    (pay : NodePayment w R ps π Cost Ob ∨ NodeOk (searchEnv ctx heap w R ps π Cr Cost Ob) ctx place Lim)
    (hCr : ∀ fs rs o, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      SK w.ctx R ps (modeOf π.expr) π fs = .leaf (.done rs o) → rs.dedup.length ≤ Cr)
    (hroom : LoopRoom (searchEnv ctx heap w R ps π Cr Cost Ob) Lim rr)
    (hLim : Lim + 2 ^ 45 ≤ Usize.max)
    (hmore : more.val.length + (searchEnv ctx heap w R ps π Cr Cost Ob).T ≤ Usize.max) :
    eval.query.astep.search heap depths { ctx := ctx, reps := rr, limit := limit } place mode
        (Array.to_slice (Std.Array.empty eval.outcome.Entry)) more ⦃ r =>
      SearchPost (searchEnv ctx heap w R ps π Cr Cost Ob) more r ∧
      ∀ g, r.1 = .Ok g → ∃ sv rds, GatheredRep ctx.program.exprs.nodes.val r.2.1 g sv rds g.any ∧
        Exact (Clo (StepPart w π)) sv ∧ (∀ o, StepPart w π o → MayOut w π o) ∧
        (∀ o, StepOut w π o → StepPart w π o ∨ GivenOut w π o) ∧
        (∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
        sv.size + 2 ≤ Usize.max ⦄ := by
  have hroomT : (searchEnv ctx heap w R ps π Cr Cost Ob).T + 2 ≤ Usize.max := by
    have := hroom.rep; omega
  refine spec_mono (search_part hSA hGG hProj hNB H hann hC hWf hR hδ hn hcs hD h hlimit hp hfam hfits hx hk
    hel hmode hA hg hgπ hps hRF hcost pay hCr hroom hLim hmore) ?_
  rintro r ⟨hpost, hok⟩
  refine ⟨hpost, fun g hres => ?_⟩
  obtain ⟨sv, rds, hg', hex, hrd, hA', hsz, -⟩ := hok g hres
  obtain ⟨hst, hmay, hout, hrds⟩ := searched_exact H hk hnp hsuf hA' hex
  exact ⟨sv, rds, hg', hst, hmay, hout, fun ρ => (hrd ρ).trans (hrds ρ), by omega⟩

end Lemma.Link.QuerySearch
