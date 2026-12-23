module
public import Proofs.Query.DirectOperators

public import Proofs.Query.RustSearchPrefix
public import Proofs.Query.RustAStepSpec

/-! **The rules that `search` steps** (`abstract_step`: `search` in the mode `Pass`, `Cond` for
`choose`), from a search at a place of a world (`SearchAt`).

- `SufficientAt`: witnesses are sufficient at the place, in full (`Sufficient`) and where only the
  records of some places are exact (`PartSufficient`); proven in the widening and the accepting world.
- `PinnedF`: an entry fixed is the only witness of its place.
- `SearchAt.reads_given`: when no leaf of the search misses a place, a valid step reads only places
  fixed or given, so the records of what it reads are exact (`SearchAt.step_recs`).
- `SearchAt.witOut_iff`, `SearchAt.witRead_iff`: the entries fixed change no outcome and no read.
- `search_part`: what `search` gives for a searched rule: its error is that of the rule (`AskErr`);
  else the rep is exact for the closure of the outcomes of the steps over witnesses, the reads are
  theirs, and the records of what a valid step reads are exact.
- `search_rule_spec`: the rule of a searched place that is not a projection (`AStepPost`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW
open Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.WorldEnsure (Fit AskErr)
open Lemma.Link.QueryAStep (AStepPost AStepOk AStepSets)
open Classical

/-- The mode of a rule is `cond` only for `and`, `or` and `choose`. -/
theorem searched_mode (π : Place) : modeOf π.expr = .cond →
    (∃ os, π.expr = .and os ∨ π.expr = .or os) ∨ ∃ d bs ty, π.expr = .choose d bs ty := by
  obtain ⟨Φ, e⟩ := π
  cases e <;> simp [modeOf]

/-- Witnesses are sufficient at `π`, whatever the places given. -/
structure SufficientAt (w : Late.World) (R : Place → ARec) (π : Place) : Prop where
  full : Sufficient w R π
  part : ∀ ps, PartSufficient w R ps π

theorem sufficientAt_widening {c : Ctx} {A : Annotations} {Ch : Place → Prop} (hS : Setup c A)
    (R : Place → ARec) {π : Place} (hk : Searched π.expr) :
    SufficientAt (c.wideningCh Ch).whole R π :=
  ⟨sufficient_widening hS R hk, fun ps => partSufficient_widening hS R ps hk⟩

theorem sufficientAt_accepting {w : Late.World} (hnone : ∀ k, w.ctx.req k = none) (R : Place → ARec)
    {π : Place} (hk : Searched π.expr) : SufficientAt w R π :=
  ⟨sufficient_accepting hnone R hk, fun ps => partSufficient_accepting hnone R ps hk⟩

/-- Each entry fixed is the only witness of its place. -/
def PinnedF (w : Late.World) (R : Place → ARec) (m : Mode) (F : List Entry) : Prop :=
  ∀ ρ v, Memo.ofEntries F ρ = some v → ∀ x ∈ witnesses w.ctx ρ (R ρ).rep m, x = v

theorem pinnedF_nil (w : Late.World) (R : Place → ARec) (m : Mode) : PinnedF w R m [] :=
  fun ρ v h => by rw [Lemma.Link.s1_ofEntries_nil] at h; cases h

/-- A memo with the entries fixed put over it. -/
noncomputable def overF (F : List Entry) (M : Memo) : Memo := fun ρ =>
  match Memo.ofEntries F ρ with
  | some v => some v
  | none => M ρ

theorem overF_ext (F : List Entry) (M : Memo) : ExtOf F (overF F M) := fun ρ v h => by
  simp only [overF, h]

theorem overF_none {F : List Entry} {M : Memo} {ρ : Place} (h : Memo.ofEntries F ρ = none) :
    overF F M ρ = M ρ := by
  simp only [overF, h]

/-- Over a memo of witnesses, the entries fixed change nothing that a step reads. -/
theorem overF_eqOn {w : Late.World} {R : Place → ARec} {m : Mode} {F : List Entry}
    (hpin : PinnedF w R m F) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hs : Step w.ctx M π rs o)
    (hW : ∀ ρ ∈ rs, Memo.ofEntries F ρ ≠ none → ∀ x, M ρ = some x →
      x ∈ witnesses w.ctx ρ (R ρ).rep m) : M.EqOn (overF F M) rs := by
  intro ρ hρ
  cases hF : Memo.ofEntries F ρ with
  | none => rw [overF_none hF]
  | some v =>
    obtain ⟨x, hx⟩ := hs.defd ρ hρ
    have : x = v := hpin ρ v hF x (hW ρ hρ (by rw [hF]; simp) x hx)
    rw [hx, this]
    simp only [overF, hF]

namespace SearchAt

variable {w : Late.World} {A : Annotations} {look : eval.query.astep.Look} {heap : eval.heap.Heap}
  {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
  {mode : eval.query.astep.Mode} {fixedR : List eval.outcome.Entry} {F : List Entry}

/-- The place of an entry fixed. -/
theorem fixed_mem {ρ : Place} (h : Memo.ofEntries F ρ ≠ none) : ρ ∈ F.map (·.place) := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨e, he, rfl, -⟩ := Lemma.Link.Lists.kd_ofEntries_exists hv
  exact List.mem_map.mpr ⟨e, he, rfl⟩

/-- **A valid step reads only places fixed or given** when no leaf of the search misses a place. -/
theorem reads_given (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hm : modeOf' mode = modeOf π.expr) (hps : SufficientAt w R π)
    (hpin : PinnedF w R (modeOf π.expr) F)
    (hnm : ∀ fs q, Reach (SKF w.ctx R ps (modeOf' mode) π F) fs →
      SKF w.ctx R ps (modeOf' mode) π F fs ≠ .leaf (.miss q)) :
    ∀ M rs o, Step w.ctx M π rs o → Valid w M rs → ∀ ρ ∈ rs, ρ ∈ F.map (·.place) ++ ps := by
  intro M rs o hs hV ρ hρ
  obtain ⟨M', o', hW, hs'⟩ := hps.part (F.map (·.place) ++ ps) hs hV (fun ρ _ hp => P.allRecs ρ hp)
  have hE := overF_eqOn hpin hs' fun ρ hρ hF x hx =>
    hW ρ hρ (List.mem_append_left _ (fixed_mem hF)) x hx
  obtain ⟨gs, hr, hk⟩ := leaf_done_completeF P.total hnm (overF_ext F M')
    (fun ρ hρ hp hF x hx => by
      rw [overF_none hF] at hx
      rw [hm]
      exact hW ρ hρ (List.mem_append_right _ hp) x hx) (hs'.congr hE)
  obtain ⟨_, _, hW', -⟩ := leaf_done_soundF hr hk
  by_cases hF : Memo.ofEntries F ρ = none
  · exact List.mem_append_right _ (hW' ρ hρ hF).1
  · exact List.mem_append_left _ (fixed_mem hF)

/-- **The records of what a valid step reads are exact** when no leaf of the search misses a place. -/
theorem step_recs (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hm : modeOf' mode = modeOf π.expr) (hps : SufficientAt w R π)
    (hpin : PinnedF w R (modeOf π.expr) F)
    (hnm : ∀ fs q, Reach (SKF w.ctx R ps (modeOf' mode) π F) fs →
      SKF w.ctx R ps (modeOf' mode) π F fs ≠ .leaf (.miss q)) :
    ∀ M rs o, Step w.ctx M π rs o → Valid w M rs → ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ) :=
  fun M rs o hs hV ρ hρ => P.allRecs ρ (P.reads_given hm hps hpin hnm M rs o hs hV ρ hρ)

/-- A step over a memo that has the entries fixed and witnesses elsewhere is one over witnesses. -/
theorem wit_of_fixed (P : SearchAt w A look heap ps R place π mode fixedR F) {M : Memo}
    {rs : List Place} (hF : ExtOf F M)
    (hW : ∀ ρ ∈ rs, Memo.ofEntries F ρ = none → ∀ x, M ρ = some x →
      x ∈ witnesses w.ctx ρ (R ρ).rep (modeOf' mode))
    (hA : ∀ ρ ∈ rs, Memo.ofEntries F ρ = none → Late.ARec.Rep w ρ (R ρ)) :
    WitMemo w.ctx R (modeOf' mode) rs M ∧ ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ) := by
  constructor
  · intro ρ hρ x hx
    cases hn : Memo.ofEntries F ρ with
    | none => exact hW ρ hρ hn x hx
    | some v =>
      rw [hF ρ v hn] at hx
      cases hx
      obtain ⟨e, he, rfl, rfl⟩ := Lemma.Link.Lists.kd_ofEntries_exists hn
      exact P.fix.wit e he
  · intro ρ hρ
    cases hn : Memo.ofEntries F ρ with
    | none => exact hA ρ hρ hn
    | some v => exact P.allRecs ρ (List.mem_append_left _ (fixed_mem (by rw [hn]; simp)))

/-- **The entries fixed change no outcome of the search.** -/
theorem witOut_iff (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hpin : PinnedF w R (modeOf' mode) F) (o : Outcome) :
    WitOutF w R (modeOf' mode) F π o ↔ WitOut w R (modeOf' mode) π o := by
  constructor
  · rintro ⟨he, M, rs, hF, hW, hA, hs⟩
    obtain ⟨h1, h2⟩ := P.wit_of_fixed hF hW hA
    exact ⟨he, M, rs, h1, h2, hs⟩
  · rintro ⟨he, M, rs, hW, hA, hs⟩
    exact ⟨he, overF F M, rs, overF_ext F M,
      fun ρ hρ hn x hx => hW ρ hρ x (by rwa [overF_none hn] at hx), fun ρ hρ _ => hA ρ hρ,
      hs.congr (overF_eqOn hpin hs fun ρ hρ _ x hx => hW ρ hρ x hx)⟩

/-- **The entries fixed change no read of the search.** -/
theorem witRead_iff (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hpin : PinnedF w R (modeOf' mode) F) (ρ : Place) :
    WitReadF w R (modeOf' mode) F π ρ ↔ WitRead w R (modeOf' mode) π ρ := by
  constructor
  · rintro ⟨he, M, rs, o, hF, hW, hA, hs, hρ⟩
    obtain ⟨h1, h2⟩ := P.wit_of_fixed hF hW hA
    exact ⟨he, M, rs, o, h1, h2, hs, hρ⟩
  · rintro ⟨he, M, rs, o, hW, hA, hs, hρ⟩
    exact ⟨he, overF F M, rs, o, overF_ext F M,
      fun ρ hρ hn x hx => hW ρ hρ x (by rwa [overF_none hn] at hx), fun ρ hρ _ => hA ρ hρ,
      hs.congr (overF_eqOn hpin hs fun ρ hρ _ x hx => hW ρ hρ x hx), hρ⟩

end SearchAt

variable {w : Late.World} {A : Annotations} {look : eval.query.astep.Look} {heap : eval.heap.Heap}
  {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
  {mode : eval.query.astep.Mode} {fixedR : List eval.outcome.Entry} {F : List Entry}

/-- What the search of a searched rule gives when no place is missing, with the places `gs` fixed or
given. -/
def PartOk (nodes : List ir.program.Node) (w : Late.World) (R : Place → ARec) (gs : List Place) (π : Place)
    (heap' : eval.heap.Heap) (g : eval.query.astep.Gathered) : Prop :=
  Fit heap' 5 ∧ (∀ M rs o, Step w.ctx M π rs o → Valid w M rs → ∀ ρ ∈ rs, ρ ∈ gs) ∧
  (∀ M rs o, Step w.ctx M π rs o → Valid w M rs → ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) ∧
  ∃ sv rds, GatheredRep nodes heap' g sv rds g.any ∧
    Exact (Clo (WitOut w R (modeOf π.expr) π)) sv ∧ ∀ ρ, ρ ∈ rds ↔ WitRead w R (modeOf π.expr) π ρ

/-- A searched rule that is not a projection reads through no operand. -/
theorem throughOk_searched {w : Late.World} {π : Place} (hk : Searched π.expr)
    (hnp : ∀ e l ds ty, π.expr ≠ .project e l ds ty) (σ : Place) : ThroughOk w π σ := by
  obtain ⟨Φ, x⟩ := π
  refine throughOk_none ?_ ?_ <;>
    cases x <;> first | exact hk.elim | rfl | exact absurd rfl (hnp _ _ _ _)

/-- **The search of a searched rule.** -/
theorem search_part_of_post (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hk : Searched π.expr) (ht : ∀ q, ThroughOk w π q) (hm : modeOf' mode = modeOf π.expr)
    (hps : SufficientAt w R π) (hpin : PinnedF w R (modeOf π.expr) F)
    (more : alloc.vec.Vec eval.outcome.Place)
    {call : Result (Lemma.Link.QueryLists.DirectResult eval.query.astep.Gathered)}
    (run : call ⦃ SearchPost P.loop more ⦄) :
    call ⦃ r =>
      Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧
      (∀ e, r.1 = .Err e →
        AskErr look.ctx.program.exprs.nodes.val w A ps π r.2.1 more r.2.2 e) ∧
      ∀ g, r.1 = .Ok g → r.2.2 = more ∧
        PartOk look.ctx.program.exprs.nodes.val w R (F.map (·.place) ++ ps) π r.2.1 g ⦄ := by
  refine spec_mono run ?_
  rintro ⟨res, heap1, more1⟩ hpost
  cases res with
  | Err e =>
    obtain ⟨hK, hask⟩ := P.askErr_searched hk hm ht hpost
    exact ⟨hK, fun e' he => by cases he; exact hask, fun g hg => (by cases hg)⟩
  | Ok g =>
    obtain ⟨hK, hmo, ⟨hfit, sv, rds, hg, hex, hrd, -⟩, hnm⟩ := P.ok hpost
    refine ⟨hK, fun e he => (by cases he), fun g' hg' => ?_⟩
    cases hg'
    refine ⟨hmo, hfit, P.reads_given hm hps hpin hnm, P.step_recs hm hps hpin hnm, sv, rds, hg, ?_, fun ρ => ?_⟩
    · rw [← hm] at hpin ⊢
      exact exact_congr (clo_congr (P.witOut_iff hpin)) hex
    · rw [← hm] at hpin ⊢
      exact (hrd ρ).trans (P.witRead_iff hpin ρ)

theorem search_part (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hk : Searched π.expr) (ht : ∀ q, ThroughOk w π q) (hm : modeOf' mode = modeOf π.expr)
    (hps : SufficientAt w R π) (hpin : PinnedF w R (modeOf π.expr) F) (fixed : Slice eval.outcome.Entry)
    (hfx : fixed.val = fixedR) (more : alloc.vec.Vec eval.outcome.Place)
    (hmore : more.val.length ≤ heapRoom) :
    Lemma.Link.QueryLists.directSearch heap look place mode fixed more ⦃ r =>
      Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧
      (∀ e, r.1 = .Err e →
        AskErr look.ctx.program.exprs.nodes.val w A ps π r.2.1 more r.2.2 e) ∧
      ∀ g, r.1 = .Ok g → r.2.2 = more ∧
        PartOk look.ctx.program.exprs.nodes.val w R (F.map (·.place) ++ ps) π r.2.1 g ⦄ :=
  search_part_of_post P hk ht hm hps hpin more (P.search fixed hfx more hmore)

/-- **The rule of a searched place that is not a projection**: the search, then its result. -/
theorem search_rule_spec_of_post (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hk : Searched π.expr) (hnp : ∀ e l ds ty, π.expr ≠ .project e l ds ty)
    (hm : modeOf' mode = modeOf π.expr) (hps : SufficientAt w R π)
    (hpin : PinnedF w R (modeOf π.expr) F)
    (more : alloc.vec.Vec eval.outcome.Place)
    {call : Result (Lemma.Link.QueryLists.DirectResult eval.query.astep.Gathered)}
    (run : call ⦃ SearchPost P.loop more ⦄) :
    (do
      let (r, heap1, more1) ← call
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a ← eval.query.astep.Gathered.into_result val
        ok (core.result.Result.Ok a, heap1, more1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.astep.AResult (core.convert.FromSame
            eval.query.table.Halt) residual
        ok (r1, heap1, more1)) ⦃ r =>
      AStepPost look.ctx.program.exprs.nodes.val w A heap ps π more r ⦄ := by
  refine spec_bind (search_part_of_post P hk (throughOk_searched hk hnp) hm hps hpin more run) ?_
  rintro ⟨res, heap1, more1⟩ ⟨hK, herr, hok⟩
  dsimp only at hK herr hok
  simp only [Std.uncurry_apply_pair]
  cases res with
  | Err e =>
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
    exact ⟨hK, fun e' he => by cases he; exact herr e rfl, fun res hres => by cases hres⟩
  | Ok g =>
    obtain ⟨rfl, -, -, hA, sv, rds, hg, hex, hrd⟩ := hok g rfl
    obtain ⟨h1, h2, h3, h4⟩ := searched_exact P.env.fam.hyp hk hnp hps.full hA hex
    simp only [QueryWorld.branch_ok', bind_ok]
    refine spec_bind (gathered_into_result_spec g) ?_
    rintro a ⟨ha1, ha2⟩
    rw [spec_ok]
    refine ⟨hK, fun e he => (by cases he), fun r hr => ?_⟩
    simp only [core.result.Result.Ok.injEq] at hr
    subst hr
    exact ⟨rfl, sv, rds, by rw [ha1]; exact hg.1, by rw [ha2]; exact hg.2.1.1, hg.2.1.2.1,
      Or.inl ⟨StepPart w π, h1, h2, h3, fun ρ => (hrd ρ).trans (h4 ρ)⟩⟩

theorem search_rule_spec (P : SearchAt w A look heap ps R place π mode fixedR F)
    (hk : Searched π.expr) (hnp : ∀ e l ds ty, π.expr ≠ .project e l ds ty)
    (hm : modeOf' mode = modeOf π.expr) (hps : SufficientAt w R π)
    (hpin : PinnedF w R (modeOf π.expr) F) (fixed : Slice eval.outcome.Entry)
    (hfx : fixed.val = fixedR) (more : alloc.vec.Vec eval.outcome.Place)
    (hmore : more.val.length ≤ heapRoom) :
    (do
      let (r, heap1, more1) ← Lemma.Link.QueryLists.directSearch heap look place mode fixed more
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a ← eval.query.astep.Gathered.into_result val
        ok (core.result.Result.Ok a, heap1, more1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.astep.AResult (core.convert.FromSame
            eval.query.table.Halt) residual
        ok (r1, heap1, more1)) ⦃ r =>
      AStepPost look.ctx.program.exprs.nodes.val w A heap ps π more r ⦄ :=
  search_rule_spec_of_post P hk hnp hm hps hpin more (P.search fixed hfx more hmore)

/-- The search of a searched rule with nothing fixed. -/
theorem searchAt_plain (P : RepsAt w A look heap ps R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place π) (hk : Searched π.expr)
    (hng : ∀ l fb, π.expr ≠ .given l fb) (hm : modeOf' mode = modeOf π.expr) :
    SearchAt w A look heap ps R place π mode [] [] where
  toRepsAt := P
  toPlaceAt := Q
  fam := Or.inl (Or.inl hk)
  step := fun h => searched_mode π (hm ▸ h)
  keyed := fun _ h => by rcases h with h | h <;> rw [h] at hk <;> exact hk.elim
  fix := fixOk_nil _ _ _ _
  fixRep := .nil
  fixLen := Nat.zero_le _
  known := fun l' fb rv h => absurd h (hng l' fb)
  values := fun h => by
    subst h
    exact absurd hm.symm (modeOf_ne_values π.expr)

end Lemma.Link.QuerySearch
