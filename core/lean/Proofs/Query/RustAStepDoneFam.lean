module

public import Proofs.Query.RustAStepSearch
public import Proofs.Query.RustAStepDone
public import Proofs.Query.RustAStepJunction
public import Proofs.Query.RustAStepFold

/-! sl-run-8, determinism of `abstract_step` per family: `Err` exactly when the Lean model of the
error of the rule holds (`AStepDet`), over the sets of the places given. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch Lemma.Link.QueryLists
open Classical

/-- **A run of `abstract_step` ends `Err` exactly when `E` holds.** -/
def AStepDet (E : Prop)
    (r : (core.result.Result eval.query.astep.AResult eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place) : Prop :=
  (∀ q, r.1 = .Err q → E) ∧ (∀ res, r.1 = .Ok res → ¬ E)

/-- **The error of a search at `π`**: a leaf of its tree misses a place. -/
def SearchErr (c : Ctx) (R : Place → ARec) (ps : List Place) (π : Place) : Prop :=
  ∃ q, Missed (SK c R ps (modeOf π.expr) π)
    (fun gs => Reach (SK c R ps (modeOf π.expr) π) gs ∧ (SK c R ps (modeOf π.expr) π gs).IsLeaf) q

/-- `SearchErr` is the same for any two sets of records exact for the places given. -/
theorem searchErr_iff {w : World} {R R' : Place → ARec} {ps : List Place} {π : Place}
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ ps, ARec.Rep w ρ (R' ρ)) (c : Ctx) :
    SearchErr c R ps π ↔ SearchErr c R' ps π := by
  unfold SearchErr
  exact exists_congr fun q => missed_records_iff hA hA' q

/-- **`abstract_step` at a searched place ends `Err` exactly when its search misses a place.** -/
theorem astep_search_det {fam : Expr → Prop} (hSA : StepAt fam) (hGG : StepRefinesGrow.given) (hProj : StepRefinesGrow.project)
    (hNB : StepRefinesGrow.nameBinder)
    {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {π : Place}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost Lim : Nat} {Ob : List RoomLedger.SObj}
    (hC : CtxRep ctx heap w.ctx) (hWf : WfCtx ctx heap) (hR : w.ctx.Representable)
    (hδ : w.ctx.δ = δRust) (hn : WfExprs ctx.program.exprs.nodes.val) (hcs : CellsSmall heap)
    (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R) (hlimit : limit.val = w.depthLimit)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hk : Searched π.expr) (hnp : ∀ e l ds ty, π.expr ≠ .project e l ds ty)
    (hao : ∀ es, π.expr ≠ .and es ∧ π.expr ≠ .or es)
    (hie : eval.query.astep.is_element ctx heap place = ok false) (hel : ¬ π.IsElement)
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
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepDet (SearchErr w.ctx R ps π) r ⦄ := by
  obtain ⟨n, mode, hnode, hs, hmode⟩ := searchNode_of_expr hp.2 hk hnp hao
  rw [abstract_step_search hie hnode hs]
  unfold searchRule
  simp only [lift, bind_ok]
  refine spec_bind (search_rule hSA hGG hProj hNB H hann hC hWf hR hδ hn hcs hD h hlimit hp hfam hfits hx hk
    hnp hel hmode hA hg hgπ hsuf hps hRF hcost pay hCr hroom hLim hmore) ?_
  rintro ⟨res, heap1, depths1, more1⟩ ⟨hpost, -⟩
  obtain ⟨-, -, -, -, -, hrest⟩ := hpost
  cases res with
  | Err q =>
    simp only [Std.uncurry_apply_pair]
    rw [QueryWorld.branch_err', bind_ok]
    dsimp only
    rw [QueryWorld.from_residual_err', bind_ok, spec_ok]
    obtain ⟨σ, ms, -, -, -, hiff, -⟩ := hrest
    exact ⟨fun _ _ => ⟨σ, (hiff σ).mp List.mem_cons_self⟩, fun _ hr => by cases hr⟩
  | Ok g =>
    simp only [Std.uncurry_apply_pair]
    rw [QueryWorld.branch_ok', bind_ok]
    dsimp only
    obtain ⟨-, hno, -⟩ := hrest
    refine spec_bind (gathered_into_result_spec g) ?_
    rintro a -
    rw [spec_ok]
    refine ⟨fun _ hq => ?_, fun _ _ hE => ?_⟩
    · cases hq
    · obtain ⟨q, hq⟩ := hE
      exact hno q hq

/-! ## `and` and `or` -/

/-- `andOr_tail_spec` for determinism: the junction ends `Err` exactly when a place it scans has no
set given. -/
theorem andOr_tail_det {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {Φ : Ir.Frame} {op : Expr} {es : List Expr} {b : Bool}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R)
    (hE : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hsz : ∀ ρ ∈ ps, (R ρ).rep.size + 2 ≤ Usize.max)
    (hx : (op = .and es ∧ b = false) ∨ (op = .or es ∧ b = true))
    {qs : alloc.vec.Vec eval.outcome.Place}
    (hq : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) qs.val (andOrPlaces Φ es))
    (hroomH : heap.cells.val.length + (andOrPlaces Φ es).length + 3 ≤ Usize.max)
    (hroomR : (andOrPlaces Φ es).length + 3 ≤ Usize.max) (more : alloc.vec.Vec eval.outcome.Place) :
    (do
      let g ← eval.query.astep.Gathered.new
      let s2 := alloc.vec.Vec.deref qs
      let (r, heap1, g1) ←
        eval.query.astep.lists.junction heap { ctx, reps := rr, limit } none s2 b g
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a ← eval.query.astep.Gathered.into_result g1
        ok (core.result.Result.Ok a, heap1, depths, more)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.astep.AResult (core.convert.FromSame eval.outcome.Place) residual
        ok (r1, heap1, depths, more)) ⦃ r =>
      AStepDet (∃ π ∈ jScan b R (andOrPlaces Φ es), π ∉ ps) r ⦄ := by
  refine spec_bind (gathered_new_spec ctx.program.exprs.nodes.val heap) ?_
  intro g hg
  refine spec_bind (andOr_junction_spec (look := { ctx, reps := rr, limit }) hn hw hrr hE hsz hx
    (ps := alloc.vec.Vec.deref qs) (by rw [deref_val]; exact hq) hg hroomH hroomR) ?_
  rintro ⟨res, heap1, g1⟩ ⟨herr, hok⟩
  simp only [Std.uncurry_apply_pair]
  cases res with
  | Err q =>
    rw [QueryWorld.branch_err', bind_ok]
    dsimp only
    rw [QueryWorld.from_residual_err', bind_ok, spec_ok]
    obtain ⟨-, -, k, σ, hk, hσ, -, -⟩ := herr q rfl
    refine ⟨fun _ _ => ⟨σ, List.mem_of_getElem? hk, hσ⟩, fun _ hr => ?_⟩
    cases hr
  | Ok u =>
    rw [QueryWorld.branch_ok', bind_ok]
    dsimp only
    obtain ⟨hall, -⟩ := hok u rfl
    refine spec_bind (gathered_into_result_spec g1) ?_
    rintro a -
    rw [spec_ok]
    refine ⟨fun _ hq => ?_, fun _ _ hE => ?_⟩
    · cases hq
    · obtain ⟨π, hπ, hn⟩ := hE
      exact hn (hall π hπ)

/-- **`abstract_step` at `and` and `or` ends `Err` exactly when a place of its scan (`jScan`) has no
set given.** -/
theorem astep_andOr_det {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {Φ : Ir.Frame} {op : Expr}
    {es : List Expr} {b : Bool}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R)
    (hE : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hsz : ∀ ρ ∈ ps, (R ρ).rep.size + 2 ≤ Usize.max)
    (hx : (op = .and es ∧ b = false) ∨ (op = .or es ∧ b = true))
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, op⟩)
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (hroomE : es.length + 2 ≤ Usize.max)
    (hroomH : heap.cells.val.length + (andOrPlaces Φ es).length + 3 ≤ Usize.max)
    (hroomR : (andOrPlaces Φ es).length + 3 ≤ Usize.max) (more : alloc.vec.Vec eval.outcome.Place) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepDet (∃ π ∈ jScan b R (andOrPlaces Φ es), π ∉ ps) r ⦄ := by
  obtain ⟨hf, hex⟩ := hp
  unfold eval.query.astep.abstract_step
  rw [hie, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hex with
    | and h he =>
      rw [s1_node_index ctx place _ h, bind_ok]
      obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ _ _ hf
        (forall₂_ids he))
      have hlen : (es.map fun e => (⟨Φ, e⟩ : Place)).length + 2 ≤ Usize.max := by simpa using hroomE
      obtain ⟨qs, hqs, hqr⟩ := s1_spec_exists (distinct_spec hn hw (ps := alloc.vec.Vec.deref v)
        (by rw [deref_val]; exact hvr) hlen)
      simp only [bind_ok, hv, hqs]
      exact andOr_tail_det hn hw hrr hE hsz (Or.inl ⟨rfl, rfl⟩) hqr hroomH hroomR more
  · cases hex with
    | or h he =>
      rw [s1_node_index ctx place _ h, bind_ok]
      obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ _ _ hf
        (forall₂_ids he))
      have hlen : (es.map fun e => (⟨Φ, e⟩ : Place)).length + 2 ≤ Usize.max := by simpa using hroomE
      obtain ⟨qs, hqs, hqr⟩ := s1_spec_exists (distinct_spec hn hw (ps := alloc.vec.Vec.deref v)
        (by rw [deref_val]; exact hvr) hlen)
      simp only [bind_ok, hv, hqs]
      exact andOr_tail_det hn hw hrr hE hsz (Or.inr ⟨rfl, rfl⟩) hqr hroomH hroomR more

/-! ## Folded makers -/

/-- `fold_tail_spec` for determinism. -/
theorem fold_tail_det {fam : Expr → Prop} {hSA : StepAt fam} {A : Annotations} {LL : Limits}
    {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
    {πs : List Place} {Cost Lim : Nat} (P : FoldPrem hSA A LL w ctx heap depths limit rr ps R place π πs Cost Lim)
    {fold : eval.query.astep.Fold}
    (ho : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) fold.operands.val πs)
    (hvio : fold.violate = foldViolate π.expr)
    (more : alloc.vec.Vec eval.outcome.Place) :
    (do
      let (r, heap1, depths1) ← eval.query.astep.strict_fold ctx heap depths limit rr place fold
      ok (r, heap1, depths1, more)) ⦃ r =>
      AStepDet (∃ ρ ∈ readPrefix ps R πs, ρ ∉ ps) r ⦄ := by
  refine spec_bind (strict_fold_rule_read hSA P.hH P.hann P.hC P.hWf P.hR P.hδ P.hn P.hcs P.hD P.hreps
    P.hlimit P.hfo ho hvio P.hsz P.hp P.hfam P.hfits P.hx P.hA P.hg P.hgπ P.hRF P.hcost P.hCost
    P.hCostN P.hroomL P.hLim P.hroom) ?_
  rintro ⟨res, heap1, depths1⟩ ⟨⟨-, -, -, -, -, ⟨-, hdE, hdO⟩, -⟩, -⟩
  simp only [Std.uncurry_apply_pair]
  rw [spec_ok]
  refine ⟨fun q hq => hdE q hq, fun r hr hE => ?_⟩
  obtain ⟨ρ, hρ, hn⟩ := hE
  exact hn (hdO r hr ρ hρ)

/-- **`abstract_step` at a folded maker ends `Err` exactly when an operand it reads in order
(`readPrefix`) has no set given.** -/
theorem astep_fold_det {fam : Expr → Prop} {hSA : StepAt fam} {A : Annotations} {LL : Limits}
    {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
    {πs : List Place} {Cost Lim : Nat}
    (P : FoldPrem hSA A LL w ctx heap depths limit rr ps R place π πs Cost Lim)
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (more : alloc.vec.Vec eval.outcome.Place) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepDet (∃ ρ ∈ readPrefix ps R πs, ρ ∉ ps) r ⦄ := by
  have hfo := P.hfo
  obtain ⟨hf, hx⟩ := P.hp
  unfold eval.query.astep.abstract_step
  rw [hie, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨Φ, x⟩ := π
  cases hx with
  | prim h he =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ _ _ hf
      (forall₂_ids he))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hv, bind_ok]
    exact fold_tail_det P (fold := { operands := v, violate := false }) hvr rfl more
  | violate h hg he ht =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ _ _ hf
      (forall₂_ids he))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hv, bind_ok]
    exact fold_tail_det P (fold := { operands := v, violate := true }) hvr rfl more
  | @range _ a b _ _ h ha hb =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨u, hu, hur⟩ := s1_spec_exists (Lists.two_ids_spec a b)
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ
      (alloc.vec.Vec.deref u) [_, _] hf (by
        simp only [alloc.vec.Vec.deref, hur]; exact .cons ha (.cons hb .nil)))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hu, hv, bind_ok]
    exact fold_tail_det P (fold := { operands := v, violate := false }) hvr rfl more
  | @member _ a b _ _ h ha hb =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨u, hu, hur⟩ := s1_spec_exists (Lists.two_ids_spec a b)
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ
      (alloc.vec.Vec.deref u) [_, _] hf (by
        simp only [alloc.vec.Vec.deref, hur]; exact .cons ha (.cons hb .nil)))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hu, hv, bind_ok]
    exact fold_tail_det P (fold := { operands := v, violate := false }) hvr rfl more
  | @lower _ a _ h ha =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨u, hu, hur⟩ := s1_spec_exists (s1_one_id a)
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ
      (alloc.vec.Vec.deref u) [_] hf (by
        simp only [alloc.vec.Vec.deref, hur]; exact .cons ha .nil))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hu, hv, bind_ok]
    exact fold_tail_det P (fold := { operands := v, violate := false }) hvr rfl more
  | @upper _ a _ h ha =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨u, hu, hur⟩ := s1_spec_exists (s1_one_id a)
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ
      (alloc.vec.Vec.deref u) [_] hf (by
        simp only [alloc.vec.Vec.deref, hur]; exact .cons ha .nil))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hu, hv, bind_ok]
    exact fold_tail_det P (fold := { operands := v, violate := false }) hvr rfl more
  | @sizeOf _ mU uU ml ul h hm hu =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨b, hb, hbs⟩ := s1_spec_exists (Apply.is_size_frame_spec hf)
    have hΦ0 := P.hsz _ _ rfl
    have hbt : b = true := hbs.mpr hΦ0
    subst hbt
    obtain ⟨j, hfi, hjI⟩ := s1_frame_inst heap hf
    obtain ⟨d, hdef, hd⟩ := s1_inst_def heap hjI
    obtain ⟨r, hr, hr1, hr2⟩ := s1_spec_exists (Apply.size_row_char P.hC.1 P.hWf.2.2.2.2 d mU uU)
    simp only [foldOperands] at hfo
    obtain ⟨D, hD, hfo⟩ := Option.bind_eq_some_iff.mp hfo
    obtain ⟨e, he, hfo⟩ := Option.map_eq_some_iff.mp hfo
    subst hfo
    have hDd : w.ctx.prog.definitions[d.val]? = some D := by rw [hd.1]; exact hD
    obtain ⟨i, rfl⟩ := hr2 D e hDd (by rw [hm.1, hu.1]; exact he)
    obtain ⟨D', e', hD', he', hee⟩ := hr1 i rfl
    rw [hDd] at hD'
    cases hD'
    have hee' : e' = e := by
      rw [hm.1, hu.1] at he'
      exact Option.some.inj (he'.symm.trans he)
    subst hee'
    obtain ⟨u, hu', hur⟩ := s1_spec_exists (s1_one_id i)
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ
      (alloc.vec.Vec.deref u) [e'] hf (by
        simp only [alloc.vec.Vec.deref, hur]; exact .cons hee .nil))
    simp only [hb, massert, ↓reduceIte, hfi, hdef, hr, hu', hv, bind_ok]
    exact fold_tail_det P (fold := { operands := v, violate := false }) hvr rfl more
  | _ => simp [foldOperands] at hfo

/-! ## Elements -/

/-- **`abstract_step` at an element never ends `Err`.** -/
theorem astep_element_det {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {reps : eval.query.astep.ReadReps}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place}
    (hie : eval.query.astep.is_element ctx heap place = ok true) :
    eval.query.astep.abstract_step ctx heap depths limit reps place more ⦃ r =>
      AStepDet False r ⦄ := by
  rw [abstract_step_element hie]
  refine spec_bind (gathered_new_spec ctx.program.exprs.nodes.val heap) ?_
  intro g _
  refine spec_bind (gathered_into_result_spec g) ?_
  rintro a -
  rw [spec_ok]
  refine ⟨fun _ hq => ?_, fun _ _ h => h⟩
  cases hq

/-! ## The errors of the families do not depend on the exact records -/

/-- The scan of a junction reaches a place without a set the same way for any records that agree
on `mayNot` at the places given. -/
theorem jScanErr_iff {b : Bool} {R R' : Place → ARec} {ps : List Place}
    (hm : ∀ ρ ∈ ps, (R ρ).rep.mayNot b = (R' ρ).rep.mayNot b) :
    ∀ πs : List Place, (∃ π ∈ jScan b R πs, π ∉ ps) ↔ (∃ π ∈ jScan b R' πs, π ∉ ps)
  | [] => by simp [jScan]
  | ρ :: πs => by
    by_cases hρ : ρ ∈ ps
    · have ih := jScanErr_iff hm πs
      have key : ∀ L : List Place, (∃ π ∈ ρ :: L, π ∉ ps) ↔ ∃ π ∈ L, π ∉ ps := fun L =>
        ⟨fun ⟨π, h1, h2⟩ => by
          rcases List.mem_cons.mp h1 with rfl | h1
          · exact absurd hρ h2
          · exact ⟨π, h1, h2⟩,
         fun ⟨π, h1, h2⟩ => ⟨π, List.mem_cons_of_mem _ h1, h2⟩⟩
      simp only [jScan, hm ρ hρ]
      rw [key, key]
      split
      · exact ih
      · simp
    · exact ⟨fun _ => ⟨ρ, by simp [jScan], hρ⟩, fun _ => ⟨ρ, by simp [jScan], hρ⟩⟩

theorem jScanErr_records_iff {w : World} {b : Bool} {R R' : Place → ARec} {ps : List Place}
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ ps, ARec.Rep w ρ (R' ρ)) (πs : List Place) :
    (∃ π ∈ jScan b R πs, π ∉ ps) ↔ (∃ π ∈ jScan b R' πs, π ∉ ps) :=
  jScanErr_iff (fun ρ hρ => Bool.eq_iff_iff.mpr
    ((Decide.rep_mayNot (hA ρ hρ) b).trans (Decide.rep_mayNot (hA' ρ hρ) b).symm)) πs

open Classical in
/-- The reads in order of a strict rule are the same for any records that agree on emptiness at the
places given. -/
theorem readPrefix_congr {R R' : Place → ARec} {ps : List Place}
    (he : ∀ ρ ∈ ps, (R ρ).rep.isEmptyB = (R' ρ).rep.isEmptyB) :
    ∀ πs : List Place, readPrefix ps R πs = readPrefix ps R' πs
  | [] => rfl
  | ρ :: πs => by
    have hs : Stops ps R ρ ↔ Stops ps R' ρ :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← he ρ h1]; exact h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by rw [he ρ h1]; exact h2⟩⟩
    simp only [readPrefix, hs, readPrefix_congr he πs]

theorem readPrefix_records {w : World} {R R' : Place → ARec} {ps : List Place}
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hA' : ∀ ρ ∈ ps, ARec.Rep w ρ (R' ρ)) (πs : List Place) :
    readPrefix ps R πs = readPrefix ps R' πs :=
  readPrefix_congr (fun ρ hρ => Bool.eq_iff_iff.mpr
    ((Decide.rep_isEmpty (hA ρ hρ)).trans (Decide.rep_isEmpty (hA' ρ hρ)).symm)) πs

/-! ## From `AStepDet` to the semantic form -/

/-- **The step is done** at the places `gs` given, for the error model `E` of its rule: no set of
records exact for `gs` has the error. -/
def StepDoneOf (w : World) (gs : List Place) (E : (Place → ARec) → Prop) : Prop :=
  ∀ R, (∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) → ¬ E R

/-- **`Ok → StepDone`, `Err → ¬ StepDone`**, from `AStepDet` at one exact set of records and an
error model that does not depend on the exact records. -/
theorem stepDone_of_det {w : World} {gs : List Place} {E : (Place → ARec) → Prop}
    (hinv : ∀ R R', (∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) → (∀ ρ ∈ gs, ARec.Rep w ρ (R' ρ)) →
      (E R ↔ E R'))
    {R : Place → ARec} (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ))
    {r : (core.result.Result eval.query.astep.AResult eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (hd : AStepDet (E R) r) :
    (∀ q, r.1 = .Err q → ¬ StepDoneOf w gs E) ∧ (∀ res, r.1 = .Ok res → StepDoneOf w gs E) :=
  ⟨fun q hq hD => hD R hA (hd.1 q hq),
    fun res hr R' hA' hE => hd.2 res hr ((hinv R R' hA hA').mpr hE)⟩

end Lemma.Link.QueryAStep
