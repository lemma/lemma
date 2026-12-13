module

public import Proofs.Query.RustAStepSearch
public import Proofs.Query.RustSearchFoldRule
public import Proofs.Apply.Size
public import Proofs.Steps.StepName

/-! Part C7c of goal 5: **`abstract_step` at a folded maker** (`prim`, `violate`, `range`,
`member`, `lower`, `upper`, `sizeOf`): the places of the operands (`places_of`; at `sizeOf` the
row of the table of the definition of the instance, in its size frame), then `strict_fold`
(`strict_fold_rule`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch
open Classical

/-- The premises of `strict_fold_rule` at `π`, but the operands of the fold: `StepAt`, the world,
the reps of the context and of the sets given, the costs and the rooms. -/
structure FoldPrem {fam : Expr → Prop} (hSA : StepAt fam) (A : Annotations) (LL : Limits)
    (w : World) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (depths : eval.query.table.DepthTable) (limit : Usize) (rr : eval.query.astep.ReadReps)
    (ps : List Place) (R : Place → ARec) (place : eval.outcome.Place) (π : Place)
    (πs : List Place) (Cost Lim : Nat) : Prop where
  hH : TS.Hyp w A LL
  hann : w.ctx.ann = A
  hC : CtxRep ctx heap w.ctx
  hWf : WfCtx ctx heap
  hR : w.ctx.Representable
  hδ : w.ctx.δ = δRust
  hn : WfExprs ctx.program.exprs.nodes.val
  hcs : CellsSmall heap
  hD : DepthRep ctx.program.exprs.nodes.val heap depths
  hreps : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R
  hlimit : limit.val = w.depthLimit
  hfo : foldOperands w.ctx π = some πs
  hsz : ∀ m u, π.expr = .sizeOf m u → π.frame = π.frame.instance.sizeFrame
  hp : PlaceRep ctx.program.exprs.nodes.val heap place π
  hfam : fam π.expr
  hfits : ∀ q, π.expr = .number q → Fits q
  hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u
  hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)
  hg : ∀ ρ ∈ ps, GoodP w A ρ
  hgπ : GoodP w A π
  hRF : TS.RowsFixed w
  hcost : ∀ fs, Reach (SK w.ctx R ps .values π) fs →
    TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) π
  hCost : ∀ fs rs o, Reach (SK w.ctx R ps .values π) fs →
      stepRes w.ctx π (nodeEntries [] fs) = .done rs o →
    16 + 4 * max rs.dedup.length o.listLen + suppliedCost w.ctx π + shapeCost π ≤ Cost
  hCostN : 16 + suppliedCost w.ctx π + shapeCost π ≤ Cost
  hroomL : FoldGate R π πs → LoopRoom (foldEnv ctx heap w R ps π πs Cost) Lim rr
  hLim : Lim + 2 ^ 45 ≤ Usize.max
  hroom : πs.dedup.length + 2 ≤ Usize.max

/-- A folded maker is no element and no list operator. -/
theorem fold_errHyps {w : World} {π : Place} {πs : List Place}
    (hfo : foldOperands w.ctx π = some πs) :
    ¬ π.IsElement ∧ ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩ := by
  obtain ⟨Φ, x⟩ := π
  refine ⟨fun hel => ?_, fun l b hb => ?_⟩
  · obtain ⟨k, hk, -⟩ := hel
    simp only at hk
    subst hk
    simp [foldOperands] at hfo
  · cases x <;> simp only [Expr.bodyOp?, reduceCtorEq] at hb <;> simp [foldOperands] at hfo

/-- `strict_fold` with the operands of `π`, then `more` kept: `AStepFull`. -/
theorem fold_tail_spec {fam : Expr → Prop} {hSA : StepAt fam} {A : Annotations} {LL : Limits}
    {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
    {πs : List Place} {Cost Lim : Nat} (P : FoldPrem hSA A LL w ctx heap depths limit rr ps R place π πs Cost Lim)
    {fold : eval.query.astep.Fold}
    (ho : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) fold.operands.val πs)
    (hvio : fold.violate = foldViolate π.expr) (hng : ∀ l fb, π.expr ≠ .given l fb)
    (more : alloc.vec.Vec eval.outcome.Place) :
    (do
      let (r, heap1, depths1) ← eval.query.astep.strict_fold ctx heap depths limit rr place fold
      ok (r, heap1, depths1, more)) ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps π heap more r ∧ AStepGrow heap more (foldGrowth R π πs (foldEnv ctx heap w R ps π πs Cost)) r ⦄ := by
  obtain ⟨hel, hc⟩ := fold_errHyps P.hfo
  refine spec_bind (strict_fold_rule_read hSA P.hH P.hann P.hC P.hWf P.hR P.hδ P.hn P.hcs P.hD P.hreps
    P.hlimit P.hfo ho hvio P.hsz P.hp P.hfam P.hfits P.hx P.hA P.hg P.hgπ P.hRF P.hcost P.hCost
    P.hCostN P.hroomL P.hLim P.hroom) ?_
  rintro ⟨res, heap1, depths1⟩ ⟨⟨hx1, hw1, hcs1, hD1, herr, -, hok⟩, hcl⟩
  simp only [Std.uncurry_apply_pair]
  rw [spec_ok]
  refine ⟨⟨⟨hx1, hw1, hcs1, hD1, fun q hq => ?_, fun r hr => ?_⟩, fun q hq => ?_⟩, hcl,
    Nat.le_add_right _ _⟩
  · obtain ⟨k, hk, ⟨⟨σ, hσ, hσp⟩, -⟩, -⟩ := herr q hq
    obtain ⟨σ', hσ', hqr⟩ := Lists.forall₂_getElem?_left ho hk
    rw [hσ] at hσ'
    cases hσ'
    exact ⟨σ, [], [], placeRep_mono (nodesMono_refl _) hx1 hqr, hσp, by simp, .nil,
      (fun _ h => by cases h), List.nodup_singleton _⟩
  · obtain ⟨a, rds, ha, hex, hrds, hnd, hrd⟩ := hok r hr
    exact ⟨rfl, a, rds, ha, hrds, hnd, astepSets_stepOut hng hex hrd⟩
  · obtain ⟨k, hk, -, σ, hσ, hrd⟩ := herr q hq
    obtain ⟨σ', hσ', hqr⟩ := Lists.forall₂_getElem?_left ho hk
    rw [hσ] at hσ'
    cases hσ'
    refine ⟨σ, [], placeRep_mono (nodesMono_refl _) hx1 hqr, by simp, fun σ' hσ' => ?_⟩
    simp only [List.mem_singleton] at hσ'
    subst hσ'
    exact Or.inr ⟨hel, hc, hrd.readIf⟩

/-- The actual id source, including the selected definition row for a size. -/
def FoldIds (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (place : eval.outcome.Place)
    (ids : alloc.vec.Vec Usize) (violate : Bool) : ir.program.Node → Prop
  | .Prim _ es => ids = es ∧ violate = false
  | .Violate _ es _ => ids = es ∧ violate = true
  | .Range a b | .Member a b =>
    eval.copies.two_ids a b = ok ids ∧ ids.val = [a,b] ∧ violate = false
  | .Lower a | .Upper a => eval.copies.one_id a = ok ids ∧ ids.val = [a] ∧ violate = false
  | .SizeOf m u => ∃ j d e, eval.units.is_size_frame heap place.frame = ok true ∧
    eval.cells.frame_instance heap place.frame = ok j ∧ eval.cells.instance_definition heap j = ok d ∧
    ctx.size_row d m u = ok (some e) ∧ eval.copies.one_id e = ok ids ∧ ids.val = [e] ∧ violate = false
  | _ => False

theorem foldSource {fam : Expr → Prop} {hSA : StepAt fam} {A : Annotations} {LL : Limits}
    {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
    {πs : List Place} {Cost Lim : Nat}
    (P : FoldPrem hSA A LL w ctx heap depths limit rr ps R place π πs Cost Lim)
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (more : alloc.vec.Vec eval.outcome.Place) :
    ∃ n ids, ∃ fold : eval.query.astep.Fold,
      ctx.program.exprs.nodes.val[place.expr.val]? = some n ∧ FoldIds ctx heap place ids fold.violate n ∧
      eval.reads.places_of place.frame ids.deref = ok fold.operands ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) fold.operands.val πs ∧
      fold.violate = foldViolate π.expr ∧
      eval.query.astep.abstract_step ctx heap depths limit rr place more = (do
        let (r, heap1, depths1) ← eval.query.astep.strict_fold ctx heap depths limit rr place fold
        ok (r, heap1, depths1, more)) := by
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
    exact ⟨_,_,⟨v,false⟩,h,⟨rfl,rfl⟩,hv,hvr,rfl,rfl⟩
  | violate h hg he ht =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ _ _ hf
      (forall₂_ids he))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hv, bind_ok]
    exact ⟨_,_,⟨v,true⟩,h,⟨rfl,rfl⟩,hv,hvr,rfl,rfl⟩
  | @range _ a b _ _ h ha hb =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨u, hu, hur⟩ := s1_spec_exists (Lists.two_ids_spec a b)
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ
      (alloc.vec.Vec.deref u) [_, _] hf (by
        simp only [alloc.vec.Vec.deref, hur]; exact .cons ha (.cons hb .nil)))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hu, hv, bind_ok]
    exact ⟨_,_,⟨v,false⟩,h,⟨hu,hur,rfl⟩,hv,hvr,rfl,rfl⟩
  | @member _ a b _ _ h ha hb =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨u, hu, hur⟩ := s1_spec_exists (Lists.two_ids_spec a b)
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ
      (alloc.vec.Vec.deref u) [_, _] hf (by
        simp only [alloc.vec.Vec.deref, hur]; exact .cons ha (.cons hb .nil)))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hu, hv, bind_ok]
    exact ⟨_,_,⟨v,false⟩,h,⟨hu,hur,rfl⟩,hv,hvr,rfl,rfl⟩
  | @lower _ a _ h ha =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨u, hu, hur⟩ := s1_spec_exists (s1_one_id a)
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ
      (alloc.vec.Vec.deref u) [_] hf (by
        simp only [alloc.vec.Vec.deref, hur]; exact .cons ha .nil))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hu, hv, bind_ok]
    exact ⟨_,_,⟨v,false⟩,h,⟨hu,hur,rfl⟩,hv,hvr,rfl,rfl⟩
  | @upper _ a _ h ha =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨u, hu, hur⟩ := s1_spec_exists (s1_one_id a)
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ
      (alloc.vec.Vec.deref u) [_] hf (by
        simp only [alloc.vec.Vec.deref, hur]; exact .cons ha .nil))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hu, hv, bind_ok]
    exact ⟨_,_,⟨v,false⟩,h,⟨hu,hur,rfl⟩,hv,hvr,rfl,rfl⟩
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
    exact ⟨_,_,⟨v,false⟩,h,⟨j,d,i,hb,hfi,hdef,hr,hu',hur,rfl⟩,hv,hvr,rfl,rfl⟩
  | _ => simp [foldOperands] at hfo

/-- **`abstract_step` at a folded maker**: the operands, then `strict_fold` (`strict_fold_rule`). -/
theorem astep_fold_spec {fam : Expr → Prop} {hSA : StepAt fam} {A : Annotations} {LL : Limits}
    {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {π : Place}
    {πs : List Place} {Cost Lim : Nat}
    (P : FoldPrem hSA A LL w ctx heap depths limit rr ps R place π πs Cost Lim)
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (more : alloc.vec.Vec eval.outcome.Place) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps π heap more r ∧ AStepGrow heap more (foldGrowth R π πs (foldEnv ctx heap w R ps π πs Cost)) r ⦄ := by
  have hfo := P.hfo
  have hng : ∀ l fb, π.expr ≠ .given l fb := by
    intro l fb h
    simp [foldOperands, h] at hfo
  obtain ⟨_,_,fold,-,-,-,ho,hvio,eq⟩ := foldSource P hie more
  rw [eq]
  exact fold_tail_spec P ho hvio hng more

end Lemma.Link.QueryAStep
