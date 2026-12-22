module

public import Proofs.Query.RustAStepGiven
public import Proofs.Query.RustAStepAndOr
public import Proofs.Query.RustSearchFoldRule
public import Proofs.Query.RustSearchProject
public import Proofs.Query.RustLists1BodySpec
public import Proofs.Query.RustLists2KeyedSpec
public import Proofs.Query.WorldForce
public import Proofs.Apply.Size
public import Proofs.Steps.StepName

/-! **`abstract_step`** (`astep.rs`): the rule of the form of its node.

- `occR_sizeOf`, `good_sizeOf`: a good place of the size of a unit is in the size frame of its
  instance, whose definition has the row of the unit.
- `placeAt_of_good`: the premises of the rules at a good place that is no element.
- `astep_element`: an element binder has the empty result.
- `searchNode`, `astep_search`: the nodes whose rule is the search alone.
- `astep_fold`: the makers that are folds over their operands.
- `abstract_step_spec`: every place has `AStepPost`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Classical

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QuerySearch Lemma.Link.Follow Lemma.Link.WorldEnsure

variable {w : Late.World} {A : Annotations} {ctx : eval.context.Ctx} {rr : eval.query.astep.ReadReps}
  {heap : eval.heap.Heap} {gv : List Place} {R : Place → ARec} {place : eval.outcome.Place}
  {π : Place} {more : alloc.vec.Vec eval.outcome.Place}

/-! ## The size of a unit -/

/-- A tied occurrence of the size of a unit is the size of a unit of its definition, owned by no
member, under no operator. -/
theorem occR_sizeOf {c : Ctx} (hS : Setup c A) {d : Nat} {Γ : Scope}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {m u : Nat} {a : Ann}
    (h : OccR c.prog A d Γ ops oe ow (.sizeOf m u) a) :
    ow = none ∧ Γ = ⟨d, []⟩ ∧ ∃ (D : Definition) (t : Table) (r : UnitRow),
      c.prog.definitions[d]? = some D ∧ t ∈ D.tables ∧ r ∈ t.rows ∧ t.measure = m ∧
        r.name = u := by
  generalize hx : Expr.sizeOf m u = x at h
  cases h with
  | member hD hm =>
    have ht := ((hS.planned.htyped.2.2 _ _ hD).2.1 _ hm).2.2.2.1
    rw [← hx] at ht
    exact absurd trivial ht.not_sizeOf
  | size hD ht hr =>
    have hT := ((hS.planned.htyped.2.2 _ _ hD).2.2 _ ht _ hr).1
    rw [← hx] at hT
    exact absurd trivial hT.not_sizeOf
  | sizeOf hD ht hr =>
    simp only [Expr.sizeOf.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨rfl, rfl, _, _, _, hD, ht, hr, rfl, rfl⟩
  | part ho hp hn hg =>
    exact absurd hx.symm (ho.part_not_sizeOf hS.structural (List.of_mem_zip hp).1 hn hg m u)
  | operand ho hb => exact absurd hx.symm ((ho.operand_not_sizeOf hS.structural hb).1 m u)
  | body ho hb => exact absurd hx.symm ((ho.operand_not_sizeOf hS.structural hb).2 m u)
  | fallback ho hp =>
    have hf := (List.of_mem_zip hp).1
    exact absurd hx.symm (ho.fallback_not_sizeOf hS.structural (by
      revert hf
      cases ‹Option Expr› <;> simp [eq_comm]) m u)

/-- A good place of the size of a unit: its frame is the size frame of its instance, whose
definition has the row of the unit. -/
theorem good_sizeOf (H : TS.Hyp w A) (hg : Late.GoodP w A π) (mm u : Nat) (hx : π.expr = .sizeOf mm u) :
    π.frame = π.frame.instance.sizeFrame ∧
      ∃ (D : Definition) (e : Expr), w.ctx.prog.definitions[π.frame.instance.definition]? = some D ∧
        D.size mm u = some e := by
  obtain ⟨⟨r0, l0, d, Γ, ops, a, hd, hocc, hF, -⟩, -⟩ := hg.1.inv
  rw [hx] at hocc
  obtain ⟨hown, hΓ, D, t, r, hD, ht, hr, rfl, rfl⟩ := occR_sizeOf H.setup hocc
  subst hΓ hd
  refine ⟨?_, D, r.size, hD, Definition.size_of_mem (H.setup.planned.htyped.2.2 _ D hD).1 ht hr⟩
  obtain ⟨⟨i, bs, ow⟩, x⟩ := π
  have hl := (TS.frameW_inv hF).2.2.2
  simp only [Frame.bound, List.length_nil] at hl
  have hl0 : bs = [] := List.eq_nil_of_length_eq_zero hl
  simp only [Frame.owner] at hown
  subst hl0 hown
  rfl

theorem placeAt_of_good (H : TS.Hyp w A) (hp : PlaceRep ctx.program.exprs.nodes.val heap place π)
    (hg : Late.GoodP w A π) (hel : ¬ π.IsElement) :
    PlaceAt w A ctx.program.exprs.nodes.val heap place π :=
  ⟨hp, hg, hel, good_sizeOf H hg⟩

/-! ## An element binder -/

/-- **An element binder has no rule**: no outcome of the abstract step, and no read. -/
theorem astep_element (hel : π.IsElement) (hie : eval.query.astep.is_element ctx heap place = ok true)
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap) :
    eval.query.astep.abstract_step ctx heap rr place more ⦃ r =>
      AStepPost ctx.program.exprs.nodes.val w A heap gv π more r ⦄ := by
  unfold eval.query.astep.abstract_step
  rw [hie, bind_ok]
  simp only [↓reduceIte]
  refine spec_bind (gathered_new_spec ctx.program.exprs.nodes.val heap) ?_
  intro g hg
  refine spec_bind (gathered_into_result_spec g) ?_
  rintro a ⟨ha1, ha2⟩
  rw [spec_ok]
  refine ⟨Kept.refl hw hcs, (fun e he => by cases he), fun res hres => ?_⟩
  cases hres
  obtain ⟨Φ, x⟩ := π
  have hno : ∀ M rs o, ¬ Late.AStep w M ⟨Φ, x⟩ rs o := by
    obtain ⟨k, hk, hpos⟩ := hel
    dsimp only at hk
    subst hk
    intro M rs o h
    cases h with
    | step h he hc => exact he ⟨k, rfl, hpos⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  refine ⟨rfl, ARep.empty, [], ha1 ▸ hg.1, ?_, List.nodup_nil, Or.inl ⟨fun _ => False, exact_empty,
    fun o h => h.elim, fun o ⟨M, rs, h, _⟩ => (hno M rs o h).elim, fun ρ => ⟨fun h => (by cases h),
      fun ⟨M, rs, o, h, _⟩ => (hno M rs o (Record.aStepOwn_aStep h)).elim⟩⟩⟩
  rw [ha2]
  exact hg.2.1.1

/-! ## The search alone -/

/-- The nodes whose rule in `abstract_step` is the search alone, and its mode. -/
def searchNode : ir.program.Node → Option eval.query.astep.Mode
  | .Boolean _ | .Number _ | .Text _ | .SelfInstance | .Name _ | .Binder _
  | .Apply _ _ _ | .Unit _ | .List _ _ | .Append _ _ | .Top _ _ | .IsVeto _ => some .Pass
  | .Choose _ _ _ => some .Cond
  | _ => none

/-- The branch of `abstract_step` that runs the search alone, as extracted. -/
def searchRule (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (reps : eval.query.astep.ReadReps)
    (place : eval.outcome.Place) (mode : eval.query.astep.Mode)
    (more : alloc.vec.Vec eval.outcome.Place) :
    Result ((core.result.Result eval.query.astep.AResult eval.query.table.Halt) ×
      eval.heap.Heap × (alloc.vec.Vec eval.outcome.Place)) := do
  let s ← lift (Array.to_slice (Std.Array.empty eval.outcome.Entry))
  let (r, heap1, more1) ← eval.query.astep.search heap { ctx, reps } place mode s more
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← eval.query.astep.Gathered.into_result val
    ok (core.result.Result.Ok a, heap1, more1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.astep.AResult (core.convert.FromSame eval.query.table.Halt) residual
    ok (r1, heap1, more1)

/-- At a node of `searchNode` that is no element, `abstract_step` is `searchRule` in its mode. -/
theorem abstract_step_search {n : ir.program.Node} {mode : eval.query.astep.Mode}
    (hel : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some n)
    (hs : searchNode n = some mode) :
    eval.query.astep.abstract_step ctx heap rr place more =
      searchRule ctx heap rr place mode more := by
  unfold eval.query.astep.abstract_step searchRule
  rw [hel, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [s1_node_index ctx place _ hnode, bind_ok]
  cases n <;> simp only [searchNode, reduceCtorEq, Option.some.injEq] at hs <;> subst hs <;>
    simp only [bind_ok] <;> rfl

/-- **A node whose rule is the search alone.** -/
theorem astep_search (W : QWorld w A) (P : RepsAt w A ⟨ctx, rr⟩ heap gv R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val heap place π) {n : ir.program.Node}
    {mode : eval.query.astep.Mode}
    (hel : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some n)
    (hs : searchNode n = some mode) (hk : Searched π.expr) (hng : ∀ l fb, π.expr ≠ .given l fb)
    (hnp : ∀ e l ds ty, π.expr ≠ .project e l ds ty) (hm : modeOf' mode = modeOf π.expr)
    (hmore : more.val.length ≤ heapRoom) :
    eval.query.astep.abstract_step ctx heap rr place more ⦃ r =>
      AStepPost ctx.program.exprs.nodes.val w A heap gv π more r ⦄ := by
  rw [abstract_step_search hel hnode hs]
  unfold searchRule
  simp only [lift, bind_ok]
  exact search_rule_spec (searchAt_plain P Q hk hng hm) hk hnp hm (W.sufficient _ _ hk)
    (pinnedF_nil _ _ _) _ (by simp [Array.to_slice, Std.Array.empty]) more hmore

/-! ## The folds over the operands -/

theorem forall₂_ids {nodes : List ir.program.Node} {v : alloc.vec.Vec Usize} {es : List Expr}
    (he : List.Forall₂ (ExprRep nodes) (ids v) es) :
    List.Forall₂ (ExprRep nodes) ((alloc.vec.Vec.deref v).val.map (·.val)) es := by
  simpa [ids, alloc.vec.Vec.deref] using he

/-- **A maker that is a fold over its operands** (`prim`, `violate`, `range`, `member`, `lower`,
`upper`, `sizeOf`): the places of the operands (at `sizeOf` the row of the definition of the
instance, in its size frame), then `strict_fold`. -/
theorem astep_fold (P : RepsAt w A ⟨ctx, rr⟩ heap gv R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val heap place π)
    (hie : eval.query.astep.is_element ctx heap place = ok false) {πs : List Place}
    (hfo : foldOperands w.ctx π = some πs) :
    eval.query.astep.abstract_step ctx heap rr place more ⦃ r =>
      AStepPost ctx.program.exprs.nodes.val w A heap gv π more r ⦄ := by
  have hng : ∀ l fb, π.expr ≠ .given l fb := by
    intro l fb h
    simp [foldOperands, h] at hfo
  obtain ⟨hf, hx⟩ := Q.rep
  have fin : ∀ fold : eval.query.astep.Fold,
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) fold.operands.val πs →
      fold.violate = foldViolate π.expr →
      (do
        let (r, heap1) ← eval.query.astep.strict_fold ctx heap rr place fold
        ok (r, heap1, more)) ⦃ r => AStepPost ctx.program.exprs.nodes.val w A heap gv π more r ⦄ :=
    fun fold ho hv => spec_mono (strict_fold_rule_spec P Q hfo ho hv more)
      fun r h => astepPost_body hng h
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
    exact fin _ hvr rfl
  | violate h hg he ht =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ _ _ hf
      (forall₂_ids he))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hv, bind_ok]
    exact fin _ hvr rfl
  | @range _ a b _ _ h ha hb =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨u, hu, hur⟩ := s1_spec_exists (Lemma.Link.s1_two_ids a b)
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ
      (alloc.vec.Vec.deref u) [_, _] hf (by
        simp only [alloc.vec.Vec.deref, hur]; exact .cons ha (.cons hb .nil)))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hu, hv, bind_ok]
    exact fin _ hvr rfl
  | @member _ a b _ _ h ha hb =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨u, hu, hur⟩ := s1_spec_exists (Lemma.Link.s1_two_ids a b)
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ
      (alloc.vec.Vec.deref u) [_, _] hf (by
        simp only [alloc.vec.Vec.deref, hur]; exact .cons ha (.cons hb .nil)))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hu, hv, bind_ok]
    exact fin _ hvr rfl
  | @lower _ a _ h ha =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨u, hu, hur⟩ := s1_spec_exists (s1_one_id a)
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ
      (alloc.vec.Vec.deref u) [_] hf (by
        simp only [alloc.vec.Vec.deref, hur]; exact .cons ha .nil))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hu, hv, bind_ok]
    exact fin _ hvr rfl
  | @upper _ a _ h ha =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨u, hu, hur⟩ := s1_spec_exists (s1_one_id a)
    obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ
      (alloc.vec.Vec.deref u) [_] hf (by
        simp only [alloc.vec.Vec.deref, hur]; exact .cons ha .nil))
    simp only [foldOperands, Option.some.injEq] at hfo
    subst hfo
    simp only [hu, hv, bind_ok]
    exact fin _ hvr rfl
  | @sizeOf _ mU uU ml ul h hm hu =>
    rw [s1_node_index ctx place _ h, bind_ok]
    obtain ⟨b, hb, hbs⟩ := s1_spec_exists (Apply.is_size_frame_spec hf)
    have hbt : b = true := hbs.mpr (Q.size _ _ rfl).1
    subst hbt
    obtain ⟨j, hfi, hjI⟩ := s1_frame_inst heap hf
    obtain ⟨d, hdef, hd⟩ := s1_inst_def heap hjI
    obtain ⟨r, hr, hr1, hr2⟩ := s1_spec_exists
      (Apply.size_row_char P.env.ctxRep.1 P.env.wf.2.2.2.2 d mU uU)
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
    exact fin _ hvr rfl
  | _ => simp [foldOperands] at hfo

/-! ## Every form -/

/-- **`abstract_step` is right at every good place**: it keeps the heap and either gives the rep and
the reads of the abstract step (`AStepSets`) or reports places that are asked for (`AskErr`). -/
theorem abstract_step_spec (W : QWorld w A) (P : RepsAt w A ⟨ctx, rr⟩ heap gv R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (hg : Late.GoodP w A π)
    (hk : KnownOk ctx.program.exprs.nodes.val heap w π rr.followed)
    (hcut : ∀ e l ds ty, π.expr = .project e l ds ty → ¬ w.CutAt π.frame e)
    (hcap : heap.cells.val.length ≤ heapRoom) (hmore : more.val.length ≤ heapRoom) :
    eval.query.astep.abstract_step ctx heap rr place more ⦃ r =>
      AStepPost ctx.program.exprs.nodes.val w A heap gv π more r ⦄ := by
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have H := P.env.fam.hyp
  obtain ⟨b, hie, hb⟩ := spec_imp_exists
    (is_element_spec (ctx := ctx) rfl P.env.wf.2.2.1 (by omega) hp)
  cases b with
  | true => exact astep_element (hb.mp rfl) hie P.env.wf.2.2.1 P.env.small
  | false =>
  have hel : ¬ π.IsElement := fun h => by simpa using hb.mpr h
  have Q := placeAt_of_good H hp hg hel
  obtain ⟨-, hx⟩ := hp
  obtain ⟨Φ, x⟩ := π
  have fold : (∃ πs, foldOperands w.ctx ⟨Φ, x⟩ = some πs) →
      eval.query.astep.abstract_step ctx heap rr place more ⦃ r =>
        AStepPost ctx.program.exprs.nodes.val w A heap gv ⟨Φ, x⟩ more r ⦄ :=
    fun ⟨_, h⟩ => astep_fold P Q hie h
  have body : ∀ {lI : Usize} {l e : Expr}, x.bodyOp? = some (l, e) →
      ExprRep ctx.program.exprs.nodes.val lI.val l →
      eval.query.astep.lists.body_operator ctx heap { ctx, reps := rr } place lI more ⦃ r =>
        AStepPost ctx.program.exprs.nodes.val w A heap gv ⟨Φ, x⟩ more r ⦄ :=
    fun hb hl => spec_mono (QueryLists.body_operator_spec (look := ⟨ctx, rr⟩) W.fam P Q hl hb hmore)
      fun r h => astepPost_body (fun l' fb hx => by
        dsimp only at hx; subst hx; simp [Expr.bodyOp?] at hb) h
  dsimp only at hx
  cases hx with
  | isVeto h _ | boolean h => exact astep_search W P Q hie h rfl trivial (by simp) (by simp) rfl hmore
  | number h => exact astep_search W P Q hie h rfl trivial (by simp) (by simp) rfl hmore
  | text h => exact astep_search W P Q hie h rfl trivial (by simp) (by simp) rfl hmore
  | «self» h => exact astep_search W P Q hie h rfl trivial (by simp) (by simp) rfl hmore
  | «name» h => exact astep_search W P Q hie h rfl trivial (by simp) (by simp) rfl hmore
  | binder h => exact astep_search W P Q hie h rfl trivial (by simp) (by simp) rfl hmore
  | apply h => exact astep_search W P Q hie h rfl trivial (by simp) (by simp) rfl hmore
  | unit h => exact astep_search W P Q hie h rfl trivial (by simp) (by simp) rfl hmore
  | choose h => exact astep_search W P Q hie h rfl trivial (by simp) (by simp) rfl hmore
  | list h => exact astep_search W P Q hie h rfl trivial (by simp) (by simp) rfl hmore
  | append h => exact astep_search W P Q hie h rfl trivial (by simp) (by simp) rfl hmore
  | top h => exact astep_search W P Q hie h rfl trivial (by simp) (by simp) rfl hmore
  | givenNone h =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact given_rule_spec W P Q hk more hmore
  | givenSome h =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact given_rule_spec W P Q hk more hmore
  | project h =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact project_rule_spec P Q (W.sufficient _ _ trivial) (hcut _ _ _ _ rfl) more hmore
  | prim => exact fold ⟨_, rfl⟩
  | range => exact fold ⟨_, rfl⟩
  | lower => exact fold ⟨_, rfl⟩
  | upper => exact fold ⟨_, rfl⟩
  | member => exact fold ⟨_, rfl⟩
  | violate => exact fold ⟨_, rfl⟩
  | sizeOf =>
    obtain ⟨-, D, e, hD, he⟩ := Q.size _ _ rfl
    exact fold ⟨[⟨Φ, e⟩], by simp only [foldOperands, hD, he, Option.bind_some, Option.map_some]⟩
  | «and» h he =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact spec_mono (QueryLists.andOr_rule_spec P.env.fam P Q (Or.inl ⟨rfl, rfl⟩) he hcap)
      fun r hr => astepPost_body (by simp) hr
  | «or» h he =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact spec_mono (QueryLists.andOr_rule_spec P.env.fam P Q (Or.inr ⟨rfl, rfl⟩) he hcap)
      fun r hr => astepPost_body (by simp) hr
  | map h hl =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact body rfl hl
  | filter h hl =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact body rfl hl
  | sort h hl =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact body rfl hl
  | find h hl =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact body rfl hl
  | any h hl =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact body rfl hl
  | all h hl =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact body rfl hl
  | sum h hl =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact body rfl hl
  | product h hl =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact body rfl hl
  | first h hl =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact spec_mono (QueryLists.end_spec (look := ⟨ctx, rr⟩) (first := true) P.env.fam P Q hl hmore)
      fun r hr => astepPost_end (first := true) hr
  | last h hl =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact spec_mono (QueryLists.end_spec (look := ⟨ctx, rr⟩) (first := false) P.env.fam P Q hl hmore)
      fun r hr => astepPost_end (first := false) hr
  | unique h hl =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact spec_mono (QueryLists.keyed_spec (look := ⟨ctx, rr⟩) W.fam P Q hl (Or.inl ⟨rfl, rfl⟩) hcap hmore)
      fun r hr => astepPost_keyed (Or.inl rfl) hr
  | index h hl =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact spec_mono (QueryLists.keyed_spec (look := ⟨ctx, rr⟩) W.fam P Q hl (Or.inr ⟨rfl, rfl⟩) hcap hmore)
      fun r hr => astepPost_keyed (Or.inr rfl) hr
  | lookup h ht hks =>
    unfold eval.query.astep.abstract_step
    rw [hie, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [s1_node_index ctx place _ h, bind_ok]
    simp only [bind_ok]
    exact spec_mono (QueryLists.lookup_spec (look := ⟨ctx, rr⟩) W.fam P Q hcap hmore)
      fun r hr => astepPost_lookup hr

end Lemma.Link.QueryAStep
