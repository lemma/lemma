module

public import Proofs.Query.RustSearchRule
public import Proofs.Query.RustSearchMember

/-! Part C7a of goal 5 (run 9): the rule of a projection (`abstract_step` at `Node::Project` in
`astep.rs`): the search in the mode `Pass` (`search_part`), then `abstract_member`
(`abstract_member_spec`), the second joined into the first by `Gathered::join`.

- `gathered_join_spec`: `Gathered::join` joins the reps and adds the reads of the other result,
  each once, in order (`readsAdd`); `any` is kept.
- `projectRule`: the `Node::Project` branch of `abstract_step`, as extracted;
  `abstract_step_project`: `abstract_step` is it at a projection that is not an element.
- `project_rule`: what it gives. `Err` is that of the search (`SearchPost`) or that of
  `abstract_member`; on `Ok`, B6's premises at a projection (`project_exact`): the rep exact for the
  closure of `StepPart ∪ MemberOut`, which is in `MayOut`, every outcome of `AStep` in it or in
  `GivenOut`, and the reads, each once, those of `AStepOwn`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin

open Classical in
/-- **`Gathered::join`**: the reps joined, the reads of the other result added each once in order,
`any` kept. -/
theorem gathered_join_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {g : eval.query.astep.Gathered} {a : ARep}
    {rs : List Place} {any : Bool} (h : GatheredRep nodes heap g a rs any)
    {o : eval.query.astep.AResult} {B : ARep} {qs : List Place} (hb : RepRep nodes heap o.rep B)
    (hq : List.Forall₂ (PlaceRep nodes heap) o.reads.val qs)
    (hroom : a.size + B.size + 2 ≤ Usize.max) (hroomr : rs.length + qs.length + 2 ≤ Usize.max) :
    eval.query.astep.Gathered.join g o ⦃ g' => ∃ C,
      GatheredRep nodes heap g' C (readsAdd rs qs) any ∧
      ARep.Same C (ARep.join (fun x y => @decide (x = y) (Classical.propDecidable _)) a B) ⦄ := by
  have hlen : o.reads.val.length = qs.length := hq.length_eq
  unfold eval.query.astep.Gathered.join
  obtain ⟨r, hrr, C, hC, hCs⟩ := spec_imp_exists (rep_join_spec_wf hw h.1 hb hroom)
  rw [hrr, bind_ok]
  have h0 : GatheredRep nodes heap { g with rep := r } C rs any := ⟨hC, h.2.1, h.2.2⟩
  have key : eval.query.astep.Gathered.join_loop { g with rep := r } o.reads 0#usize ⦃ g1 =>
      GatheredRep nodes heap g1 C (readsAdd rs qs) any ⦄ := ?_
  · exact spec_mono key (fun g1 hg1 => ⟨C, hg1, hCs⟩)
  unfold eval.query.astep.Gathered.join_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.astep.Gathered × Usize => qs.length - x.2.val)
    (inv := fun x => x.2.val ≤ qs.length ∧
      GatheredRep nodes heap x.1 C (readsAdd rs (qs.take x.2.val)) any)
  · rintro ⟨g1, k⟩ ⟨hk, hg1⟩
    dsimp only at hk hg1 ⊢
    unfold eval.query.astep.Gathered.join_loop.body
    by_cases hlt : k < alloc.vec.Vec.len o.reads
    · have hlt' : k.val < qs.length := by
        have := alloc.vec.Vec.len_val o.reads
        rw [← hlen]; scalar_tac
      obtain ⟨ρ, hρ⟩ : ∃ ρ, qs[k.val]? = some ρ := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hpe, hpr⟩ := Lists.forall₂_getElem?_right hq hρ
      have htake : qs.take (k.val + 1) = qs.take k.val ++ [ρ] := by
        rw [List.take_add_one, hρ]; rfl
      have hrl : (readsAdd rs (qs.take k.val)).length + 2 ≤ Usize.max := by
        have := length_readsAdd rs (qs.take k.val)
        simp only [List.length_take] at this
        omega
      simp only [hlt, ↓reduceIte, vec_index_ok hpe, bind_ok]
      obtain ⟨g2, hg2, hg2r, -⟩ := spec_imp_exists (gathered_read_spec hn hw hg1 hpr hrl)
      rw [hg2, bind_ok]
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      rw [hk1, bind_ok, spec_ok]
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      dsimp only
      rw [hk1', htake, readsAdd_append]
      exact ⟨⟨by omega, hg2r⟩, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : qs.length ≤ k.val := by
        have := alloc.vec.Vec.len_val o.reads
        rw [← hlen]; scalar_tac
      rw [List.take_of_length_le hge] at hg1
      exact hg1
  · exact ⟨by simp, by simpa [readsAdd] using h0⟩

/-- The rule of `abstract_step` at a projection: its `Node::Project` branch, as extracted. -/
def projectRule (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (depths : eval.query.table.DepthTable) (limit : Usize) (reps : eval.query.astep.ReadReps)
    (place : eval.outcome.Place) (more : alloc.vec.Vec eval.outcome.Place) :
    Result ((core.result.Result eval.query.astep.AResult eval.outcome.Place) ×
      eval.heap.Heap × eval.query.table.DepthTable × (alloc.vec.Vec eval.outcome.Place)) := do
  let s ← lift (Array.to_slice (Std.Array.empty eval.outcome.Entry))
  let (r, heap1, depths1, more1) ←
    eval.query.astep.search heap depths { ctx, reps, limit } place
      eval.query.astep.Mode.Pass s more
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, heap2, more2) ←
      eval.query.astep.abstract_member ctx heap1 reps place more1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let val2 ← eval.query.astep.Gathered.join val val1
      let a ← eval.query.astep.Gathered.into_result val2
      ok (core.result.Result.Ok a, heap2, depths1, more2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          eval.query.astep.AResult (core.convert.FromSame
          eval.outcome.Place) residual
      ok (r2, heap2, depths1, more2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        eval.query.astep.AResult (core.convert.FromSame
        eval.outcome.Place) residual
    ok (r1, heap1, depths1, more1)

/-- At a projection that is not an element, `abstract_step` is `projectRule`. -/
theorem abstract_step_project {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {reps : eval.query.astep.ReadReps}
    {place : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {j u : Usize}
    {ds : alloc.vec.Vec Usize} {t : ir.syntax.Ty}
    (hel : eval.query.astep.is_element ctx heap place = ok false)
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some (.Project j u ds t)) :
    eval.query.astep.abstract_step ctx heap depths limit reps place more =
      projectRule ctx heap depths limit reps place more := by
  unfold eval.query.astep.abstract_step projectRule
  rw [hel, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [s1_node_index ctx place _ hnode, bind_ok]
  simp only [bind_ok]
  rfl

/-- sl-run-9, determinism: **what the rule of a projection looked up when it ends `Ok`**: its
search missed no place, its operand is given, and every member place of the instances the operand
may be is given. -/
def ProjectDone (w : World) (ps : List Place) (R : Place → ARec) (Φ : Ir.Frame) (e : Expr)
    (lab : Nat) (π : Place) : Prop :=
  (∀ q, ¬ Missed (SK w.ctx R ps .pass π)
    (fun gs => Reach (SK w.ctx R ps .pass π) gs ∧ (SK w.ctx R ps .pass π gs).IsLeaf) q) ∧
  (⟨Φ, e⟩ : Place) ∈ ps ∧ ∀ ρ ∈ memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep, ρ ∈ ps

open Classical in
/-- **The rule of a projection** `π = ⟨Φ, .project e lab ds ty⟩`: the search in the mode `Pass`,
then `abstract_member`, joined. `Err` is that of the search (`SearchPost`), or, when the search is
`Ok`, that of `abstract_member` (the operand without a set, else the first member place without
one, the others to `more`). On `Ok`, B6's premises at a projection: the rep exact for the closure
of `StepPart ∪ MemberOut`, which is in `MayOut`, every outcome of `AStep` in it or in `GivenOut`,
the reads (each once) those of `AStepOwn`, and the room of the rep. Premises: those of
`search_part`, G11 at `π` (`Sufficient`), those of `abstract_member_spec` (the program and its
tables, every instance the operand may be with the member), and the rooms. -/
theorem project_rule {fam : Expr → Prop} (hSA : StepAt fam) (hGG : StepRefinesGrow.given) (hProj : StepRefinesGrow.project)
    (hNB : StepRefinesGrow.nameBinder)
    {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {e : Expr} {lab : Nat} {ds : Finset Nat} {ty : Ty}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost Lim : Nat}
    (hC : CtxRep ctx heap w.ctx) (hWf : WfCtx ctx heap) (hR : w.ctx.Representable)
    (hδ : w.ctx.δ = δRust) (hn : WfExprs ctx.program.exprs.nodes.val) (hcs : CellsSmall heap)
    (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R) (hlimit : limit.val = w.depthLimit)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .project e lab ds ty⟩)
    (hfam : fam (.project e lab ds ty)) (hx : w.ctx.prog.HasExpr (.project e lab ds ty))
    (hel : ¬ Place.IsElement ⟨Φ, .project e lab ds ty⟩)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ)
    (hgπ : GoodP w A ⟨Φ, .project e lab ds ty⟩)
    (hsuf : Sufficient w R ⟨Φ, .project e lab ds ty⟩)
    (hps : PartSufficient w R ps ⟨Φ, .project e lab ds ty⟩) (hRF : TS.RowsFixed w)
    (hcost : ∀ fs, Reach (SK w.ctx R ps .pass ⟨Φ, .project e lab ds ty⟩) fs →
      TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) ⟨Φ, .project e lab ds ty⟩)
    (hCost : ∀ fs rs o, Reach (SK w.ctx R ps .pass ⟨Φ, .project e lab ds ty⟩) fs →
      stepRes w.ctx ⟨Φ, .project e lab ds ty⟩ (nodeEntries [] fs) = .done rs o →
      searchStepCost ⟨Φ, .project e lab ds ty⟩ (16 + 4 * max rs.dedup.length o.listLen + shapeCost ⟨Φ, .project e lab ds ty⟩) ≤ Cost)
    (hCostN : NeedCost ⟨Φ, .project e lab ds ty⟩ Cost)
    (hCr : ∀ fs rs o, Reach (SK w.ctx R ps .pass ⟨Φ, .project e lab ds ty⟩) fs →
      SK w.ctx R ps .pass ⟨Φ, .project e lab ds ty⟩ fs = .leaf (.done rs o) → rs.dedup.length ≤ Cr)
    (hroom : LoopRoom (searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost) Lim rr)
    (hLim : Lim + 2 ^ 45 ≤ Usize.max)
    (hmore : more.val.length + (searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost).T ≤
      Usize.max)
    (hpg : ProgramRep ctx.program w.ctx.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hI : Lemma.Machine.GvInternAt ctx.program.exprs.nodes.val)
    (hmem : ∀ j, MayOut w ⟨Φ, e⟩ (.val (.inst j)) → ∃ ρ, memberPlace w.ctx.prog lab j = some ρ)
    (hroomH : ⟨Φ, e⟩ ∈ ps → 6 * (heap.cells.val.length +
      (searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost).T * (Cost + 5) +
        (R ⟨Φ, e⟩).rep.parts.insts.length) + ps.length + 4 ≤ Usize.max)
    (hroomm : ⟨Φ, e⟩ ∈ ps → more.val.length + (R ⟨Φ, e⟩).rep.parts.insts.length ≤ Usize.max) :
    projectRule ctx heap depths limit rr place more ⦃ r =>
      (HeapExtends heap r.2.1 ∧ WfHeap ctx.program.exprs.nodes.val r.2.1 ∧ CellsSmall r.2.1 ∧
      DepthRep ctx.program.exprs.nodes.val r.2.1 r.2.2.1 ∧
      (∀ q, r.1 = .Err q →
        SearchPost (searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost) more
            (.Err q, r.2.1, r.2.2.1, r.2.2.2) ∨
          (⟨Φ, e⟩ ∉ ps ∧ PlaceRep ctx.program.exprs.nodes.val r.2.1 q ⟨Φ, e⟩ ∧ r.2.2.2 = more) ∨
          (⟨Φ, e⟩ ∈ ps ∧ ∃ miss : List eval.outcome.Place,
            List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) miss
              ((memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep).filter fun π => π ∉ ps) ∧
            miss.head? = some q ∧ r.2.2.2.val = more.val ++ miss.drop 1)) ∧
      ∀ res, r.1 = .Ok res → r.2.2.2.val = more.val ∧
        ∃ C rds, RepRep ctx.program.exprs.nodes.val r.2.1 res.rep C ∧
        Exact (Clo (Union (StepPart w ⟨Φ, .project e lab ds ty⟩)
          (MemberOut w ⟨Φ, .project e lab ds ty⟩))) C ∧
        (∀ o, Union (StepPart w ⟨Φ, .project e lab ds ty⟩) (MemberOut w ⟨Φ, .project e lab ds ty⟩) o →
          MayOut w ⟨Φ, .project e lab ds ty⟩ o) ∧
        (∀ o, StepOut w ⟨Φ, .project e lab ds ty⟩ o →
          Union (StepPart w ⟨Φ, .project e lab ds ty⟩) (MemberOut w ⟨Φ, .project e lab ds ty⟩) o ∨
            GivenOut w ⟨Φ, .project e lab ds ty⟩ o) ∧
        List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) res.reads.val rds ∧ rds.Nodup ∧
        (∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStepOwn w M ⟨Φ, .project e lab ds ty⟩ rs o ∧ Valid w M rs ∧
          ρ ∈ rs) ∧
        C.size + 2 ≤ Usize.max) ∧
      r.2.1.cells.val.length ≤ heap.cells.val.length +
        ((searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost).T * (Cost + 5) +
          opInsts ps R ⟨Φ, e⟩) ∧
      r.2.2.2.val.length ≤ more.val.length +
        ((searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost).T * (Cost + 5) +
          opInsts ps R ⟨Φ, e⟩) ∧
      (∀ q, r.1 = .Err q → ¬ ProjectDone w ps R Φ e lab ⟨Φ, .project e lab ds ty⟩) ∧
      (∀ res, r.1 = .Ok res → ProjectDone w ps R Φ e lab ⟨Φ, .project e lab ds ty⟩) ⦄ := by
  set L := searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost with hL
  have heqv : ∀ r s : Value, r.Rigid → s.Rigid →
      ((fun x y => @decide (x = y) (Classical.propDecidable _)) r s = true ↔ r = s) :=
    fun r s _ _ => by simp
  unfold projectRule
  simp only [lift, bind_ok]
  refine spec_bind (search_part (π := ⟨Φ, .project e lab ds ty⟩) (mode := .Pass) hSA hGG hProj hNB H hann hC
    hWf hR hδ hn hcs hD h hlimit hp hfam (fun q hq => by cases hq) (Or.inl hx) trivial hel rfl hA hg
    hgπ hps hRF hcost (.inl ⟨fun _ => hCost,hCostN,
      fun _ _ x hx => by simp [GrowObjs.given] at hx⟩) hCr hroom hLim
    hmore) ?_
  rintro ⟨res, heap1, depths1, more1⟩ ⟨hpost, hok⟩
  have hTC : L.T ≤ L.T * (Cost + 5) := Nat.le_mul_of_pos_right _ (by omega)
  cases res with
  | Err q =>
    simp only [Std.uncurry_apply_pair]
    rw [QueryWorld.branch_err', bind_ok]
    dsimp only
    rw [QueryWorld.from_residual_err', bind_ok, spec_ok]
    obtain ⟨hx1, hw1, hcs1, hD1, hcl, σ, ms, tl, -, -, hmiss, hm, -, htl⟩ := id hpost
    have hnd : ¬ ProjectDone w ps R Φ e lab ⟨Φ, .project e lab ds ty⟩ := fun hd =>
      hd.1 σ ((hmiss σ).mp List.mem_cons_self)
    refine ⟨⟨hx1, hw1, hcs1, hD1, fun q' hq' => by cases hq'; exact Or.inl hpost,
      fun res hres => by cases hres⟩, ?_, ?_, fun _ _ => hnd, fun res hres => (by cases hres)⟩
    · show heap1.cells.val.length ≤ _
      have : heap1.cells.val.length ≤ heap.cells.val.length + L.T * (Cost + 5) := hcl
      omega
    · show more1.val.length ≤ _
      have : tl.length < L.T := htl
      rw [hm, List.length_append]
      omega
  | Ok g =>
    simp only [Std.uncurry_apply_pair]
    rw [QueryWorld.branch_ok', bind_ok]
    dsimp only
    obtain ⟨sv, rds, hg1, hex1, hrd1, hA1, hsz1, hrl1⟩ := hok g rfl
    obtain ⟨hx1, hw1, hcs1, hD1, hl1, hm1, hnm, a0, rs0, any0, hga0, -, hrd0, -⟩ := hpost
    subst more1
    have hrds : rds.length ≤ ps.length := by
      have hsub : ∀ ρ ∈ rs0, ρ ∈ ps := by
        intro ρ hρ
        obtain ⟨gs, rs2, o2, hgs, hk2, -, hρ2⟩ := (hrd0 ρ).mp hρ
        have hx := doneDom_stepRes (L := L) rfl gs rs2 o2 hgs.1 hk2 ρ hρ2
        simpa [hL, searchEnv] using hx
      have := (hga0.2.1.2.1.subperm hsub).length_le
      rw [← hg1.2.1.1.length_eq, hga0.2.1.1.length_eq]
      exact this
    have hl1' : heap1.cells.val.length ≤ heap.cells.val.length + L.T * (Cost + 5) := hl1
    have hp1 : PlaceRep ctx.program.exprs.nodes.val heap1 place ⟨Φ, .project e lab ds ty⟩ :=
      placeRep_mono (nodesMono_refl _) hx1 hp
    refine spec_bind (abstract_member_spec hn hpg hT hI hw1 hcs1 (readRepsRep_mono hx1 h) hA hp1
      more hmem (fun hin => by have := hroomH hin; omega) hroomm) ?_
    rintro ⟨res2, heap2, more2⟩ ⟨⟨hx2, hw2, hcs2, herr1, herr2, hok2⟩, hcl2, hmo2⟩
    dsimp only at hx2 hw2 hcs2 herr1 herr2 hok2 hcl2 hmo2
    have hx12 := heapExtends_trans hx1 hx2
    have hD2 := depthRep_extend hx2 hD1
    cases res2 with
    | Err q =>
      simp only [Std.uncurry_apply_pair]
      rw [QueryWorld.branch_err', bind_ok]
      dsimp only
      rw [QueryWorld.from_residual_err', bind_ok, spec_ok]
      refine ⟨⟨hx12, hw2, hcs2, hD2, fun q' hq' => ?_, fun res hres => by cases hres⟩,
        by show heap2.cells.val.length ≤ _; omega, by show more2.val.length ≤ _; omega,
        fun _ _ ⟨_, hin, hall⟩ => ?_, fun res hres => (by cases hres)⟩
      swap
      · obtain ⟨miss, hmiss, hhd, -⟩ := herr2 hin
        have hq1 : q ∈ miss := by
          have := (hhd q).mp rfl
          cases miss with
          | nil => cases this
          | cons a tl =>
            simp only [List.head?_cons, Option.some.injEq] at this
            subst this
            exact List.mem_cons_self
        obtain ⟨ρ, hρ, -⟩ := forall₂_mem_left hmiss hq1
        simp only [List.mem_filter, decide_eq_true_eq] at hρ
        exact hρ.2 (hall ρ hρ.1)
      cases hq'
      by_cases hin : (⟨Φ, e⟩ : Place) ∈ ps
      · obtain ⟨miss, hmiss, hhd, hm⟩ := herr2 hin
        exact Or.inr (Or.inr ⟨hin, miss, hmiss, (hhd q).mp rfl, hm⟩)
      · obtain ⟨q'', hq'', hq''r, hm⟩ := herr1 hin
        cases hq''
        exact Or.inr (Or.inl ⟨hin, hq''r, hm⟩)
    | Ok mres =>
      simp only [Std.uncurry_apply_pair]
      rw [QueryWorld.branch_ok', bind_ok]
      dsimp only
      obtain ⟨Cm, rsm, hCm, hexm, hrsm, -, hrdm, hszm, hlm⟩ := hok2 mres rfl
      have hg2 := gatheredRep_mono hx2 hg1
      have hin : (⟨Φ, e⟩ : Place) ∈ ps := by
        by_contra hin
        obtain ⟨q'', hq'', -⟩ := herr1 hin
        cases hq''
      have hR := hroomH hin
      have hcl2' : heap2.cells.val.length ≤ heap1.cells.val.length +
          (R ⟨Φ, e⟩).rep.parts.insts.length := by
        have := hcl2; rw [opInsts_of_mem hin] at this; exact this
      have hπl : (memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep).length ≤
          (R ⟨Φ, e⟩).rep.parts.insts.length := List.length_filterMap_le _ _
      have hs1 := repRep_size_le_cells hg2.1
      have hs2 := repRep_size_le_cells hCm
      refine spec_bind (gathered_join_spec hn hw2 hg2 hCm hrsm (by omega) (by omega)) ?_
      rintro g3 ⟨C, hg3, hCs⟩
      simp only [eval.query.astep.Gathered.into_result, bind_ok]
      rw [spec_ok]
      have hdone : ProjectDone w ps R Φ e lab ⟨Φ, .project e lab ds ty⟩ := by
        refine ⟨fun q => hnm q, hin, fun ρ hρ => ?_⟩
        by_contra hn
        obtain ⟨miss, hmiss, hhd, -⟩ := herr2 hin
        have hmem : ρ ∈ (memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep).filter fun π => π ∉ ps := by
          simp [hρ, hn]
        obtain ⟨q1, hq1, -⟩ := forall₂_mem_right' hmiss hmem
        cases miss with
        | nil => simp at hq1
        | cons a tl =>
          have := (hhd a).mpr rfl
          cases this
      refine ⟨⟨hx12, hw2, hcs2, hD2, ?_, ?_⟩, by show heap2.cells.val.length ≤ _; omega,
        by show more2.val.length ≤ _; omega, fun q hq => (by cases hq), fun _ _ => hdone⟩
      · intro q hq
        cases hq
      intro res hres
      cases hres
      have hm2 : more2.val = more.val := by
        by_cases hin : (⟨Φ, e⟩ : Place) ∈ ps
        · obtain ⟨miss, -, hhd, hm⟩ := herr2 hin
          cases miss with
          | nil => simpa using hm
          | cons q tl => exact absurd ((hhd q).mpr rfl) (by simp)
        · obtain ⟨q'', hq'', -⟩ := herr1 hin
          cases hq''
      obtain ⟨hst, hmay, hout, hrds⟩ := project_exact H hsuf hA1 heqv hex1 hexm
      have hCsz := same_join_size hw2 hg3.1 _ hCs
      refine ⟨hm2, C, readsAdd rds rsm, hg3.1, exact_same (aRep_same_symm hCs) hst, hmay, hout,
        hg3.2.1.1, hg3.2.1.2.1, fun ρ => ?_, by omega⟩
      rw [mem_readsAdd, hrd1, hrdm]
      exact hrds ρ

end Lemma.Link.QuerySearch
