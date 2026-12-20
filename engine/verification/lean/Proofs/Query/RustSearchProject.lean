module

public import Proofs.Query.RustSearchRule
public import Proofs.Query.RustSearchMember

/-! **The rule of a projection** (`abstract_step` at `Node::Project`): the search in the mode `Pass`
(`search_part`), then `abstract_member` (`abstract_member_spec`), the second joined into the first by
`Gathered::join`.

- `gathered_join_spec`: `Gathered::join` joins the reps and adds the reads of the other result,
  each once, in order (`readsAdd`); `any` is kept.
- `project_member`: every instance that the operand may be has the member projected.
- `askErr_member`: the places that `abstract_member` asks for are below the projection.
- `project_rule_spec`: what the rule gives (`AStepPost`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.WorldEnsure (Fit AskErr Asks askErr_one wanted_of_errRead)
open Lemma.Link.QueryAStep (AStepPost AStepOk AStepSets)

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
      obtain ⟨p, hpe, hpr⟩ := Lemma.Link.forall₂_getElem?' hq hρ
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

/-- The places of a member of the instances of a rep of the Rust: each once. -/
theorem memberPlaces_nodup {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {P : Program} {lab : Nat} {C : ARep}
    (h : ∃ r, RepRep nodes heap r C) : (memberPlaces P lab C).Nodup := by
  obtain ⟨r, hr⟩ := h
  refine (repRep_parts_nodup hw hr).2.1.filterMap ?_
  intro j j' ρ hj hj'
  simp only [QuerySearch.memberPlace, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hj hj'
  obtain ⟨D, -, m, -, rfl⟩ := hj
  obtain ⟨D', -, m', -, he⟩ := hj'
  simp only [Place.mk.injEq, Instance.frame, Ir.Frame.mk.injEq] at he
  exact he.1.1.symm

open Classical

variable {w : Late.World} {A : Annotations} {heap : eval.heap.Heap} {ps : List Place}
  {R : Place → ARec} {Φ : Ir.Frame} {e : Expr} {lab : Nat} {ds : Finset Nat} {ty : Ty}

theorem throughs_project (hcut : ¬ w.CutAt Φ e) (x : Expr)
    (hx : (⟨Φ, .project e lab ds ty⟩ : Place).expr.through? = some x ∨
      ∃ b, (⟨Φ, .project e lab ds ty⟩ : Place).expr.bodyOp? = some (x, b)) : ¬ w.CutAt Φ x := by
  simp only [Expr.through?, Expr.bodyOp?, Option.some.injEq, reduceCtorEq, exists_false,
    or_false] at hx
  exact hx ▸ hcut

/-- **Every instance that the operand of a projection may be has the member projected.** -/
theorem project_member (F : FamWorld w A) (hg : Late.GoodP w A ⟨Φ, .project e lab ds ty⟩) {j : Instance}
    (hj : Late.MayOut w ⟨Φ, e⟩ (.val (.inst j))) : ∃ ρ, memberPlace w.ctx.prog lab j = some ρ := by
  have H := F.hyp
  obtain ⟨d, Γ, a, hP⟩ := good_placeTyW hg
  have hrig : ¬ (Value.inst j).Rigid := fun h0 => Lemma.Ir.Value.Rigid.ne_inst h0 j rfl
  obtain ⟨pa, hpa⟩ := TS.occ_part H hP.1 rfl (by simp [Expr.IsGiven])
    (show e ∈ (Expr.project e lab ds ty).parts by simp [Expr.parts])
  obtain ⟨T, hT⟩ := infra.occTyped w.ctx A d Γ _ a H.setup hP.1 (by simp [Expr.IsSizeOf])
  obtain ⟨T0, -, hT0⟩ := Typed.principal hT
  cases hT0 with
  | project hT1 hmT hw =>
    obtain ⟨j', hj', -, S, hS, hjS⟩ :=
      TS.outOK_elem_val (TS.mayOut_ok H (hj.sound F.sound)) hrig ⟨hpa, hP.2⟩ hT1
    cases hj'
    simp only [Elem.instDefs, Option.some.injEq] at hS
    subst hS
    obtain ⟨T', hT', -⟩ := hmT _ hjS
    simp only [Program.memberTy, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hT'
    obtain ⟨m, ⟨D, hD, hm⟩, -⟩ := hT'
    exact ⟨⟨j.frame lab, m.expr⟩, by simp [memberPlace, hD, hm]⟩

/-- The place of the member of an instance that the operand may be is below the projection. -/
theorem below_member (F : FamWorld w A) (hcut : ¬ w.CutAt Φ e) (hg : Late.GoodP w A ⟨Φ, .project e lab ds ty⟩) {j : Instance}
    {D : Definition} {m : MemberDecl} (hj : Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member lab = some m) :
    WorldEnsure.Below w A ⟨Φ, .project e lab ds ty⟩ ⟨j.frame lab, m.expr⟩ := by
  let g : Place → Outcome := fun ρ => if ρ = ⟨Φ, e⟩ then .val (.inst j) else finalWitness w.ctx ρ
  have hMe : (fun ρ => some (g ρ)) ⟨Φ, e⟩ = some (.val (.inst j)) := by simp [g]
  refine WorldEnsure.below_of_step (M := fun ρ => some (g ρ)) F hg (k := 1) (Step.project (l := lab) (ds := ds) (ty := ty)
    (m := m) hMe hD hm rfl) rfl (throughOk_of_not_cut (throughs_project hcut) (by simp [Expr.bodyOp?]) _) fun i hi r o' hr ho' => ?_
  obtain rfl : i = 0 := by omega
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
  subst hr
  cases hMe.symm.trans ho'
  exact hj

theorem wanted_member (F : FamWorld w A) (hcut : ¬ w.CutAt Φ e) (hg : Late.GoodP w A ⟨Φ, .project e lab ds ty⟩) {j : Instance}
    {D : Definition} {m : MemberDecl} (hj : Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member lab = some m) :
    WorldEnsure.Wanted w A ⟨Φ, .project e lab ds ty⟩ ⟨j.frame lab, m.expr⟩ := by
  refine ⟨below_member F hcut hg hj hD hm, .read (k := 1) (Step.project (l := lab) (ds := ds) (ty := ty)
    (M := fun ρ => some (if ρ = ⟨Φ, e⟩ then .val (.inst j) else finalWitness w.ctx ρ)) (m := m) (by simp) hD hm rfl)
    rfl fun i hi r x hr hx => ?_⟩
  obtain rfl : i = 0 := by omega
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
  subst hr
  simp only [↓reduceIte, Option.some.injEq] at hx
  subst hx
  exact ⟨(F.ranked.project hg).1, hj⟩

/-- **The error of `abstract_member`** is that of the rule of the projection. -/
theorem askErr_member {nodes : List ir.program.Node} (F : FamWorld w A) (hcut : ¬ w.CutAt Φ e)
    (hA : ∀ ρ ∈ ps, Late.ARec.Rep w ρ (R ρ)) (hnd : ⟨Φ, e⟩ ∈ ps → (memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep).Nodup)
    (hg : Late.GoodP w A ⟨Φ, .project e lab ds ty⟩) {more more' : alloc.vec.Vec eval.outcome.Place}
    {q : eval.outcome.Place} (h : MemberNeeds nodes w ps R Φ e lab heap more more' q) :
    AskErr nodes w A ps ⟨Φ, .project e lab ds ty⟩ heap more more' (.Need q) := by
  rcases h with ⟨hn, hq, hm⟩ | ⟨hin, miss, hmiss, hhd, hm⟩
  · refine ⟨⟨Φ, e⟩, [], [], hq, by simp [hm], .nil, List.nodup_singleton _, fun ρ hρ => ?_⟩
    simp only [List.mem_singleton] at hρ
    subst hρ
    exact ⟨hn, wanted_of_errRead F hg (fun _ h => by cases h) (errRead_head (ps := [])
      (M := fun _ => some (finalWitness w.ctx ⟨Φ, e⟩))
      (Step.projectNone rfl (finalWitness_noValue w.ctx ⟨Φ, e⟩)) rfl (throughOk_of_not_cut (throughs_project hcut) (by simp [Expr.bodyOp?]) _))⟩
  · obtain ⟨q0, tl, rfl⟩ : ∃ q0 tl, miss = q0 :: tl := by
      cases miss with
      | nil => cases hhd
      | cons q0 tl => exact ⟨q0, tl, rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    obtain ⟨σs, hσs, hrep⟩ : ∃ σs, σs = (memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep).filter
        (fun π => π ∉ ps) ∧ List.Forall₂ (PlaceRep nodes heap) (q0 :: tl) σs := ⟨_, rfl, hmiss⟩
    have hσnd : σs.Nodup := hσs ▸ (hnd hin).filter _
    cases hrep with
    | @cons _ σ _ σs' hq htl =>
      refine ⟨σ, σs', tl, hq, by simpa using hm, htl, hσnd, fun ρ hρ => ?_⟩
      rw [hσs] at hρ
      obtain ⟨hmem, hn⟩ := List.mem_filter.mp hρ
      obtain ⟨j, D, m, hj, hD, hmm, rfl⟩ := (mem_memberPlaces (hA _ hin) lab ρ).mp hmem
      exact ⟨by simpa using hn, wanted_member F hcut hg hj hD hmm⟩

variable {ctx : eval.context.Ctx} {rr : eval.query.astep.ReadReps} {place : eval.outcome.Place}

/-- **The rule of a projection**, as extracted. -/
theorem project_rule_spec (P : RepsAt w A ⟨ctx, rr⟩ heap ps R)
    (Q : PlaceAt w A ctx.program.exprs.nodes.val heap place ⟨Φ, .project e lab ds ty⟩)
    (hps : SufficientAt w R ⟨Φ, .project e lab ds ty⟩) (hcut : ¬ w.CutAt Φ e)
    (more : alloc.vec.Vec eval.outcome.Place) (hmore : more.val.length ≤ heapRoom) :
    (do
      let s ← lift (Array.to_slice (Std.Array.empty eval.outcome.Entry))
      let (r, heap1, more1) ←
        eval.query.astep.search heap { ctx, reps := rr } place
          eval.query.astep.Mode.Pass s more
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (r1, heap2, more2) ←
          eval.query.astep.abstract_member ctx heap1 rr place more1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let val2 ← eval.query.astep.Gathered.join val val1
          let a ← eval.query.astep.Gathered.into_result val2
          ok (core.result.Result.Ok a, heap2, more2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              eval.query.astep.AResult (core.convert.FromSame
              eval.query.table.Halt) residual
          ok (r2, heap2, more2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.astep.AResult (core.convert.FromSame
            eval.query.table.Halt) residual
        ok (r1, heap1, more1)) ⦃ r =>
      AStepPost ctx.program.exprs.nodes.val w A heap ps ⟨Φ, .project e lab ds ty⟩ more r ⦄ := by
  have hn : WfExprs ctx.program.exprs.nodes.val := P.env.wf.1.1
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have heqv : ∀ r s : Value, r.Rigid → s.Rigid →
      ((fun x y => @decide (x = y) (Classical.propDecidable _)) r s = true ↔ r = s) :=
    fun r s _ _ => by simp
  have Sr := searchAt_plain (mode := .Pass) P Q trivial (fun l fb => by simp) rfl
  simp only [lift, bind_ok]
  refine spec_bind (search_part Sr trivial (throughOk_of_not_cut (throughs_project hcut) (by simp [Expr.bodyOp?])) rfl hps (pinnedF_nil _ _ _) _ rfl more hmore) ?_
  rintro ⟨res, heap1, more1⟩ ⟨hK1, herr, hok⟩
  dsimp only at hK1 herr hok
  simp only [Std.uncurry_apply_pair]
  cases res with
  | Err e' =>
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
    exact ⟨hK1, fun e'' he => by cases he; exact herr e' rfl, fun res hres => by cases hres⟩
  | Ok g =>
  simp only [QueryWorld.branch_ok', bind_ok]
  obtain ⟨rfl, hfit, hgs, hA1, sv, rds, hg1, hex1, hrd1⟩ := hok g rfl
  have P1 := P.mono hK1
  have Q1 := Q.mono hK1.1
  refine spec_bind (abstract_member_spec hn P1.env.ctxRep.1 P1.env.wf.2.2.2.2
    (Machine.gvInternAt_of hn) hK1.2.1 hK1.2.2 P1.reps P1.recs Q1.rep more1
    (fun j hj => project_member P.env.fam Q.good hj) hfit hmore) ?_
  rintro ⟨res2, heap2, more2⟩ ⟨hK2, hneed, hstop, hok2⟩
  dsimp only at hK2 hneed hstop hok2
  have hK := hK1.trans hK2
  simp only [Std.uncurry_apply_pair]
  cases res2 with
  | Err e' =>
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
    refine ⟨hK, fun e'' he => ?_, fun res hres => by cases hres⟩
    cases he
    cases e' with
    | Stop s => exact hstop s rfl
    | Need q =>
      refine askErr_member P.env.fam hcut P.recs (fun hin => ?_) Q.good (hneed q rfl)
      obtain ⟨r, -, hr⟩ := Lemma.Ir.FFold.forall₂_right_mem P.reps.2 hin
      exact memberPlaces_nodup P.env.wf.2.2.1 ⟨r, hr⟩
  | Ok mres =>
  simp only [QueryWorld.branch_ok', bind_ok]
  obtain ⟨hm2, hfit2, Cm, rsm, hCm, hexm, hrsm, -, hrdm, hlm⟩ := hok2 mres rfl
  have hg2 := gatheredRep_mono hK2.1 hg1
  have hs1 := Lemma.Link.WorldEnsure.repRep_size hg2.1
  have hs2 := Lemma.Link.WorldEnsure.repRep_size hCm
  have hfit2' : heap2.cells.val.length ≤ heapRoom := by simpa [Fit] using hfit2
  have hrds1 : rds.length ≤ ps.length := by
    refine (hg1.2.1.2.1.subperm fun ρ hρ => ?_).length_le
    obtain ⟨M, rs, o, hs, -, hV, hmr⟩ :=
      ((stepPart_facts P.env.fam.hyp (by trivial)
        (fun x hx => throughs_project hcut x (Or.inl hx)) hps.full hA1).2.2.2 ρ).mp ((hrd1 ρ).mp hρ)
    simpa using hgs M rs o hs hV ρ hmr
  have hpl := P.psLen
  refine spec_bind (gathered_join_spec hn hK2.2.1 hg2 hCm hrsm (by omega) (by omega)) ?_
  rintro g3 ⟨C, hg3, hCs⟩
  refine spec_bind (gathered_into_result_spec g3) ?_
  rintro a ⟨ha1, ha2⟩
  rw [spec_ok]
  obtain ⟨hst, hmay, hout, hrds⟩ := project_exact P.env.fam.hyp hcut hps.full hA1 heqv hex1 hexm
  refine ⟨hK, fun e he => (by cases he), fun r hr => ?_⟩
  simp only [core.result.Result.Ok.injEq] at hr
  subst hr
  refine ⟨hm2, C, readsAdd rds rsm, by rw [ha1]; exact hg3.1, by rw [ha2]; exact hg3.2.1.1,
    hg3.2.1.2.1, Or.inl ⟨_, exact_same (Lemma.Ir.ARep.Same.symm' hCs) hst, hmay, hout, fun ρ => ?_⟩⟩
  rw [mem_readsAdd, hrd1, hrdm]
  exact hrds ρ

end Lemma.Link.QuerySearch
