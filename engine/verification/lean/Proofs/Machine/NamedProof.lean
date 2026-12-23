module
public import Proofs.Machine.NamedInv
public import Proofs.Machine.ReadElision
public import Proofs.Steps.CursorDispatch

/-! The model of the Rust `NamedPaths` (`NamedModel`), from the rule of every place
(`StepRefines`) and its cursors (`StepCursor`).

A place that is no supplied `given` is stepped by `eval.steps.step`. A supplied `given` is stepped
by `step_given`, with what is known of the paths that its value names: the instances on them are
found first, and a place that is needed to find one is a place that every rule of the `given`
reads. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.Encode
  Lemma.Link.PathsSpec Classical

/-- The paths found. -/
def nsize (n : eval.paths.NamedPaths) : Nat := n.found.val.length

/-! ## What a rule gives -/

/-- What a run of a rule gives for a place that has a rule in a memo that has what the memo has:
the rule, or a place that the memo has not and that every rule of the place reads. -/
theorem concl_cases {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {es : List Entry}
    {π : Place} {run : Result (eval.outcome.Stepped × eval.heap.Heap)}
    (h : StepConcl ctx heap c es π run) {M' : Memo} {rs' : List Place} {o' : Outcome}
    (hle : (Memo.ofEntries es).Le M') (hst : Step c M' π rs' o') (hdb : o'.DimBounded) :
    ∃ s heap', run = ok (s, heap') ∧ HeapExtends heap heap' ∧
      WfHeap ctx.program.exprs.nodes.val heap' ∧ CellsSmall heap' ∧
      match s with
      | .Done rs o => ∃ rs0 o0, DoneRep ctx.program.exprs.nodes.val heap' rs o rs0 o0 ∧
          Step c (Memo.ofEntries es) π rs0 o0 ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16 +
            4 * max rs0.dedup.length o0.listLen + suppliedCost c π + shapeCost π
      | .Need q _ => ∃ πq, PlaceRep ctx.program.exprs.nodes.val heap' q πq ∧
          Memo.ofEntries es πq = none ∧ Forced c (Memo.ofEntries es) π πq ∧
          heap'.cells.val.length ≤ heap.cells.val.length + 16 + suppliedCost c π +
            shapeCost π := by
  obtain ⟨hsound, hcomp⟩ := h
  obtain ⟨hdone, hneed⟩ := hcomp M' rs' o' hle hst hdb
  by_cases hall : ∀ r ∈ rs', Memo.ofEntries es r ≠ none
  · obtain ⟨rs, o, heap', hrun, hrep⟩ := hdone hall
    obtain ⟨hext, hw, hcs, hm⟩ := hsound _ _ hrun
    obtain ⟨hs, hc⟩ := hm.2 rs' o' hrep
    exact ⟨_, heap', hrun, hext, hw, hcs, rs', o', hrep, hs, hc⟩
  · obtain ⟨q, k, heap', πq, hrun, hq, pre, post, hrs, hnone, hpre⟩ := hneed hall
    obtain ⟨hext, hw, hcs, hm⟩ := hsound _ _ hrun
    exact ⟨_, heap', hrun, hext, hw, hcs, πq, hq, hnone,
      forced_of_need ⟨M', rs', o', hle, hst, pre, post, hrs, hpre⟩, hm.2⟩

/-- The expression of a place whose node is a `given`. -/
theorem exprRep_given_node {nodes : List ir.program.Node} {i : Nat} {e : Expr} {lu : Usize}
    {fbu : Option Usize} (h : ExprRep nodes i e) (hn : nodes[i]? = some (.Given lu fbu)) :
    ∃ l fb, e = .given l fb ∧ NatRep lu l := by
  cases h with
  | givenNone h hl => rw [hn] at h; cases h; exact ⟨_, _, rfl, hl⟩
  | givenSome h hl he => rw [hn] at h; cases h; exact ⟨_, _, rfl, hl⟩
  | _ => simp_all

/-- The rule of a `given` that the request supplies reads the supplied value. -/
theorem step_supplied_inv {c : Ctx} {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr}
    {rv : ReqVal} {rs : List Place} {o : Outcome} (hb : Φ.instance.argument l = none)
    (hr : c.req (Φ.instance.path ++ [.label l]) = some rv)
    (h : Step c M ⟨Φ, .given l fb⟩ rs o) :
    ∃ D m, c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
      ReadsSup c M Φ Φ.instance l m.ty m.ty rv rs o := by
  cases h with
  | givenBound hb' _ => rw [hb] at hb'; cases hb'
  | givenSupplied _ hD' hm' hr' h =>
    rw [hr] at hr'
    cases hr'
    exact ⟨_, _, hD', hm', h⟩
  | givenFallback _ hr' _ => rw [hr] at hr'; cases hr'
  | givenPresent _ hr' => rw [hr] at hr'; cases hr'

/-- The rule of a place that is no supplied `given` is that of `eval.steps.step`. -/
theorem step_plain (hS : StepRefines) {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hon : StepOn ctx heap c memo es place π) (hns : ¬ Supplied c π) :
    StepConcl ctx heap c es π (eval.steps.step ctx heap memo place 0#usize) := by
  obtain ⟨henv, hrep, hfits, hhas, hside⟩ := hon
  by_cases hg : Link.Fam.given π.expr
  · obtain ⟨Φ, e⟩ := π
    cases e with
    | given l fb =>
      obtain ⟨kn0, hnew, -⟩ := KnownBase.new (c := c) (heap := heap)
      obtain ⟨lu, fbu, hnode⟩ : ∃ lu fbu,
          ctx.program.exprs.nodes.val[place.expr.val]? = some (.Given lu fbu) := by
        cases hrep.2 with
        | givenNone h hl => exact ⟨_, _, h⟩
        | givenSome h hl he => exact ⟨_, _, h⟩
      have hrun : eval.steps.step ctx heap memo place 0#usize =
          eval.given.step_given ctx heap memo place (lu, fbu) 0#usize kn0 := by
        unfold eval.steps.step eval.steps.step_with_reads
        simp only [Lemma.Link.HeapSpec.vec_index_ok hnode, bind_ok, hnew]
      rw [hrun]
      exact hS.2.2.2.2.1 ctx heap c memo es place ⟨Φ, .given l fb⟩ kn0 l fb lu fbu
        ⟨henv, hrep, hfits, hhas, hside⟩ rfl hnode
        (fun rv hb hr => (hns ⟨l, fb, rv, rfl, hb, hr⟩).elim)
    | _ => simp [Link.Fam.given] at hg
  · exact stepAny hS ctx heap c memo es place π henv hrep hg hfits hhas hside

/-- `NamedPaths::step` of a place that is no supplied `given` is `step_with_reads`. -/
theorem named_step_plain {n : eval.paths.NamedPaths} {ctx : eval.context.Ctx}
    {heap heap1 : eval.heap.Heap} {memo : eval.outcome.Memo} {place : eval.outcome.Place}
    {k : Usize} {keep : Bool} {node : ir.program.Node} {s : eval.outcome.Stepped}
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some node)
    (hsup : ∀ lu fbu, node = .Given lu fbu →
      eval.paths.supplied_value ctx heap place lu = ok none)
    (hsw : eval.steps.step_with_reads ctx heap memo place k keep = ok (s, heap1)) :
    eval.paths.NamedPaths.step n ctx heap memo place k keep = ok (.Ok s, n, heap1) := by
  unfold eval.paths.NamedPaths.step
  rw [Lemma.Link.HeapSpec.vec_index_ok hnode]
  simp only [bind_ok]
  cases node with
  | Given lu fbu => simp only [hsup lu fbu rfl, hsw, bind_ok, uncurry_apply_pair]
  | _ => simp only [hsw, bind_ok, uncurry_apply_pair]

/-! ## A place that is no supplied `given` -/

theorem step_not_supplied (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo} {es : List Entry}
    {named : eval.paths.NamedPaths} {place : eval.outcome.Place} {π : Place} {k : Usize}
    {keep : Bool} {M' : Memo} {rs' : List Place} {o' : Outcome}
    (hon : StepOn ctx heap c memo es place π)
    (hinv : NInv ctx c heap (Memo.ofEntries es) named) (hns : ¬ Supplied c π)
    (hk : CursorFrom ctx c place heap memo k) (hle : (Memo.ofEntries es).Le M')
    (hst : Step c M' π rs' o') (hdb : o'.DimBounded) :
    ∃ r named' heap', eval.paths.NamedPaths.step named ctx heap memo place k keep =
        ok (r, named', heap') ∧
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧ CellsSmall heap' ∧
      NExt named named' ∧ NInv ctx c heap' (Memo.ofEntries es) named' ∧
      NamedStepPost nsize ctx c es π rs' keep heap named r heap' named'
        (NCursor ctx c place heap' memo named') := by
  obtain ⟨henv, hrep, hfits, hhas, hside⟩ := hon
  have hcur : eval.steps.step ctx heap memo place k =
      eval.steps.step ctx heap memo place 0#usize :=
    hC ctx heap c memo es place π k henv hrep hfits hhas hside hk
  obtain ⟨s, heap', hrun, hext, hw, hcs, hm⟩ :=
    concl_cases (step_plain hS ⟨henv, hrep, hfits, hhas, hside⟩ hns) hle hst hdb
  rw [← hcur] at hrun
  obtain ⟨node, hnode, -⟩ := Cursor.exprRep_node hrep.2
  have hsupn : ∀ lu fbu, node = .Given lu fbu →
      eval.paths.supplied_value ctx heap place lu = ok none := by
    intro lu fbu hn
    subst hn
    obtain ⟨l, fb, hexpr, hl⟩ := exprRep_given_node hrep.2 hnode
    obtain ⟨o, hoe, ho⟩ := supplied_value_ok henv.core.1 henv.core.2.1.2.2.1 hrep hl
    cases o with
    | none => exact hoe
    | some rvu =>
      obtain ⟨hb, rv, key, hr, -⟩ := ho
      exact (hns ⟨l, fb, rv, hexpr, hb, hr⟩).elim
  have hinv' : NInv ctx c heap' (Memo.ofEntries es) named := hinv.mono hext (fun _ _ h => h)
  cases s with
  | Done rs o =>
    obtain ⟨rs0, o0, hdr, hs0, hc⟩ := hm
    obtain ⟨v, hv, hkeep⟩ := step_kept_outcome keep hrun
    refine ⟨.Ok (.Done v o), named, heap', named_step_plain hnode hsupn hv, hext, hw, hcs,
      .inl rfl, hinv', ?_⟩
    exact ⟨rs0, o0, hdr.2, fun hk => by rw [hkeep hk]; exact hdr.1, hs0, by omega⟩
  | Need q k' =>
    obtain ⟨πq, hq, hnone, hf, hc⟩ := hm
    have hv := step_kept_need keep hrun
    refine ⟨.Ok (.Need q k'), named, heap', named_step_plain hnode hsupn hv, hext, hw, hcs,
      .inl rfl, hinv', ?_⟩
    exact ⟨πq, hq, hnone, hf, .inr ⟨π, Lemma.Link.HeapSpec.heapExtends_place hext hrep, .inl ⟨hns,
      .need hk henv hrep hrun (heapExtends_refl _) (List.prefix_refl _)⟩⟩, by omega⟩

/-! ## A supplied `given` -/

theorem step_supplied (hS : StepRefines) {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {c : Ctx} {memo : eval.outcome.Memo} {es : List Entry} {named : eval.paths.NamedPaths}
    {place : eval.outcome.Place} {Φ : Frame} {l : Nat} {fb : Option Expr} {k : Usize}
    {keep : Bool} {M' : Memo} {rs' : List Place} {o' : Outcome} {rv : ReqVal}
    (hE : StepEnv ctx heap c memo es)
    (hinv : NInv ctx c heap (Memo.ofEntries es) named)
    (hrep : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .given l fb⟩)
    (hfits : ∀ q, (⟨Φ, .given l fb⟩ : Place).expr = .number q → Fits q)
    (hhas : c.prog.HasExpr (⟨Φ, .given l fb⟩ : Place).expr ∨
      ∃ m u, (⟨Φ, .given l fb⟩ : Place).expr = .sizeOf m u)
    (hside : StepSide c (Memo.ofEntries es) ⟨Φ, .given l fb⟩)
    (hb : Φ.instance.argument l = none)
    (hr : c.req (Φ.instance.path ++ [.label l]) = some rv)
    (hk : NCursor ctx c place heap memo named k) (hle : (Memo.ofEntries es).Le M')
    (hst : Step c M' ⟨Φ, .given l fb⟩ rs' o') (hdb : o'.DimBounded) :
    ∃ r named' heap', eval.paths.NamedPaths.step named ctx heap memo place k keep =
        ok (r, named', heap') ∧
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧ CellsSmall heap' ∧
      NExt named named' ∧ NInv ctx c heap' (Memo.ofEntries es) named' ∧
      NamedStepPost nsize ctx c es ⟨Φ, .given l fb⟩ rs' keep heap named r heap' named'
        (NCursor ctx c place heap' memo named') := by
  have hroom : HeapStepRoom heap := hE.2.2.2.2.2.2.2.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := hE.2.1.2.2.1
  have hcs0 : CellsSmall heap := hE.2.2.2.2.2.2.2.2
  have hRR : c.RequestRepresentable := hE.2.2.1.2.2.1
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  obtain ⟨⟨ps, hI⟩, ⟨qs, As, hF⟩, hlen⟩ := hinv
  obtain ⟨lu, fbu, hnode, hl⟩ : ∃ lu fbu,
      ctx.program.exprs.nodes.val[place.expr.val]? = some (.Given lu fbu) ∧ NatRep lu l := by
    cases hrep.2 with
    | givenNone h hl => exact ⟨_, _, h, hl⟩
    | givenSome h hl he => exact ⟨_, _, h, hl⟩
  obtain ⟨D, m, hD, hm, hsup0⟩ := step_supplied_inv hb hr hst
  have hsup : ∀ M2 rs o, Step c M2 ⟨Φ, .given l fb⟩ rs o →
      ReadsSup c M2 Φ Φ.instance l m.ty m.ty rv rs o := by
    intro M2 rs o h
    obtain ⟨D', m', hD', hm', hh⟩ := step_supplied_inv hb hr h
    obtain rfl : D = D' := Option.some.inj (hD.symm.trans hD')
    obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
    exact hh
  have hcost : suppliedCost c ⟨Φ, .given l fb⟩ =
      rv.cost + captureCells c.prog Φ.instance l rv := by simp [suppliedCost, hr]
  obtain ⟨o, hsv, ho⟩ := supplied_value_ok hE.core.1 hE.core.2.1.2.2.1 hrep hl
  cases o with
  | none =>
    rcases ho with h | h
    · exact absurd hb h
    · rw [hr] at h
      cases h
  | some rvu =>
  obtain ⟨-, rv2, key, hr2, hrv, hkey, hlook⟩ := ho
  obtain rfl : rv = rv2 := Option.some.inj (hr.symm.trans hr2)
  obtain ⟨tr, htr, htrp⟩ := Lemma.Link.s1_spec_exists (tree_room_spec hrv)
  cases tr with
  | Err s =>
    refine ⟨.Err s, named, heap, ?_, heapExtends_refl heap, hw, hcs0, .inl rfl,
      ⟨⟨ps, hI⟩, ⟨qs, As, hF⟩, hlen⟩, ?_⟩
    · unfold eval.paths.NamedPaths.step
      simp only [Lemma.Link.HeapSpec.vec_index_ok hnode, bind_ok, hsv, htr,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      simp
    · exact ⟨htrp.1, le_rfl, .inl (by rw [hcost]; have := htrp.2; omega)⟩
  | Ok u =>
  have hsr : ReqStepRoom rv := htrp
  obtain ⟨am,hame,_⟩ := Lemma.Link.s1_spec_exists (amounts_spec hrv hsr)
  obtain ⟨empty,cache,initial,hnew,hknown,shaped,hshape,r1, self1, heap1, hkv, _, hext1, hw1, hsm1, ⟨ps1, hI1⟩, qs1, As1, hF1, hq1, hA1, hfd1,
    hmatch⟩ := known_value_ok hE.core hroom hI hF hrep.1 hl.1 hb hD hm hr hrv hsr hame hle hst
  have hcs1 : CellsSmall heap1 := hsm1 hcs0
  have hinv1 : NInv ctx c heap1 (Memo.ofEntries es) self1 :=
    ⟨⟨ps1, hI1⟩, ⟨qs1, As1, hF1⟩, hF1.length_le hw1 hRR⟩
  have hx1 : NExt named self1 := .inr ⟨hfd1, qs, qs1, hF.ix, hF1.ix, hq1⟩
  cases r1 with
  | Err p =>
    obtain ⟨hc1, πp, hpp, hnone, hforced, -⟩ := hmatch
    refine ⟨.Ok (.Need p 0#usize), self1, heap1, ?_, hext1, hw1, hcs1, hx1, hinv1, ?_⟩
    · unfold eval.paths.NamedPaths.step
      simp only [eval.paths.NamedPaths.step_supplied, eval.paths.supplied_room,
          hame, hnew, hknown, hshape, Lemma.Link.HeapSpec.vec_index_ok hnode, bind_ok, hsv, htr,
        core.result.Result.Insts.CoreOpsTry.branch, hkv, uncurry_apply_pair]
    · exact ⟨πp, hpp, hnone, hforced, .inl rfl, by simp only [nsize]; omega⟩
  | Ok known =>
    obtain ⟨hc1, hKF, hKM, -⟩ := hmatch
    obtain ⟨r2, hr2e, hr2⟩ := Lemma.Link.s1_spec_exists (room_spec (alloc.vec.Vec.len heap1.cells))
    have hlenc : (alloc.vec.Vec.len heap1.cells).val = heap1.cells.val.length :=
      alloc.vec.Vec.len_val _
    cases r2 with
    | Err s =>
      refine ⟨.Err s, self1, heap1, ?_, hext1, hw1, hcs1, hx1, hinv1, ?_⟩
      · unfold eval.paths.NamedPaths.step
        simp only [eval.paths.NamedPaths.step_supplied, eval.paths.supplied_room,
          hame, hnew, hknown, hshape, Lemma.Link.HeapSpec.vec_index_ok hnode, bind_ok, hsv, htr,
          core.result.Result.Insts.CoreOpsTry.branch, hkv, uncurry_apply_pair, hr2e,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        simp
      · exact ⟨hr2.1, by simp only [nsize]; omega, .inr (by have := hr2.2; omega)⟩
    | Ok u2 =>
      have hroom1 : HeapStepRoom heap1 := by
        have h8 : (alloc.vec.Vec.len heap1.cells).val ≤ heapRoom := hr2
        unfold HeapStepRoom
        omega
      have hrv1 : ReqValRep ctx.request.values.val heap1 rvu.val rv :=
        heapExtends_reqVal hext1 hrv
      obtain ⟨r3, hr3e, hr3⟩ := reads_room_ok hw1 hrv1 hsr hame hKF hle (refReads := rs')
        (fun hS ns h => readsSup_pathsRead (hsup M' rs' o' hst) hS h)
      cases r3 with
      | Err s =>
        refine ⟨.Err s, self1, heap1, ?_, hext1, hw1, hcs1, hx1, hinv1, ?_⟩
        · unfold eval.paths.NamedPaths.step
          simp only [eval.paths.NamedPaths.step_supplied, eval.paths.supplied_room,
          hame, hnew, hknown, hshape, Lemma.Link.HeapSpec.vec_index_ok hnode, bind_ok, hsv, htr,
            core.result.Result.Insts.CoreOpsTry.branch, hkv, uncurry_apply_pair, hr2e, hr3e,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          simp
        · exact ⟨hr3.1, by simp only [nsize]; omega, .inl (by rw [hcost]; have := hr3.2; omega)⟩
      | Ok u3 =>
        have hroomK : KnownReadsRoom heap1 known rv := hr3
        have hcore1 := Lemma.Link.ga_stepEnv_ext hE.core hext1 hw1
        have hE1 : StepEnv ctx heap1 c memo es :=
          ⟨hcore1.1, hcore1.2.1, hcore1.2.2.1, hcore1.2.2.2.1, hcore1.2.2.2.2.1,
            hcore1.2.2.2.2.2.1, hcore1.2.2.2.2.2.2, hroom1, hcs1⟩
        have hrep1 : PlaceRep ctx.program.exprs.nodes.val heap1 place ⟨Φ, .given l fb⟩ :=
          Lemma.Link.HeapSpec.heapExtends_place hext1 hrep
        have hconcl := hS.2.2.2.2.1 ctx heap1 c memo es place ⟨Φ, .given l fb⟩ known l fb lu fbu
          ⟨hE1, hrep1, hfits, hhas, hside⟩ rfl hnode (fun rv' hb' hr' => by
            obtain rfl : rv = rv' := Option.some.inj (hr.symm.trans hr')
            refine ⟨hsr, fun D' m' hD' hm' => ?_⟩
            obtain rfl : D = D' := Option.some.inj (hD.symm.trans hD')
            obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
            exact ⟨hKF.rep, hroomK⟩)
        -- the cursor of an earlier `Need` is the cursor of a run with what is known now
        have hcur : eval.given.step_given ctx heap1 memo place (lu, fbu) k known =
            eval.given.step_given ctx heap1 memo place (lu, fbu) 0#usize known := by
          rcases hk with rfl | ⟨π', hp', hcase⟩
          · rfl
          · obtain rfl : π' = ⟨Φ, .given l fb⟩ := placeFun hp' hrep
            rcases hcase with ⟨hns, -⟩ | ⟨heapA, heapB, memo0, es0, π0, lu0, fbu0, l0, fb0, D0,
              m0, rv0, key0, rvu0, n0, qs0, known0, q0, g1, gAB, g2, g3, g4, g5, g6, g7, g8, g9,
              g10, g11, g12, g13, g14, g15, g16⟩
            · exact (hns ⟨l, fb, rv, rfl, hb, hr⟩).elim
            · have hA0 : HeapExtends heapA heap := heapExtends_trans gAB g14
              obtain rfl : π0 = ⟨Φ, .given l fb⟩ := placeFun (Lemma.Link.HeapSpec.heapExtends_place hA0 g2) hrep
              rw [hnode] at g3
              cases g3
              cases g4
              obtain rfl : D = D0 := Option.some.inj (hD.symm.trans g6)
              obtain rfl : m = m0 := Option.some.inj (hm.symm.trans g7)
              obtain rfl : rv = rv0 := Option.some.inj (hr.symm.trans g8)
              obtain rfl : key0 = key :=
                UScalar.eq_of_val_eq (given_pathRep_inj hw (Lemma.Link.HeapSpec.pathRep_mono hA0 g9) hkey)
              rw [hlook] at g10
              simp only [ok.injEq, Option.some.injEq] at g10
              subst g10
              have hA1' : HeapExtends heapA heap1 := heapExtends_trans hA0 hext1
              obtain rfl : known0 = known :=
                KnownMade.fun g12 hA1' hw1 (g16.found.trans hfd1)
                  ((g16.paths g11 hF.ix).trans hq1) hF1.ix.nodup hKM
              exact givenCursorAt_proof place lu fbu known0 ⟨Φ, .given l fb⟩ q0 k g1 g2 hnode g13
                (heapExtends_trans g14 hext1) g15 hE1
        obtain ⟨s, heap2, hrun, hext2, hw2, hcs2, hm2⟩ := concl_cases hconcl hle hst hdb
        have hext02 : HeapExtends heap heap2 := heapExtends_trans hext1 hext2
        have hinv2 : NInv ctx c heap2 (Memo.ofEntries es) self1 :=
          hinv1.mono hext2 (fun _ _ h => h)
        have hstep : eval.paths.NamedPaths.step named ctx heap memo place k keep =
            ok (.Ok s, self1, heap2) := by
          unfold eval.paths.NamedPaths.step
          simp only [eval.paths.NamedPaths.step_supplied, eval.paths.supplied_room,
          hame, hnew, hknown, hshape, Lemma.Link.HeapSpec.vec_index_ok hnode, bind_ok, hsv, htr,
            core.result.Result.Insts.CoreOpsTry.branch, hkv, uncurry_apply_pair, hr2e, hr3e,
            hcur, hrun]
        cases s with
        | Done rs o =>
          obtain ⟨rs0, o0, hdr, hs0, hc⟩ := hm2
          exact ⟨_, self1, heap2, hstep, hext02, hw2, hcs2, hx1, hinv2, rs0, o0, hdr.2,
            fun _ => hdr.1, hs0, by simp only [nsize]; omega⟩
        | Need q k' =>
          obtain ⟨πq, hq, hnone, hf, hc⟩ := hm2
          refine ⟨_, self1, heap2, hstep, hext02, hw2, hcs2, hx1, hinv2, πq, hq, hnone, hf, ?_,
            by simp only [nsize]; omega⟩
          exact .inr ⟨_, Lemma.Link.HeapSpec.heapExtends_place hext2 hrep1, .inr ⟨heap1, heap2, memo, es,
            ⟨Φ, .given l fb⟩, lu, fbu, l, fb, D, m, rv, key, rvu, self1, qs1, known, q, hE1,
            hext2, hrep1, hnode, rfl, hb, hD, hm, hr, Lemma.Link.HeapSpec.pathRep_mono hext1 hkey, hlook, hF1.ix, hKM,
            hrun, heapExtends_refl _, List.prefix_refl _, .inl rfl⟩⟩

/-! ## The step of any place -/

/-- `NamedPaths::step` from any memo of entries, for a place that has a rule in a memo that has what
the memo has. -/
theorem named_step (hS : StepRefines) (hC : StepCursor) {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo} {es : List Entry}
    {named : eval.paths.NamedPaths} {place : eval.outcome.Place} {π : Place} {k : Usize}
    {keep : Bool} {M' : Memo} {rs' : List Place} {o' : Outcome}
    (henv : StepEnv ctx heap c memo es) (hinv : NInv ctx c heap (Memo.ofEntries es) named)
    (hrep : PlaceRep ctx.program.exprs.nodes.val heap place π)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hhas : c.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hside : StepSide c (Memo.ofEntries es) π) (hk : NCursor ctx c place heap memo named k)
    (hle : (Memo.ofEntries es).Le M') (hst : Step c M' π rs' o') (hdb : o'.DimBounded) :
    ∃ r named' heap', eval.paths.NamedPaths.step named ctx heap memo place k keep =
        .ok (r, named', heap') ∧
      HeapExtends heap heap' ∧ WfHeap ctx.program.exprs.nodes.val heap' ∧ CellsSmall heap' ∧
      NExt named named' ∧ NInv ctx c heap' (Memo.ofEntries es) named' ∧
      NamedStepPost nsize ctx c es π rs' keep heap named r heap' named'
        (NCursor ctx c place heap' memo named') := by
  by_cases hsup : Supplied c π
  · obtain ⟨l, fb, rv, hexpr, hb, hr⟩ := hsup
    obtain ⟨Φ, e⟩ := π
    simp only at hexpr hb hr
    subst hexpr
    exact step_supplied hS henv hinv hrep hfits hhas hside hb hr hk hle hst hdb
  · have hcf : CursorFrom ctx c place heap memo k := by
      rcases hk with rfl | ⟨π', hp', hcase⟩
      · exact .start _ _
      · obtain rfl : π' = π := placeFun hp' hrep
        rcases hcase with ⟨-, h⟩ | ⟨heapA, heapB, memo0, es0, π0, lu0, fbu0, l0, fb0, D0, m0,
          rv0, key0, rvu0, n0, qs0, known0, q0, g1, gAB, g2, g3, g4, g5, g6, g7, g8, g9, g10,
          g11, g12, g13, g14, g15, g16⟩
        · exact h
        · obtain rfl : π0 = π' := placeFun (Lemma.Link.HeapSpec.heapExtends_place (heapExtends_trans gAB g14) g2) hrep
          exact (hsup ⟨l0, fb0, rv0, g4, g5, g8⟩).elim
    exact step_not_supplied hS hC ⟨henv, hrep, hfits, hhas, hside⟩ hinv hsup hcf hle
      hst hdb

/-! ## The model -/

/-- The model of the Rust `NamedPaths`. -/
def rustNamed (hS : StepRefines) (hC : StepCursor) : NamedModel where
  Inv := NInv
  paths := fun h => h.1
  found := fun h => h.2.1
  Ext := NExt
  Cursor := NCursor
  size := nsize
  size_eq := fun _ => rfl
  ext_refl := fun _ => .inl rfl
  ext_trans := NExt.trans
  size_mono := fun h => h.found.length_le
  size_le := fun h => h.2.2
  inv_mono := fun h he _ hM => h.mono he hM
  new := fun ctx c heap M _ => named_new ctx c heap M
  cursor_start := fun _ _ _ _ _ _ => .inl rfl
  cursor_mono := fun h he hm hx => h.mono he hm hx
  step := fun _ _ _ _ _ _ _ _ _ _ _ _ _ henv hroom hinv hrep hfits hhas hside hk hle hst hdb =>
    named_step hS hC (henv.step hroom) hinv hrep hfits hhas hside hk hle hst hdb

end Lemma.Machine
