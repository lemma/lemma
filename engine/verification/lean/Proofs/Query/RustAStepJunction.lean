module

public import Proofs.Query.RustAStepSearch
public import Proofs.Query.RustLists1Comp
public import Proofs.Query.RustSearchDistinct
public import Proofs.Query.RustLists1ErrRead

/-! Part C7c of goal 5: **`abstract_step` at `and` and `or`**: the places of the operands, each once
(`distinct`), then `junction` with no list from an empty `Gathered` (`andOr_junction_spec`).

The place it reports is read by a step of `and`/`or` after places given that may not decide
(`andOr_errRead`), so its error is `AStepErrPost`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch Lemma.Link.QueryLists
open Classical

/-- The first position of a place in a list. -/
theorem exists_first_getElem? {π : Place} : ∀ {rs : List Place}, π ∈ rs →
    ∃ j : Nat, rs[j]? = some π ∧ ∀ i < j, ∀ r, rs[i]? = some r → r ≠ π
  | [], h => by simp at h
  | r0 :: rs, h => by
    by_cases he : r0 = π
    · exact ⟨0, by simp [he], fun i hi => by omega⟩
    · obtain ⟨j, hj, hpre⟩ := exists_first_getElem? ((List.mem_cons.mp h).resolve_left
        (fun e => he e.symm))
      refine ⟨j + 1, by simpa using hj, fun i hi r hr => ?_⟩
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        exact he
      · exact hpre i (by omega) r (by simpa using hr)

/-- The memo of a run of `and`/`or` that decides at `π`. -/
noncomputable def aoM (w : World) (π : Place) (b : Bool) : Memo := fun ρ =>
  if ρ = π then some (.val (.bool b)) else
  if h : ∃ o, MayOut w ρ o ∧ o.IsBool b = false then some (Classical.choose h) else
  some (finalWitness w.ctx ρ)

/-- **An operand of `and`/`or` looked at** (`jScan`) after operands given that may not decide: read
by a step of `and`/`or` after those operands. -/
theorem andOr_errRead {w : World} {gv : List Place} {R : Place → ARec} {b : Bool} {Φ : Ir.Frame}
    {x : Expr} {es : List Expr} (hx : (x = .and es ∧ b = false) ∨ (x = .or es ∧ b = true))
    (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ)) {k : Nat} {π : Place}
    (hk : (jScan b R (andOrPlaces Φ es))[k]? = some π)
    (hpre : ∀ ρ ∈ (jScan b R (andOrPlaces Φ es)).take k, ρ ∈ gv) :
    AStepErrRead w gv ⟨Φ, x⟩ π := by
  set πs := andOrPlaces Φ es with hπs
  have hnd : πs.Nodup := nodup_eraseDups _
  have hkπ : πs[k]? = some π := QueryLists.prefix_getElem? (jScan_prefix b R πs) hk
  have hjl : ∀ j < k, j < (jScan b R πs).length := fun j hj => by
    have := (List.getElem?_eq_some_iff.mp hk).1
    omega
  have hjF : ∀ j < k, ∀ ρ, πs[j]? = some ρ → (jScan b R πs)[j]? = some ρ := by
    intro j hj ρ hρ
    rw [QueryLists.prefix_getElem? (jScan_prefix b R πs) (List.getElem?_eq_getElem (hjl j hj))] at hρ
    rw [List.getElem?_eq_getElem (hjl j hj), hρ]
  have hgv : ∀ j < k, ∀ ρ, πs[j]? = some ρ → ρ ∈ gv := fun j hj ρ hρ =>
    hpre ρ (getElem?_mem_take hj (hjF j hj ρ hρ))
  have hnot : ∀ j < k, ∀ ρ, πs[j]? = some ρ → ∃ o, MayOut w ρ o ∧ o.IsBool b = false :=
    fun j hj ρ hρ => (Decide.rep_mayNot (hEx ρ (hgv j hj ρ hρ)) b).mp (jScan_mayNot hk j hj ρ hρ)
  set M := aoM w π b with hMdef
  have hMpre : ∀ j < k, ∀ ρ, πs[j]? = some ρ → ∃ o, M ρ = some o ∧ MayOut w ρ o ∧
      o.IsBool b = false := by
    intro j hj ρ hρ
    have hρπ : ρ ≠ π := getElem?_ne_of_nodup hnd hρ hkπ (by omega)
    have hh := hnot j hj ρ hρ
    exact ⟨Classical.choose hh, by simp [M, aoM, hρπ, hh], (Classical.choose_spec hh).1,
      (Classical.choose_spec hh).2⟩
  obtain ⟨os, hos⟩ := gj_prefix (M := M) (b := b) πs k
    (fun j hj ρ hρ => by
      obtain ⟨o, hM, -, hb⟩ := hMpre j hj ρ hρ
      exact ⟨o, hM, hb⟩) hkπ
    ⟨.val (.bool b), by simp [M, aoM], by simp [Outcome.IsBool]⟩
  obtain ⟨rs, os2, hj, hm, -⟩ := getJunction_of_eraseDups (b := b) (ps := es.map fun e => ⟨Φ, e⟩)
    hos
  obtain ⟨o, ho, -⟩ := Decide.junction_some b os2
  have hs : Step w.ctx M ⟨Φ, x⟩ rs o := by
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Step.and hj ho
    · exact Step.or hj ho
  obtain ⟨j, hjπ, hjpre⟩ := exists_first_getElem? ((hm π).mpr (by simp))
  refine ⟨M, rs, o, j, hs, hjπ, fun i hi r hr => ?_⟩
  have hrm : r ∈ πs.take k := by
    have h1 := (hm r).mp (List.mem_of_getElem? hr)
    rcases List.mem_append.mp h1 with h1 | h1
    · exact h1
    · simp only [List.mem_singleton] at h1
      exact absurd h1 (hjpre i hi r hr)
  obtain ⟨i', hi', hri'⟩ := mem_take_getElem? hrm
  obtain ⟨o', hM', hmo, -⟩ := hMpre i' hi' r hri'
  refine ⟨hgv i' hi' r hri', fun o'' hM'' => ?_⟩
  rw [hM', Option.some.injEq] at hM''
  exact hM'' ▸ hmo

/-- `junction` over the operands of `and`/`or`, then the result: `AStepFull`. -/
theorem andOr_tail_spec {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {Φ : Ir.Frame} {op : Expr} {es : List Expr} {b : Bool}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hcs : CellsSmall heap) (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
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
      AStepFull ctx.program.exprs.nodes.val w ps ⟨Φ, op⟩ heap more r ∧
      AStepGrow heap more ((andOrPlaces Φ es).length + 1) r ⦄ := by
  have hel : ¬ (⟨Φ, op⟩ : Place).IsElement := by
    rintro ⟨k, hk, -⟩
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hk
  have hc : ∀ l b', (⟨Φ, op⟩ : Place).expr.bodyOp? = some (l, b') →
      ¬ w.Changes ⟨(⟨Φ, op⟩ : Place).frame, l⟩ := by
    intro l b' hb
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hb
  have hng : ∀ l fb, op ≠ .given l fb := by
    intro l fb h
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases h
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
    obtain ⟨hh, -, k, σ, hk, hσ, hpre, hqk⟩ := herr q rfl
    dsimp only at hh
    subst hh
    obtain ⟨σ', hσ', hqr⟩ := Lists.forall₂_getElem?_left hq (by rw [← deref_val]; exact hqk)
    obtain ⟨t, ht⟩ := jScan_prefix b R (andOrPlaces Φ es)
    have : (andOrPlaces Φ es)[k]? = some σ := by
      rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
      exact hk
    rw [this] at hσ'
    cases hσ'
    have hrd := andOr_errRead hx hE hk hpre
    exact ⟨⟨⟨heapExtends_refl _, hw, hcs, hD, fun q' hq' => by
      cases hq'
      exact ⟨σ, [], [], hqr, hσ, by simp, .nil, (fun _ h => by cases h),
        List.nodup_singleton _⟩,
      fun r hr => by cases hr⟩, fun q' hq' => by
        cases hq'
        exact errPost_one hqr (Or.inr ⟨hel, hc, hrd.readIf⟩)⟩,
      Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | Ok u =>
    rw [QueryWorld.branch_ok', bind_ok]
    dsimp only
    obtain ⟨-, hG, C, rs', hgC, hC, hnd, hrd, -⟩ := hok u rfl
    refine spec_bind (gathered_into_result_spec g1) ?_
    rintro a ⟨ha1, ha2⟩
    rw [spec_ok]
    refine ⟨⟨⟨hG.1, hG.2.1, hG.2.2.2 hcs, depthRep_extend hG.1 hD, fun q hq => by simp at hq,
      fun r hr => ?_⟩, fun q hq => by simp at hq⟩, hG.2.2.1, Nat.le_add_right _ _⟩
    simp only [core.result.Result.Ok.injEq] at hr
    subst hr
    exact ⟨rfl, C, rs', by rw [ha1]; exact hgC.1, by rw [ha2]; exact hgC.2.1.1, hnd,
      astepSets_stepOut hng hC hrd⟩

/-- **`abstract_step` at `and` and `or`.** -/
theorem astep_andOr_spec {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
    {ps : List Place} {R : Place → ARec} {place : eval.outcome.Place} {Φ : Ir.Frame} {op : Expr}
    {es : List Expr} {b : Bool}
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hcs : CellsSmall heap) (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R)
    (hE : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hsz : ∀ ρ ∈ ps, (R ρ).rep.size + 2 ≤ Usize.max)
    (hx : (op = .and es ∧ b = false) ∨ (op = .or es ∧ b = true))
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, op⟩)
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (hroomE : es.length + 2 ≤ Usize.max)
    (hroomH : heap.cells.val.length + (andOrPlaces Φ es).length + 3 ≤ Usize.max)
    (hroomR : (andOrPlaces Φ es).length + 3 ≤ Usize.max) (more : alloc.vec.Vec eval.outcome.Place) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps ⟨Φ, op⟩ heap more r ∧
      AStepGrow heap more ((andOrPlaces Φ es).length + 1) r ⦄ := by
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
      exact andOr_tail_spec hn hw hcs hD hrr hE hsz (Or.inl ⟨rfl, rfl⟩) hqr hroomH hroomR more
  · cases hex with
    | or h he =>
      rw [s1_node_index ctx place _ h, bind_ok]
      obtain ⟨v, hv, hvr⟩ := s1_spec_exists (Lists.places_of_rep place.frame Φ _ _ hf
        (forall₂_ids he))
      have hlen : (es.map fun e => (⟨Φ, e⟩ : Place)).length + 2 ≤ Usize.max := by simpa using hroomE
      obtain ⟨qs, hqs, hqr⟩ := s1_spec_exists (distinct_spec hn hw (ps := alloc.vec.Vec.deref v)
        (by rw [deref_val]; exact hvr) hlen)
      simp only [bind_ok, hv, hqs]
      exact andOr_tail_spec hn hw hcs hD hrr hE hsz (Or.inr ⟨rfl, rfl⟩) hqr hroomH hroomR more

end Lemma.Link.QueryAStep
