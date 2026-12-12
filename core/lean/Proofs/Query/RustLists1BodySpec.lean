module

public import Proofs.Query.RustLists1Over

/-! Part C7b of goal 5 (proof plan 2.5), run 6, item 2: **`body_operator_spec`**, the whole
`body_operator` of `astep/lists.rs` (`map`, `filter`, `sort`, `find`, `any`, `all`, `sum`,
`product`).

The list place not given is the error. A `Top` list place: nothing (`body_top`: no run). Else at
`map` the search in the mode `Pass` (`search_spec`, `leaves_witOutF` with no fixed entry,
`map_wit_exact`, `map_wit_reads`); at the others the final violation and the read of the list when
the list place may be a violation (`noneOut_exact`), then `over_list` over each list of the rep
(`body_loop_spec`): under the pinned premise (at most one outcome) and since the ids of a rep are
distinct values (`repLists_nodup`), the lists are none or one (`pinned_lists`).

Premises left: the pinned premise (`hpu`, `pinned_unique`), `hfix` (a place that changes may have
a `present` source, `fix_changes`), those of the search of `map` (`MapPrem`: `LoopHyp` and
those of `searchTotal_witnesses`, as for `end` and `elementwise`), those of `elementwise` (`EwPrem`), and the bounds
and rooms. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryWorld (branch_ok' branch_err' from_residual_err')

/-- The `At` of `over_list` that `body_operator` builds. -/
def atOf (ctx : eval.context.Ctx) (look : eval.query.astep.Look) (place : eval.outcome.Place)
    (l : Usize) : eval.query.astep.lists.At :=
  { ctx := ctx, look := look, place := place, rho := { frame := place.frame, expr := l } }

/-- What the loop of `body_operator` keeps of a result of `over_list`. -/
def needOf : core.result.Result Unit eval.outcome.Place → Option eval.outcome.Place
  | .Ok _ => none
  | .Err q => some q

/-- A result of `over_list`. -/
abbrev ORes := core.result.Result Unit eval.outcome.Place × eval.heap.Heap ×
  eval.query.table.DepthTable × eval.query.astep.Gathered × alloc.vec.Vec eval.outcome.Place

/-- **The loop of `body_operator`** over no list or one list: nothing, or `over_list` once. -/
theorem body_loop_spec (ctx : eval.context.Ctx) (look : eval.query.astep.Look)
    (place : eval.outcome.Place) (lI : Usize) (heap : eval.heap.Heap)
    (depths : eval.query.table.DepthTable) (more : alloc.vec.Vec eval.outcome.Place)
    (g : eval.query.astep.Gathered) {lists : alloc.vec.Vec Usize} {P : ORes → Prop}
    (h : lists.val = [] ∨ ∃ vI, lists.val = [vI] ∧
      eval.query.astep.lists.over_list heap depths (atOf ctx look place lI) vI g more ⦃ P ⦄) :
    eval.query.astep.lists.body_operator_loop0 ctx.program.exprs.nodes ctx.program.exprs.slots
      ctx.program.definitions ctx.program.measures ctx.program.root ctx.annotations ctx.tables
      ctx.request heap depths look.ctx.program look.ctx.annotations look.ctx.tables
      look.ctx.request look.reps more g look.limit place.frame place.expr place.frame lI lists
      none 0#usize ⦃ r =>
      (lists.val = [] ∧ r = (heap, depths, more, g, none)) ∨
      ∃ ro, P ro ∧ r = (ro.2.1, ro.2.2.1, ro.2.2.2.2, ro.2.2.2.1, needOf ro.1) ⦄ := by
  unfold eval.query.astep.lists.body_operator_loop0
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.query.table.DepthTable ×
      alloc.vec.Vec eval.outcome.Place × eval.query.astep.Gathered × Option eval.outcome.Place ×
      Usize => 1 - x.2.2.2.2.2.val)
    (inv := fun x => x = (heap, depths, more, g, none, 0#usize) ∨
      ∃ ro, lists.val.length = 1 ∧ P ro ∧
        (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1) =
          (ro.2.1, ro.2.2.1, ro.2.2.2.2, ro.2.2.2.1, needOf ro.1) ∧ x.2.2.2.2.2.val = 1)
  · rintro ⟨heap1, depths1, more1, g1, need1, k⟩ hI
    unfold eval.query.astep.lists.body_operator_loop0.body
    rcases hI with hI | ⟨ro, hlen, hP, hI, hk⟩
    · simp only [Prod.mk.injEq] at hI
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hI
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      rcases h with h0 | ⟨vI, h1, hP⟩
      · have : ¬ (0#usize < alloc.vec.Vec.len lists) := by
          have := alloc.vec.Vec.len_val lists
          have hl0 : lists.val.length = 0 := by rw [h0]; rfl
          scalar_tac
        simp only [this, ↓reduceIte]
        rw [spec_ok]
        exact Or.inl ⟨h0, rfl⟩
      · have hlt : 0#usize < alloc.vec.Vec.len lists := by
          have := alloc.vec.Vec.len_val lists
          have hl1 : lists.val.length = 1 := by rw [h1]; rfl
          scalar_tac
        simp only [hlt, ↓reduceIte]
        rw [vec_index_ok _ _ _ (by rw [h1]; rfl), bind_ok]
        refine spec_bind hP ?_
        rintro ⟨r2, heap2, depths2, g2, more2⟩ hp
        obtain ⟨k1, hk1, hk1v⟩ := Cursor.usize_succ (k := 0#usize) (by scalar_tac)
        simp only [Std.uncurry_apply_pair]
        cases r2 with
        | Ok u =>
          simp only [bind_ok, hk1]
          rw [spec_ok]
          refine ⟨Or.inr ⟨_, by rw [h1]; rfl, hp, rfl, by rw [hk1v]; rfl⟩, ?_⟩
          simp only [hk1v]
          scalar_tac
        | Err q =>
          simp only [bind_ok, hk1]
          rw [spec_ok]
          refine ⟨Or.inr ⟨_, by rw [h1]; rfl, hp, rfl, by rw [hk1v]; rfl⟩, ?_⟩
          simp only [hk1v]
          scalar_tac
    · simp only [Prod.mk.injEq] at hI
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hI
      rcases hro : ro.1 with u | q
      · simp only [needOf, core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
        have : ¬ (k < alloc.vec.Vec.len lists) := by
          have := alloc.vec.Vec.len_val lists
          scalar_tac
        simp only [this, ↓reduceIte]
        rw [spec_ok]
        exact Or.inr ⟨ro, hP, by simp [hro]⟩
      · simp only [needOf, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
          ↓reduceIte]
        rw [spec_ok]
        exact Or.inr ⟨ro, hP, by simp [hro]⟩
  · exact Or.inl rfl

/-- The ids of the lists of a rep are distinct, and stand for values one to one: the lists of the
rep differ. -/
theorem repLists_nodup {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    (repLists A).Nodup := by
  rcases A with p | r' | ⟨f, p⟩
  · simp [repLists]
  · simp [repLists]
  · cases r with
    | Plain f' p' =>
      obtain ⟨-, ⟨ls, hls, hlf⟩, -⟩ := h
      have := nodup_of_forall₂ (f := id) (g := id)
        (R := fun (v : Value) (i : Nat) => ValueRep nodes heap i v)
        (fun a a' b b' h1 h2 he => by
          subst he
          exact valueRep_inj hw _ _ _ h1 h2) hlf.flip (by simpa using hls.2.1)
      simpa [repLists] using this
    | Top _ => exact h.elim
    | Single _ => exact h.elim

/-- The heap and vector budgets of a search have different units. The former can
use a cumulative charge for the actual visited nodes. -/
def SearchBudget (L : LoopEnv) (ctx : eval.context.Ctx) (place : eval.outcome.Place) (Hb : Nat) :=
  L.T ≤ Hb ∧ ∃ paid, SearchCharge L ctx place paid ∧ paid L.T ≤ Hb

theorem uniform_searchBudget {L : LoopEnv} {ctx : eval.context.Ctx} {place : eval.outcome.Place}
    {Hb : Nat} (h : L.T * (L.Cost + 5) ≤ Hb) : SearchBudget L ctx place Hb :=
  ⟨le_trans (Nat.le_mul_of_pos_right _ (by omega)) h,
    uniformCharge L, uniform_searchCharge L ctx place, h⟩

/-- The premises of the search of `map` (`search` in the mode `Pass` with no fixed entry): those of
`search_spec` with no objects (`Ob`), those of `searchTotal_witnesses` (the typed world,
`RowsFixed`, `GoodP`), and the bounds `Hb`, `Sz`. -/
def MapPrem (L : LoopEnv) (Lim : Nat) (look : eval.query.astep.Look)
    (place : eval.outcome.Place) (w : World) (A : Annotations) (LL : Limits)
    (nodes : List ir.program.Node)
    (heap : eval.heap.Heap) (gv : List Place) (R : Place → ARec) (π : Place)
    (more : alloc.vec.Vec eval.outcome.Place) (Hb Sz : Nat) : Prop :=
  LoopHyp L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request place
    .Pass look.reps look.limit ∧
  L.nodes = nodes ∧ L.heap0 = heap ∧ L.ps = gv ∧ L.R = R ∧ L.Ob = [] ∧ L.fixedR = [] ∧
  L.fixedL = [] ∧ L.c = w.ctx ∧ L.S = stepRes L.c π ∧ L.lim = w.depthLimit ∧
  TS.Hyp w A LL ∧ TS.RowsFixed w ∧ (∀ ρ ∈ gv, GoodP w A ρ) ∧ GoodP w A π ∧
  more.val.length + L.T ≤ Usize.max ∧
  SearchBudget L look.ctx place Hb ∧ L.T ≤ Sz

/-- The error of `body_operator`: the list place not given; or at `map` the error of the search;
or at the others, the list place given, the error of `over_list` over the one list of the list
place. -/
def BodyErr (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (depths : eval.query.table.DepthTable) (more : alloc.vec.Vec eval.outcome.Place)
    (gv : List Place) (R : Place → ARec) (Lm : LoopEnv) (Φ : Ir.Frame) (x l e : Expr)
    (place : eval.outcome.Place) (lI : Usize)
    (r : core.result.Result eval.query.astep.AResult eval.outcome.Place × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place)
    (q : eval.outcome.Place) : Prop :=
  (q = { place with expr := lI } ∧ (⟨Φ, l⟩ : Place) ∉ gv ∧ r.2 = (heap, depths, more)) ∨
  ((∃ b, x = .map l b) ∧ SearchPost Lm more (.Err q, r.2.1, r.2.2.1, r.2.2.2)) ∨
  ((ListBody x l e ∧ (⟨Φ, l⟩ : Place) ∈ gv) ∧ ∃ v ts, repLists (R ⟨Φ, l⟩).rep = [v] ∧
    v.asList? = some ts ∧ OverErr nodes r.2.1 gv R Φ x l e ts more r.2.2.2 q)

/-- What `body_operator` gives when no place is missing: the rep is exact for the closure of the
outcomes of the abstract step, the reads (each once) are its reads. -/
abbrev BodyOk (nodes : List ir.program.Node) (w : World) (π : Place) (Sz : Nat)
    (heap' : eval.heap.Heap) (res : eval.query.astep.AResult) : Prop :=
  ∃ sv rds, RepRep nodes heap' res.rep sv ∧ List.Forall₂ (PlaceRep nodes heap') res.reads.val rds ∧
    rds.Nodup ∧ sv.size ≤ Sz ∧ Exact (Clo (StepOut w π)) sv ∧
    ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs

/-- **`body_operator` ends `Ok`**: the list place is given and, when it is not `Top`, at `map` the
search misses no place, at the others `over_list` ends `Ok` over each list of the list place. -/
def BodyDone (w : World) (gv : List Place) (R : Place → ARec) (Φ : Ir.Frame) (x l e : Expr) :
    Prop :=
  (⟨Φ, l⟩ : Place) ∈ gv ∧ (¬ MayBePresent w ⟨Φ, l⟩ →
    ((∃ b, x = .map l b) → ∀ q, ¬ Missed (SK w.ctx R gv .pass ⟨Φ, x⟩)
      (fun gs => Reach (SK w.ctx R gv .pass ⟨Φ, x⟩) gs ∧ (SK w.ctx R gv .pass ⟨Φ, x⟩ gs).IsLeaf) q) ∧
    (ListBody x l e → ∀ v ∈ repLists (R ⟨Φ, l⟩).rep, ∀ ts, v.asList? = some ts →
      OverDone gv R Φ x l e ts))

theorem listBody_not_map {x l e : Expr} (h : ListBody x l e) : ¬ ∃ b, x = .map l b := by
  rintro ⟨b, rfl⟩
  rcases h with (h | ⟨d, h⟩ | ⟨ty, h⟩ | h) | h | h | h <;> cases h

section

variable {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
  {look : eval.query.astep.Look} {place : eval.outcome.Place} {lI : Usize}
  {nodes : List ir.program.Node} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
  {gv : List Place} {R : Place → ARec} {more : alloc.vec.Vec eval.outcome.Place}
  {Φ : Ir.Frame} {x l e : Expr} {Hb Sz : Nat}

open Classical in
/-- The arm of `body_operator` at a list operator with a body but `map`, over a list place that
is not `Top`: the final violation and the read of the list when the list place may be a violation,
then `over_list` over each list of the rep. -/
theorem body_rest_spec (Lm : LoopEnv) (val : eval.query.table.Rep) (g : eval.query.astep.Gathered)
    (hN : ctx.program.exprs.nodes.val = nodes) (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (hroom : ListRoom heap) (hD : DepthRep nodes heap depths) (hE : RaiseEnv ctx w.ctx)
    (hrr : ReadRepsRep nodes heap look.reps gv R) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    (hΦ : FrameRep nodes heap place.frame.val Φ) (hop : ExprRep nodes place.expr.val x)
    (hl : ExprRep nodes lI.val l) (hX : ListBody x l e)
    (hval : RepRep nodes heap val (R ⟨Φ, l⟩).rep) (hρl : (⟨Φ, l⟩ : Place) ∈ gv)
    (hA : ARec.Rep w ⟨Φ, l⟩ (R ⟨Φ, l⟩))
    (hnt : ¬ MayBePresent w ⟨Φ, l⟩) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hpu : ∀ o o', MayOut w ⟨Φ, l⟩ o → MayOut w ⟨Φ, l⟩ o' → o = o')
    (hg : GatheredRep nodes heap g ARep.empty [] false)
    (hEw : EwX x l e → ∀ (vI : Usize) v ts, ValueRep nodes heap vI.val v → v.asList? = some ts →
      (∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) →
      EwPrem w A LL (atOf ctx look place lI) nodes heap gv R Φ x l e vI v ts more Hb Sz)
    (hFz : x = .find l e → 6 * (heap.cells.val.length + Hb) + 2 ≤ Usize.max ∧
      3 * (heap.cells.val.length + Hb) ≤ Sz)
    (hHb : ∀ v ts, (∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) → v.asList? = some ts →
      4 * ts.length + 3 ≤ Hb)
    (hSz : Sz + 2 ≤ Usize.max) :
    (do
      let b1 ← eval.query.decide.may_violation val
      let g1 ←
        if b1
        then
          do
          let r1 ← eval.query.astep.lists.final_rep
          let g2 ← eval.query.astep.Gathered.join_rep g r1
          eval.query.astep.Gathered.read g2 { place with expr := lI }
        else ok g
      let lists ← eval.query.astep.lists.lists_of val
      let (heap1, depths1, more1, g2, need) ←
        eval.query.astep.lists.body_operator_loop0 ctx.program.exprs.nodes
          ctx.program.exprs.slots ctx.program.definitions
          ctx.program.measures ctx.program.root ctx.annotations ctx.tables
          ctx.request heap depths look.ctx.program look.ctx.annotations
          look.ctx.tables look.ctx.request look.reps more g1 look.limit
          place.frame place.expr place.frame lI lists none 0#usize
      match need with
      | none =>
        let a ← eval.query.astep.Gathered.into_result g2
        ok (core.result.Result.Ok a, heap1, depths1, more1)
      | some q => ok (core.result.Result.Err q, heap1, depths1, more1)) ⦃ r =>
      Grew nodes heap r.2.1 Hb ∧ DepthRep nodes r.2.1 r.2.2.1 ∧
      (∀ q, r.1 = .Err q → BodyErr nodes heap depths more gv R Lm Φ x l e place lI r q) ∧
      (∀ res, r.1 = .Ok res → r.2.2.2.val = more.val ∧ BodyOk nodes w ⟨Φ, x⟩ Sz r.2.1 res) ∧
      (∀ q, r.1 = .Err q → ¬ BodyDone w gv R Φ x l e) ∧
      (∀ res, r.1 = .Ok res → BodyDone w gv R Φ x l e) ⦄ := by
  have hrho : PlaceRep nodes heap { place with expr := lI } ⟨Φ, l⟩ := ⟨hΦ, hl⟩
  have hb := listBody_bodyOp hX
  have hr40 := hroom.1
  refine spec_bind (may_violation_spec hval) ?_
  intro b1 hb1
  subst hb1
  refine spec_bind (Pₘ := fun g1 => ∃ C1 rs1 any1, GatheredRep nodes heap g1 C1 rs1 any1 ∧
      Exact (Clo (Union (fun _ => False) (NoneOut w ⟨Φ, l⟩))) C1 ∧ C1.size = 0 ∧ rs1.Nodup ∧
      rs1.length ≤ 1 ∧ ∀ ρ, ρ ∈ rs1 ↔ (∃ o, NoneOut w ⟨Φ, l⟩ o) ∧ ρ = ⟨Φ, l⟩) ?_ ?_
  · cases hmv : (R ⟨Φ, l⟩).rep.mayViolation with
    | true =>
      have hs := (mayViolation_iff hA hnt).mp hmv
      simp only [↓reduceIte]
      refine spec_bind (final_rep_spec nodes heap) ?_
      intro r1 hr1
      have h0 : (ARep.plain true AParts.empty).size = 0 := rfl
      refine spec_bind (gathered_join_rep_spec hw hg hr1 (by rw [aRep_empty_size, h0]; omega)
        exact_empty (noneOut_exact hnt hpu hs)) ?_
      rintro g2 ⟨C, hgC, hC, hCs⟩
      refine spec_mono (gathered_read_spec hn hw hgC hrho (by simp; omega)) ?_
      rintro g3 ⟨hg3, -⟩
      simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hg3
      refine ⟨C, _, true, hg3, hC, by rw [aRep_empty_size, h0] at hCs; omega, List.nodup_singleton _,
        by simp, fun ρ => ?_⟩
      simp only [List.mem_singleton]
      exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩
    | false =>
      have hne : ∀ o, ¬ NoneOut w ⟨Φ, l⟩ o := fun o ho => by
        have := (mayViolation_iff hA hnt).mpr ⟨o, ho⟩
        rw [hmv] at this
        cases this
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨ARep.empty, [], false, hg, exact_congr (clo_congr fun o =>
        ⟨False.elim, fun h => h.elim id (hne o)⟩) exact_empty, aRep_empty_size, List.nodup_nil,
        by simp, fun ρ => ?_⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      exact fun ⟨o, ho⟩ => (hne o ho).elim
  rintro g1 ⟨C1, rs1, any1, hg1, hC1, hC1s, hnd1, hl1, hrs1⟩
  obtain ⟨lists, hls, hlv⟩ := spec_imp_exists (lists_of_spec (nodes := nodes) (heap := heap) hval)
  rw [hls, bind_ok]
  rcases pinned_lists hA hnt hpu (repLists_nodup hw hval) with hnil | ⟨v, ts, hv1, hts, hpin, hnone⟩
  · -- no list
    rw [hnil] at hlv
    have hl0 : lists.val = [] := List.forall₂_nil_right_iff.mp hlv
    refine spec_bind (body_loop_spec ctx look place lI heap depths more g1 (P := fun _ => False)
      (Or.inl hl0)) ?_
    rintro ⟨heap1, depths1, more1, g2, need⟩ hpost
    rcases hpost with ⟨-, hr⟩ | ⟨ro, hP, -⟩
    · simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hr
      obtain ⟨hO, hRd⟩ := body_noList hb hA hnt hnil hch
      simp only [Std.uncurry_apply_pair]
      refine spec_bind (gathered_into_result_spec _) ?_
      rintro res ⟨hr1, hr2⟩
      rw [spec_ok]
      refine ⟨(Grew.refl hw).mono (Nat.zero_le _), hD, fun q hq => (by cases hq),
        fun res' hres' => ?_, fun q hq => (by cases hq), fun _ _ => ⟨hρl, fun _ =>
          ⟨fun hm => (listBody_not_map hX hm).elim, fun _ v hv => by rw [hnil] at hv; cases hv⟩⟩⟩
      simp only [core.result.Result.Ok.injEq] at hres'
      subst hres'
      refine ⟨rfl, C1, rs1, by rw [hr1]; exact hg1.1, by rw [hr2]; exact hg1.2.1.1, hnd1,
        by omega, exact_congr (clo_congr fun o => ?_) hC1, fun ρ => ?_⟩
      · rw [hO o]
        simp [RecordJoin.Union]
      · rw [hrs1 ρ, hRd ρ]
    · exact hP.elim
  · -- one list
    rw [hv1] at hlv
    obtain ⟨vI, u', hx, hnil', hlv'⟩ := List.forall₂_cons_right_iff.mp hlv
    rw [List.forall₂_nil_right_iff.mp hnil'] at hlv'
    have hn30 : ts.length ≤ 2 ^ 30 := hroom.asList_len hx hts
    have hrs0 : rs1 = [] := by
      rcases rs1 with _ | ⟨ρ, rs⟩
      · rfl
      · have := (hrs1 ρ).mp List.mem_cons_self
        obtain ⟨⟨o, ho⟩, -⟩ := this
        exact (hnone o ho).elim
    subst hrs0
    have hX' := hX
    refine spec_bind (body_loop_spec ctx look place lI heap depths more g1
      (P := OverPost nodes w heap gv R Φ x l e ts g1 C1 [] (Union (fun _ => False)
        (NoneOut w ⟨Φ, l⟩)) more Hb Sz)
      (Or.inr ⟨vI, hlv', over_list_spec (A := A) (LL := LL) hN hn hw hroom hD hE hrr hEx hsz hX hΦ
        hop hrho hx hts hpin hch hg1 hC1 (fun h => hEw h vI v ts hx hts hpin)
        hFz (hHb v ts hpin hts) (by simp; omega)
        (by rw [hC1s]; omega)⟩)) ?_
    rintro ⟨heap1, depths1, more1, g2, need⟩ hpost
    rcases hpost with ⟨hnil'', -⟩ | ⟨⟨r2, heap2, depths2, g3, more2⟩, hP, hr⟩
    · rw [hnil''] at hlv'
      cases hlv'
    · simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hr
      obtain ⟨hG, hD2, herr, hok, hdn⟩ := hP
      cases r2 with
      | Err q =>
        simp only [needOf, Std.uncurry_apply_pair]
        rw [spec_ok]
        refine ⟨hG, hD2, fun q' hq' => ?_, fun res hres => (by cases hres),
          fun _ _ hd => overDone_not_err ((hd.2 hnt).2 hX' v (by rw [hv1]; exact List.mem_singleton_self v)
            ts hts) (herr q rfl).2, fun res hres => (by cases hres)⟩
        cases hq'
        exact Or.inr (Or.inr ⟨⟨hX', hρl⟩, v, ts, hv1, hts, (herr q rfl).2⟩)
      | Ok u =>
        simp only [needOf, Std.uncurry_apply_pair]
        refine spec_bind (gathered_into_result_spec _) ?_
        rintro res ⟨hr1, hr2⟩
        rw [spec_ok]
        refine ⟨hG, hD2, fun q hq => (by cases hq), fun res' hres' => ?_, fun q hq => (by cases hq),
          fun _ _ => ⟨hρl, fun _ => ⟨fun hm => (listBody_not_map hX' hm).elim, fun _ v' hv' ts' hts' => ?_⟩⟩⟩
        swap
        · rw [hv1, List.mem_singleton] at hv'
          subst hv'
          rw [hts] at hts'
          cases hts'
          exact hdn u rfl
        simp only [core.result.Result.Ok.injEq] at hres'
        subst hres'
        obtain ⟨hmo, C, rs', hgC, hC, hCs, hnd, hrs'⟩ := hok u rfl
        refine ⟨hmo, C, rs', by rw [hr1]; exact hgC.1, by rw [hr2]; exact hgC.2.1.1,
          hnd List.nodup_nil, by omega, exact_congr (clo_congr fun o => ?_) hC, fun ρ => ?_⟩
        · simp only [RecordJoin.Union, false_or]
          exact ⟨fun h => h.elim (fun h' => (hnone o h').elim) id, Or.inr⟩
        · rw [hrs']
          simp

/-- **`body_operator`** of `astep/lists.rs`: a list operator with a body (`x.bodyOp? = some (l, e)`)
at `place`, its list at the node `lI`. Errors: `BodyErr`. On `Ok`: `more` unchanged, the list place
given, and `BodyOk`: the rep exact for the closure of the outcomes of the abstract step, the reads
(each once) its reads. -/
theorem body_operator_spec (Lm : LoopEnv) (Lim : Nat)
    (F : FamilyUnobserved w A) (hgl : (⟨Φ, l⟩ : Place) ∈ gv → GoodP w A ⟨Φ, l⟩)
    (hfix : ∀ ρ, w.Changes ρ → MayBePresent w ρ)
    (hN : ctx.program.exprs.nodes.val = nodes) (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (hroom : ListRoom heap) (hD : DepthRep nodes heap depths) (hE : RaiseEnv ctx w.ctx)
    (hrr : ReadRepsRep nodes heap look.reps gv R) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    (hΦ : FrameRep nodes heap place.frame.val Φ) (hop : ExprRep nodes place.expr.val x)
    (hl : ExprRep nodes lI.val l) (hb : x.bodyOp? = some (l, e))
    (hpu : (⟨Φ, l⟩ : Place) ∈ gv → ¬ MayBePresent w ⟨Φ, l⟩ →
      ∀ o o', MayOut w ⟨Φ, l⟩ o → MayOut w ⟨Φ, l⟩ o' → o = o')
    (hMap : x = .map l e → MapPrem Lm Lim look place w A LL nodes heap gv R ⟨Φ, x⟩ more Hb Sz)
    (hEw : EwX x l e → ∀ (vI : Usize) v ts, ValueRep nodes heap vI.val v → v.asList? = some ts →
      (∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) →
      EwPrem w A LL (atOf ctx look place lI) nodes heap gv R Φ x l e vI v ts more Hb Sz)
    (hFz : x = .find l e → 6 * (heap.cells.val.length + Hb) + 2 ≤ Usize.max ∧
      3 * (heap.cells.val.length + Hb) ≤ Sz)
    (hHb : ListBody x l e → ∀ v ts, (∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) → v.asList? = some ts →
      4 * ts.length + 3 ≤ Hb)
    (hSz : Sz + 2 ≤ Usize.max) :
    eval.query.astep.lists.body_operator ctx heap depths look place lI more ⦃ r =>
      Grew nodes heap r.2.1 Hb ∧ DepthRep nodes r.2.1 r.2.2.1 ∧
      (∀ q, r.1 = .Err q → BodyErr nodes heap depths more gv R Lm Φ x l e place lI r q) ∧
      (∀ res, r.1 = .Ok res → r.2.2.2.val = more.val ∧ BodyOk nodes w ⟨Φ, x⟩ Sz r.2.1 res) ∧
      (∀ q, r.1 = .Err q → ¬ BodyDone w gv R Φ x l e) ∧
      (∀ res, r.1 = .Ok res → BodyDone w gv R Φ x l e) ⦄ := by
  classical
  have hrho : PlaceRep nodes heap { place with expr := lI } ⟨Φ, l⟩ := ⟨hΦ, hl⟩
  unfold eval.query.astep.lists.body_operator
  obtain ⟨r0, hr0, herr0, hok0⟩ := spec_imp_exists (rep_of_spec hn hw hrr hrho)
  rw [hr0, bind_ok]
  cases r0 with
  | Err q =>
    obtain ⟨rfl, hq⟩ := (herr0 q).mp rfl
    simp only [branch_err', bind_ok, from_residual_err', spec_ok]
    exact ⟨(Grew.refl hw).mono (Nat.zero_le _), hD, fun q' hq' => by
      cases hq'
      exact Or.inl ⟨rfl, hq, rfl⟩, fun res hres => (by cases hres),
      fun _ _ hd => hq hd.1, fun res hres => (by cases hres)⟩
  | Ok val =>
    obtain ⟨hρl, hval⟩ := hok0 val rfl
    have hA := hEx _ hρl
    simp only [branch_ok', bind_ok]
    obtain ⟨g0, hg0e, hg0⟩ := spec_imp_exists (gathered_new_spec nodes heap)
    rw [hg0e, bind_ok]
    obtain ⟨t, hte, ht⟩ := spec_imp_exists (rep_is_top_spec hval)
    rw [hte, bind_ok]
    cases t with
    | true =>
      obtain ⟨p, hp⟩ := ht.mp rfl
      have hm : MayBePresent w ⟨Φ, l⟩ := hA.top.mp ⟨p, hp⟩
      have hno := body_top F hb (hgl hρl) hm
      simp only [↓reduceIte]
      refine spec_bind (gathered_into_result_spec g0) ?_
      rintro res ⟨hr1, hr2⟩
      rw [spec_ok]
      refine ⟨(Grew.refl hw).mono (Nat.zero_le _), hD, fun q hq => (by cases hq),
        fun res' hres' => ?_, fun q hq => (by cases hq), fun _ _ => ⟨hρl, fun hnm => (hnm hm).elim⟩⟩
      simp only [core.result.Result.Ok.injEq] at hres'
      subst hres'
      refine ⟨rfl, ARep.empty, [], by rw [hr1]; exact hg0.1, by rw [hr2]; exact hg0.2.1.1,
        List.nodup_nil, by rw [aRep_empty_size]; omega,
        exact_congr (clo_congr fun o => ⟨False.elim, fun ⟨M, rs, h, _⟩ => hno M rs o h⟩) exact_empty,
        fun ρ => ⟨fun h => (by cases h), fun ⟨M, rs, o, h, _⟩ => (hno M rs o h).elim⟩⟩
    | false =>
      have hnt : ¬ MayBePresent w ⟨Φ, l⟩ := fun hm => by
        obtain ⟨p, hp⟩ := hA.top.mpr hm
        have := ht.mpr ⟨p, hp⟩
        cases this
      have hch : ¬ w.Changes ⟨Φ, l⟩ := fun hc => hnt (hfix _ hc)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases bodyOp_cases hb with rfl | hX
      · -- `map`: the search in the mode `Pass`
        obtain ⟨H, hLn, hLh, hLp, hLR, hOb, hfR0, hfx, hc, hS, hlim, HW, hRF, hgs, hgπ, hmore,
          hHbL, hSzL⟩ := hMap rfl
        obtain ⟨a', b', hnode⟩ : ∃ a b : Usize,
            ctx.program.exprs.nodes.val[place.expr.val]? = some (.Map a b) := by
          cases hop with
          | map h _ _ => exact ⟨_, _, by rw [hN]; exact h⟩
        rw [vec_index_ok _ _ _ hnode, bind_ok]
        simp only [lift, bind_ok]
        subst hLn hLh hLp hLR
        have hm : Lm.m = .pass := H.modeEq
        have hTot : SearchTotal Lm.c ⟨Φ, .map l e⟩ Lm.K Lm.fixedL := by
          rw [loopKF_eq (L := Lm) hS, hc, hm, hfx]
          exact searchTotal_witnesses HW hRF hEx hgs hgπ map_notElement
            (Or.inl (Or.inr ⟨l, e, rfl⟩)) (fun h => by cases h) (fun _ _ h => by cases h)
        have hfx' : List.Forall₂ (EntryRep Lm.nodes Lm.heap0) Lm.fixedR Lm.fixedL := by
          rw [hfR0, hfx]; exact .nil
        have hnd : (Lm.fixedL.map (·.place)).Nodup := by rw [hfx]; exact List.nodup_nil
        obtain ⟨-, paid, hcharge, hpaid⟩ := hHbL
        refine spec_bind (search_spec_charged H hcharge depths _ more (by rw [hfR0]; rfl) hw hroom.2 hD hfx' hnd
          hmore) ?_
        rintro ⟨res, heap1, depths1, more1⟩ hpost
        cases res with
        | Err q =>
          have hpost' := searchPostAt_uniform hpost (hcharge.room _ le_rfl)
          obtain ⟨hx1, hw1, hcs1, hD1, hl1, σ, ms, -, -, -, hmiss, -⟩ := hpost
          have hl1 := LoopEnv.grow_ob_nil hOb hl1
          rw [loopK_eq hS hfx, hc, hm] at hmiss
          simp only [Std.uncurry_apply_pair, branch_err', bind_ok, from_residual_err', spec_ok]
          exact ⟨⟨hx1, hw1, by omega, fun _ => hcs1⟩, hD1, fun q' hq' => by
            cases hq'
            exact Or.inr (Or.inl ⟨⟨e, rfl⟩, hpost'⟩), fun res hres => (by cases hres),
            fun _ _ hd => (hd.2 hnt).1 ⟨e, rfl⟩ σ ((hmiss σ).mp List.mem_cons_self),
            fun res hres => (by cases hres)⟩
        | Ok g =>
          obtain ⟨hx1, hw1, hcs1, hD1, hl1, hmo, hnm, a, rs, any, hg, hex, hrd, -, hasz, -⟩ := hpost
          have hl1 := LoopEnv.grow_ob_nil hOb hl1
          have hnm0 := hnm
          rw [loopK_eq hS hfx, hc, hm] at hnm0
          simp only [Std.uncurry_apply_pair, branch_ok', bind_ok]
          have hK := loopKF_eq (L := Lm) hS
          simp only [hK, hc, hm, hfx, hlim] at hnm hex hrd hTot
          have hnm' := no_miss_of_missed hnm
          have hW := fun o => leaves_witOutF hEx map_notElement hTot hnm' o
          have hexW : Exact (Clo (Union (fun _ => False)
              (WitOut w Lm.R .pass ⟨Φ, .map l e⟩))) a :=
            exact_congr (clo_congr fun o => by
              rw [hW o, witOutF_nil]
              simp [RecordJoin.Union]) hex
          have hex2 := map_wit_exact (b := e) hA hnt hch hexW
          refine spec_bind (gathered_into_result_spec g) ?_
          rintro res ⟨hr1, hr2⟩
          rw [spec_ok]
          refine ⟨⟨hx1, hw1, by dsimp only; omega, fun _ => hcs1⟩, hD1, fun q hq => (by cases hq),
            fun res' hres' => ?_, fun q hq => (by cases hq), fun _ _ => ⟨hρl, fun _ =>
              ⟨fun _ => hnm0, fun hX => (listBody_not_map hX ⟨e, rfl⟩).elim⟩⟩⟩
          simp only [core.result.Result.Ok.injEq] at hres'
          subst hres'
          refine ⟨by rw [hmo], a, rs, by rw [hr1]; exact hg.1, by rw [hr2]; exact hg.2.1.1,
            hg.2.1.2.1, by omega, exact_congr (clo_congr fun o => by simp [RecordJoin.Union]) hex2,
            fun ρ => ?_⟩
          rw [hrd ρ, leaves_witReadF hEx map_notElement hTot hnm' ρ, witReadF_nil]
          exact map_wit_reads hA hnt hch ρ
      · -- the other operators: `over_list` over each list
        have hX0 := hX
        rcases hX0 with (rfl | ⟨d, rfl⟩ | ⟨ty, rfl⟩ | rfl) | rfl | rfl | rfl
        · obtain ⟨a', b', hnode⟩ : ∃ a b : Usize,
              ctx.program.exprs.nodes.val[place.expr.val]? = some (.Filter a b) := by
            cases hop with
            | filter h _ _ => exact ⟨_, _, by rw [hN]; exact h⟩
          rw [vec_index_ok _ _ _ hnode, bind_ok]
          simp only [bloop21_eq]
          exact body_rest_spec Lm val g0 hN hn hw hroom hD hE hrr hEx hsz hΦ hop hl hX hval hρl hA
            hnt hch (hpu hρl hnt) hg0 hEw hFz (hHb hX) hSz
        · obtain ⟨a', b', d', hnode⟩ : ∃ (a b : Usize) (d' : ir.syntax.Direction),
              ctx.program.exprs.nodes.val[place.expr.val]? = some (.Sort a b d') := by
            cases hop with
            | sort h _ _ => exact ⟨_, _, _, by rw [hN]; exact h⟩
          rw [vec_index_ok _ _ _ hnode, bind_ok]
          simp only [bloop22_eq]
          exact body_rest_spec Lm val g0 hN hn hw hroom hD hE hrr hEx hsz hΦ hop hl hX hval hρl hA
            hnt hch (hpu hρl hnt) hg0 hEw hFz (hHb hX) hSz
        · obtain ⟨a', b', t', hnode⟩ : ∃ (a b : Usize) (t' : ir.syntax.Elem),
              ctx.program.exprs.nodes.val[place.expr.val]? = some (.Sum a b t') := by
            cases hop with
            | sum h _ _ _ => exact ⟨_, _, _, by rw [hN]; exact h⟩
          rw [vec_index_ok _ _ _ hnode, bind_ok]
          simp only [bloop26_eq]
          exact body_rest_spec Lm val g0 hN hn hw hroom hD hE hrr hEx hsz hΦ hop hl hX hval hρl hA
            hnt hch (hpu hρl hnt) hg0 hEw hFz (hHb hX) hSz
        · obtain ⟨a', b', hnode⟩ : ∃ a b : Usize,
              ctx.program.exprs.nodes.val[place.expr.val]? = some (.Product a b) := by
            cases hop with
            | product h _ _ => exact ⟨_, _, by rw [hN]; exact h⟩
          rw [vec_index_ok _ _ _ hnode, bind_ok]
          simp only [bloop27_eq]
          exact body_rest_spec Lm val g0 hN hn hw hroom hD hE hrr hEx hsz hΦ hop hl hX hval hρl hA
            hnt hch (hpu hρl hnt) hg0 hEw hFz (hHb hX) hSz
        · obtain ⟨a', b', hnode⟩ : ∃ a b : Usize,
              ctx.program.exprs.nodes.val[place.expr.val]? = some (.Find a b) := by
            cases hop with
            | find h _ _ => exact ⟨_, _, by rw [hN]; exact h⟩
          rw [vec_index_ok _ _ _ hnode, bind_ok]
          simp only [bloop23_eq]
          exact body_rest_spec Lm val g0 hN hn hw hroom hD hE hrr hEx hsz hΦ hop hl hX hval hρl hA
            hnt hch (hpu hρl hnt) hg0 hEw hFz (hHb hX) hSz
        · obtain ⟨a', b', hnode⟩ : ∃ a b : Usize,
              ctx.program.exprs.nodes.val[place.expr.val]? = some (.Any a b) := by
            cases hop with
            | any h _ _ => exact ⟨_, _, by rw [hN]; exact h⟩
          rw [vec_index_ok _ _ _ hnode, bind_ok]
          simp only [bloop24_eq]
          exact body_rest_spec Lm val g0 hN hn hw hroom hD hE hrr hEx hsz hΦ hop hl hX hval hρl hA
            hnt hch (hpu hρl hnt) hg0 hEw hFz (hHb hX) hSz
        · obtain ⟨a', b', hnode⟩ : ∃ a b : Usize,
              ctx.program.exprs.nodes.val[place.expr.val]? = some (.All a b) := by
            cases hop with
            | all h _ _ => exact ⟨_, _, by rw [hN]; exact h⟩
          rw [vec_index_ok _ _ _ hnode, bind_ok]
          simp only [bloop25_eq]
          exact body_rest_spec Lm val g0 hN hn hw hroom hD hE hrr hEx hsz hΦ hop hl hX hval hρl hA
            hnt hch (hpu hρl hnt) hg0 hEw hFz (hHb hX) hSz

end

end Lemma.Link.QueryLists
