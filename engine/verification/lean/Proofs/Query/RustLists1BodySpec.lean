module
public import Proofs.Query.DirectOperators

public import Proofs.Query.RustLists1Over
public import Proofs.QueryFamily

/-! **`body_operator_spec`**, the whole `body_operator` of `astep/lists.rs` (`map`, `filter`, `sort`,
`find`, `any`, `all`, `sum`, `product`).

The list place not given is the error. A `Top` list place: nothing, as there is no run. Else at
`map` the search in the mode `Pass` (`map_searchAt`, `map_wit_exact`, `map_wit_reads`); at the
others the final violation and the read of the list when the list place may be a violation
(`noneOut_exact`), then `over_list` over each list of the rep (`over_lists_spec`): a place that is
not `Top` has at most one outcome (`pinned`) and the ids of a rep are distinct values
(`repLists_nodup`), so the lists are none or one (`pinned_lists`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

/-- The ids of the lists of a rep are distinct, and stand for values one to one: the lists of the
rep differ. -/
theorem repLists_nodup {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {r : eval.query.table.Rep} {A : ARep} (h : RepRep nodes heap r A) :
    (repLists A).Nodup := by
  rcases A with p | r' | ⟨f, p⟩
  · simp [repLists,Lemma.Ir.Record.listsOf]
  · simp [repLists,Lemma.Ir.Record.listsOf]
  · cases r with
    | Plain f' p' =>
      obtain ⟨-, ⟨ls, hls, hlf⟩, -⟩ := h
      have := nodup_of_forall₂ (f := id) (g := id)
        (R := fun (v : Value) (i : Nat) => ValueRep nodes heap i v)
        (fun a a' b b' h1 h2 he => by
          subst he
          exact valueRep_inj hw _ _ _ h1 h2) hlf.flip (by simpa using hls.2.1)
      simpa [repLists,Lemma.Ir.Record.listsOf] using this
    | Top _ => exact h.elim
    | Single _ => exact h.elim

/-- What a rule gives when no place is missing: the rep is exact for the closure of the outcomes of
the abstract step, the reads (each once) are its reads. -/
def StepOk (nodes : List ir.program.Node) (w : Late.World) (π : Place)
    (heap' : eval.heap.Heap) (res : eval.query.astep.AResult) : Prop :=
  ∃ sv rds, RepRep nodes heap' res.rep sv ∧ List.Forall₂ (PlaceRep nodes heap') res.reads.val rds ∧
    rds.Nodup ∧ Exact (Clo (StepOut w π)) sv ∧
    ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, Late.AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs

variable {w : Late.World} {A : Annotations} {look : eval.query.astep.Look} {place : eval.outcome.Place}
  {lI : Usize} {heap : eval.heap.Heap} {gv : List Place} {R : Place → ARec}
  {more : alloc.vec.Vec eval.outcome.Place} {Φ : Ir.Frame} {x l e : Expr}

/-- **The search of `map`**: the mode `Pass`, nothing fixed. -/
theorem map_searchAt (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, .map l e⟩) :
    SearchAt w A look heap gv R place ⟨Φ, .map l e⟩ .Pass [] [] where
  toRepsAt := P
  toPlaceAt := Q
  fam := Or.inl (Or.inr ⟨l, e, rfl⟩)
  step := searchStep_pass
  keyed := fun _ h => by rcases h with h | h <;> cases h
  fix := fixOk_nil _ _ _ _
  fixRep := .nil
  fixLen := Nat.zero_le _
  known := fun l' fb rv h => by cases h
  values := fun h => by cases h

/-- At `map`, no place is read after another. -/
theorem map_prefix_val {c : Ctx} {M : Memo} {Φ : Ir.Frame} {l b : Expr}
    {rs : List Place} {o : Outcome} (hs : Lemma.Ir.Step c M ⟨Φ, .map l b⟩ rs o) {k : Nat} {q : Place}
    (hq : rs[k]? = some q) : ∀ j < k, ∀ r, rs[j]? = some r → ∃ v, M r = some (.val v) := by
  intro j hj
  have hkl : k < rs.length := (List.getElem?_eq_some_iff.mp hq).1
  have h1 : rs.length = 1 := by cases hs <;> rfl
  omega

/-- The post of `body_operator`. -/
def BodyPost (nodes : List ir.program.Node) (w : Late.World) (A : Annotations) (heap : eval.heap.Heap)
    (gv : List Place) (π : Place) (more : alloc.vec.Vec eval.outcome.Place)
    (r : core.result.Result eval.query.astep.AResult eval.query.table.Halt × eval.heap.Heap ×
      alloc.vec.Vec eval.outcome.Place) : Prop :=
  Kept nodes heap r.2.1 ∧ (∀ e, r.1 = .Err e → AskErr nodes w A gv π r.2.1 more r.2.2 e) ∧
  (∀ res, r.1 = .Ok res → r.2.2.val = more.val ∧ StepOk nodes w π r.2.1 res)


def BatchReady (nodes : List ir.program.Node) (w : Late.World) (heap : eval.heap.Heap)
    (ρ : Place) (g1 : eval.query.astep.Gathered) : Prop :=
  ∃ C1 rs1 any1, GatheredRep nodes heap g1 C1 rs1 any1 ∧
      Exact (Clo (Union (fun _ => False) (NoneOut w ρ))) C1 ∧ C1.size = 0 ∧ rs1.Nodup ∧
      rs1.length ≤ 1 ∧ ∀ π, π ∈ rs1 ↔ (∃ o, NoneOut w ρ o) ∧ π = ρ

def BatchPost (nodes : List ir.program.Node) (w : Late.World) (A : Annotations)
    (heap : eval.heap.Heap) (gv : List Place) (π : Place)
    (more : alloc.vec.Vec eval.outcome.Place) (r : ORes) : Prop :=
  Kept nodes heap r.2.1 ∧
    (∀ e, r.1 = .Err e → AskErr nodes w A gv π r.2.1 more r.2.2.2 e) ∧
    (∀ u, r.1 = .Ok u → r.2.2.2.val = more.val ∧ ∃ sv rds,
      GatheredRep nodes r.2.1 r.2.2.1 sv rds r.2.2.1.any ∧ rds.Nodup ∧
      Exact (Clo (StepOut w π)) sv ∧
      ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, Late.AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs)

/-- The non-top list is pinned. It either contributes only the initial reads,
    or supplies one list to a row operator with no earlier reads. -/
theorem batch_cases (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (val : eval.query.table.Rep) (g1 : eval.query.astep.Gathered)
    (hl : ExprRep look.ctx.program.exprs.nodes.val lI.val l) (hX : ListBody x l e)
    (hval : RepRep look.ctx.program.exprs.nodes.val heap val (R ⟨Φ, l⟩).rep)
    (hρl : (⟨Φ, l⟩ : Place) ∈ gv)
    (hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hpu : ∀ o o', Late.MayOut w ⟨Φ, l⟩ o → Late.MayOut w ⟨Φ, l⟩ o' → o = o')
    (init : BatchReady look.ctx.program.exprs.nodes.val w heap ⟨Φ,l⟩ g1)
    {vs : Slice Usize} (hv : eval.query.table.Rep.lists val = ok vs) :
    (vs.val = [] ∧ BatchPost look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ,x⟩ more
      (.Ok (),heap,g1,more)) ∨
    ∃ vI, vs.val = [vI] ∧ (heap.cells.val.length ≤ heapRoom →
      ∃ v ts C1 any1,
        ListAt w A ⟨look.ctx,look,place,{place with expr := lI}⟩ heap gv R Φ x l vI v ts ∧
        GatheredRep look.ctx.program.exprs.nodes.val heap g1 C1 [] any1 ∧
        Exact (Clo (Union (fun _ => False) (NoneOut w ⟨Φ,l⟩))) C1 ∧ C1.size = 0 ∧
        ∀ r, OverPost look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ,x⟩ []
          (Union (fun _ => False) (NoneOut w ⟨Φ,l⟩)) more r →
          BatchPost look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ,x⟩ more r) := by
  classical
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hw : WfHeap nodes heap := P.env.wf.2.2.1
  have hcs : CellsSmall heap := P.env.small
  have hA := P.recs _ hρl
  have hrho : PlaceRep nodes heap { place with expr := lI } ⟨Φ, l⟩ := ⟨Q.rep.1, hl⟩
  have hb := listBody_bodyOp hX
  obtain ⟨C1,rs1,any1,hg1,hC1,hC1s,hnd1,hl1,hrs1⟩ := init
  have hlv := (post_spec (lists_of_spec (nodes := nodes) (heap := heap) hval)).out hv
  rcases pinned_lists hA hnt hpu (repLists_nodup hw hval) with
    hnil | ⟨v, ts, hv1, hts, hpin, hnone⟩
  · -- no list
    unfold repLists at hnil
    rw [hnil] at hlv
    obtain ⟨hO, hRd⟩ := body_noList hb hA hnt hnil hch
    have he : g1.any = any1 := hg1.2.2
    subst he
    refine Or.inl ⟨List.forall₂_nil_right_iff.mp hlv, Kept.refl hw hcs,
      fun e he => (by cases he), fun _ _ => ⟨rfl, C1, rs1, hg1, hnd1,
        exact_congr (clo_congr fun o => ?_) hC1, fun ρ => ?_⟩⟩
    · rw [hO o]
      simp [RecordJoin.Union]
    · rw [hrs1 ρ, hRd ρ]
  · -- one list
    change List.Forall₂ _ _ (repLists _) at hlv
    rw [hv1] at hlv
    obtain ⟨vI, u', hx, hnil', hlv'⟩ := List.forall₂_cons_right_iff.mp hlv
    rw [List.forall₂_nil_right_iff.mp hnil'] at hlv'
    have hrs0 : rs1 = [] := by
      rcases rs1 with _ | ⟨ρ, rs⟩
      · rfl
      · obtain ⟨⟨o, ho⟩, -⟩ := (hrs1 ρ).mp List.mem_cons_self
        exact (hnone o ho).elim
    subst hrs0
    refine Or.inr ⟨vI, hlv', fun hc8 => ?_⟩
    have hroom : ListRoom heap := ⟨hc8, hcs⟩
    have LA : ListAt w A ⟨look.ctx, look, place, { place with expr := lI }⟩ heap gv R Φ x l vI v
        ts :=
      ⟨P, rfl, Q, hroom, hrho, hρl, list_witness_values w.ctx ⟨Φ, l⟩
        (by rw [hv1]; exact List.mem_singleton_self v), hx, hts, hpin, hch⟩
    refine ⟨v,ts,C1,any1,LA,hg1,hC1,hC1s,?_⟩
    rintro r ⟨hK, herr, hok⟩
    refine ⟨hK, herr, fun u hu => ?_⟩
    obtain ⟨hmo, C, rs', hgC, hC, hnd, hrs'⟩ := hok u hu
    refine ⟨hmo, C, rs', hgC, hnd List.nodup_nil, exact_congr (clo_congr fun o => ?_) hC,
      fun ρ => ?_⟩
    · simp only [RecordJoin.Union, false_or]
      exact ⟨fun h => h.elim (fun h' => (hnone o h').elim) id, Or.inr⟩
    · rw [hrs']
      simp

/-- The possible violation of the list itself is recorded before any row. -/
theorem batch_ready (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (g : eval.query.astep.Gathered)
    (hl : ExprRep look.ctx.program.exprs.nodes.val lI.val l)
    (hρl : (⟨Φ, l⟩ : Place) ∈ gv)
    (hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩)
    (hpu : ∀ o o', Late.MayOut w ⟨Φ, l⟩ o → Late.MayOut w ⟨Φ, l⟩ o' → o = o')
    (hg : GatheredRep look.ctx.program.exprs.nodes.val heap g ARep.empty [] false) :
    (if (R ⟨Φ,l⟩).rep.mayViolation then do
      let r ← directFinal
      let merged ← directJoinRep g r
      directRead merged {place with expr := lI}
    else ok g) ⦃ BatchReady look.ctx.program.exprs.nodes.val w heap ⟨Φ,l⟩ ⦄ := by
  classical
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hn : WfExprs nodes := P.env.wf.1.1
  have hw : WfHeap nodes heap := P.env.wf.2.2.1
  have hA := P.recs _ hρl
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hrho : PlaceRep nodes heap { place with expr := lI } ⟨Φ, l⟩ := ⟨Q.rep.1, hl⟩
  cases hmv : (R ⟨Φ, l⟩).rep.mayViolation with
  | true =>
    have hs := (mayViolation_iff hA hnt).mp hmv
    simp only [↓reduceIte]
    refine spec_bind (final_rep_spec nodes heap) ?_
    intro r1 hr1
    have h0 : (ARep.plain true AParts.empty).size = 0 := rfl
    refine spec_bind (gathered_join_rep_spec hw hg hr1 (by rw [aRep_empty_size0, h0]; omega)
      exact_empty (noneOut_exact hnt hpu hs)) ?_
    rintro g2 ⟨C, hgC, hC, hCs⟩
    refine spec_mono (gathered_read_spec hn hw hgC hrho (by simp; omega)) ?_
    rintro g3 ⟨hg3, -⟩
    simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at hg3
    refine ⟨C, _, true, hg3, hC, by rw [aRep_empty_size0, h0] at hCs; omega,
      List.nodup_singleton _, by simp, fun ρ => ?_⟩
    simp only [List.mem_singleton]
    exact ⟨fun h => ⟨hs, h⟩, fun h => h.2⟩
  | false =>
    have hne : ∀ o, ¬ NoneOut w ⟨Φ, l⟩ o := fun o ho => by
      have := (mayViolation_iff hA hnt).mpr ⟨o, ho⟩
      rw [hmv] at this
      cases this
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨ARep.empty, [], false, hg, exact_congr (clo_congr fun o =>
      ⟨False.elim, fun h => h.elim id (hne o)⟩) exact_empty, aRep_empty_size0, List.nodup_nil,
      by simp, fun ρ => ?_⟩
    simp only [List.not_mem_nil, false_iff, not_and]
    exact fun ⟨o, ho⟩ => (hne o ho).elim

theorem batch_success {g : eval.query.astep.Gathered} {dst : eval.heap.Heap}
    {out : alloc.vec.Vec eval.outcome.Place} {π : Place} {nodes : List ir.program.Node}
    (post : BatchPost nodes w A heap gv π more (.Ok (),dst,g,out)) :
    g.into_result ⦃ res => BodyPost nodes w A heap gv π more (.Ok res,dst,out) ⦄ := by
  obtain ⟨hK,_,hok⟩ := post
  obtain ⟨hmo, sv, rds, hgr, hnd, hC, hrd⟩ := hok () rfl
  refine spec_mono (gathered_into_result_spec g) ?_
  rintro res ⟨hr1, hr2⟩
  dsimp only at hgr hmo ⊢
  refine ⟨hK, fun e'' he => (by cases he), fun res' hres' => ?_⟩
  simp only [core.result.Result.Ok.injEq] at hres'
  subst hres'
  exact ⟨hmo, sv, rds, by rw [hr1]; exact hgr.1, by rw [hr2]; exact hgr.2.1.1, hnd, hC, hrd⟩

theorem map_batch (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ,.map l e⟩)
    (hρl : (⟨Φ,l⟩ : Place) ∈ gv)
    (hnt : ¬ Late.MayBePresent w ⟨Φ,l⟩) (hch : ¬ w.Changes ⟨Φ,l⟩)
    {r : core.result.Result eval.query.astep.Gathered eval.query.table.Halt}
    {dst : eval.heap.Heap} {out : alloc.vec.Vec eval.outcome.Place}
    (hpost : SearchPost (map_searchAt P Q).loop more (r,dst,out)) :
    match r with
    | .Err err => BodyPost look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ,.map l e⟩ more
        (.Err err,dst,out)
    | .Ok g => BatchPost look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ,.map l e⟩ more
        (.Ok (),dst,g,out) := by
  have Sr := map_searchAt P Q
  have hA := P.recs _ hρl
  cases r with
  | Err err =>
    obtain ⟨hk, hask⟩ := Sr.askErr_values (fun hs hq => map_prefix_val hs hq)
      (fun _ _ _ => throughOk_of_not_cut (fun y hy h => by
        obtain rfl : l = y := by simp_all [Expr.through?, Expr.bodyOp?]
        exact hch h.2) (fun y b hb => by cases hb; exact hch) _) hpost
    exact ⟨hk, fun e'' he => by cases he; exact hask, fun res hres => by cases hres⟩
  | Ok g =>
    obtain ⟨hK, rfl, ⟨-, a, rs, hg, hex, hrd, -⟩, -⟩ := Sr.ok hpost
    have hexW : Exact (Clo (Union (fun _ => False)
        (WitOut w R .pass ⟨Φ, .map l e⟩))) a :=
      exact_congr (clo_congr fun o => by
        rw [show modeOf' eval.query.astep.Mode.Pass = .pass from rfl, witOutF_nil]
        simp [RecordJoin.Union]) hex
    have hex2 := map_wit_exact (b := e) hA hnt hch hexW
    refine ⟨hK,fun _ e => (by cases e),fun _ _ => ?_⟩
    exact ⟨rfl,a,rs,⟨hg.1,hg.2.1,rfl⟩,hg.2.1.2.1,
      exact_congr (clo_congr fun o => by simp [RecordJoin.Union]) hex2,
      fun ρ => (hrd ρ).trans ((witReadF_nil ρ).trans (map_wit_reads hA hnt hch ρ))⟩

/-- The arm of `body_operator` at a list operator with a body but `map`, over a list place that
is not `Top`: the final violation and the read of the list when the list place may be a violation,
then `over_list` over each list of the rep. -/
theorem body_rest_spec (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (val : eval.query.table.Rep) (g : eval.query.astep.Gathered)
    (hl : ExprRep look.ctx.program.exprs.nodes.val lI.val l) (hX : ListBody x l e)
    (hval : RepRep look.ctx.program.exprs.nodes.val heap val (R ⟨Φ, l⟩).rep)
    (hρl : (⟨Φ, l⟩ : Place) ∈ gv)
    (hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hpu : ∀ o o', Late.MayOut w ⟨Φ, l⟩ o → Late.MayOut w ⟨Φ, l⟩ o' → o = o')
    (hg : GatheredRep look.ctx.program.exprs.nodes.val heap g ARep.empty [] false)
    (hmore : more.val.length ≤ heapRoom) :
    (do
      let b1 ← eval.query.decide.may_violation val
      let g1 ←
        if b1
        then
          do
          let r1 ← Lemma.Link.QueryLists.directFinal
          let g2 ← Lemma.Link.QueryLists.directJoinRep g r1
          Lemma.Link.QueryLists.directRead g2 { place with expr := lI }
        else ok g
      let s ← eval.query.table.Rep.lists val
      let (r1, heap1, g2, more1) ←
        Lemma.Size.directBatch heap
          { ctx := look.ctx, look, place, rho := { place with expr := lI } } s g1 more
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let a ← eval.query.astep.Gathered.into_result g2
        ok (core.result.Result.Ok a, heap1, more1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.astep.AResult (core.convert.FromSame
            eval.query.table.Halt) residual
        ok (r2, heap1, more1)) ⦃ r =>
      BodyPost look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, x⟩ more r ⦄ := by
  classical
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hw : WfHeap nodes heap := P.env.wf.2.2.1
  have hcs : CellsSmall heap := P.env.small
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  refine spec_bind (may_violation_spec hval) ?_
  intro b1 hb1
  subst hb1
  refine spec_bind (batch_ready P Q g hl hρl hnt hpu hg) ?_
  intro g1 init
  obtain ⟨lists, hls, hlv⟩ := spec_imp_exists (lists_of_spec (nodes := nodes) (heap := heap) hval)
  rw [hls, bind_ok]
  refine spec_bind (over_lists_spec (Q := BatchPost nodes w A heap gv ⟨Φ,x⟩ more)
    heap _ _ g1 more (fun _ => ⟨Kept.refl hw hcs, fun e he => (by cases he; rfl), fun u hu => (by cases hu)⟩)
    ?_) ?_
  · rcases batch_cases (more := more) P Q val g1 hl hX hval hρl hnt hch hpu init hls with
      zero | ⟨vI,one,run⟩
    · exact .inl zero
    refine .inr ⟨vI,one,fun cap _ => ?_⟩
    obtain ⟨v,ts,C1,any1,LA,rep,exactC,small,finish⟩ := run cap
    have := LA.room.asList_len LA.val LA.elems
    exact spec_mono (over_list_spec LA hX rep exactC (by omega) (by simp; omega)
      (by rw [small]; omega)) finish
  · rintro ⟨r1, heap1, g2, more1⟩ done
    simp only [Std.uncurry_apply_pair]
    cases r1 with
    | Err e' =>
      obtain ⟨hK,herr,_⟩ := done
      simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
      exact ⟨hK, fun e'' he => by cases he; exact herr e' rfl, fun res hres => by cases hres⟩
    | Ok u =>
      cases u
      simp only [QueryWorld.branch_ok', bind_ok]
      exact spec_bind (batch_success done) fun _ ok => (spec_ok _).mpr ok

theorem batch_top (F : FamWorld w A) (P : RepsAt w A look heap gv R)
    (hb : x.bodyOp? = some (l,e)) (hρl : (⟨Φ,l⟩ : Place) ∈ gv)
    (hm : Late.MayBePresent w ⟨Φ,l⟩) {g0 : eval.query.astep.Gathered}
    (hg0 : GatheredRep look.ctx.program.exprs.nodes.val heap g0 ARep.empty [] false) :
    g0.into_result ⦃ res => BodyPost look.ctx.program.exprs.nodes.val w A heap gv
      ⟨Φ,x⟩ more (.Ok res,heap,more) ⦄ := by
  have hw := P.env.wf.2.2.1
  have hcs := P.env.small
  have hgl := P.goods _ hρl
  have hno := ((family_unobserved F).blocked _ _ _ _ hb hgl hm).2
  refine spec_mono (gathered_into_result_spec g0) ?_
  rintro res ⟨hr1, hr2⟩
  refine ⟨Kept.refl hw hcs, fun q hq => (by cases hq), fun res' hres' => ?_⟩
  simp only [core.result.Result.Ok.injEq] at hres'
  subst hres'
  exact ⟨rfl, ARep.empty, [], by rw [hr1]; exact hg0.1, by rw [hr2]; exact hg0.2.1.1,
    List.nodup_nil,
    exact_congr (clo_congr fun o => ⟨False.elim, fun ⟨M, rs, h, _⟩ => hno M rs o h⟩) exact_empty,
    fun ρ => ⟨fun h => (by cases h), fun ⟨M, rs, o, h, _⟩ => (hno M rs o h).elim⟩⟩

/-- **`body_operator`** of `astep/lists.rs`: a list operator with a body (`x.bodyOp? = some (l, e)`)
at `place`, its list at the node `lI`. -/
theorem body_operator_spec (F : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hl : ExprRep look.ctx.program.exprs.nodes.val lI.val l) (hb : x.bodyOp? = some (l, e))
    (hmore : more.val.length ≤ heapRoom) :
    Lemma.Link.QueryLists.directBody look.ctx heap look place lI more ⦃ r =>
      BodyPost look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, x⟩ more r ⦄ := by
  classical
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  have hn : WfExprs nodes := P.env.wf.1.1
  have hw : WfHeap nodes heap := P.env.wf.2.2.1
  have hcs : CellsSmall heap := P.env.small
  have hrho : PlaceRep nodes heap { place with expr := lI } ⟨Φ, l⟩ := ⟨Q.rep.1, hl⟩
  rw [Lemma.Size.body_dispatch]
  obtain ⟨r0, hr0, herr0, hok0⟩ := spec_imp_exists (rep_of_spec hn hw P.reps hrho)
  rw [hr0, bind_ok]
  cases r0 with
  | Err q =>
    obtain ⟨rfl, hq⟩ := (herr0 q).mp rfl
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
    refine ⟨Kept.refl hw hcs, fun e' he => ?_, fun res hres => by cases hres⟩
    cases he
    exact askErr_one hrho ⟨hq, wanted_list F Q.good (bodyOp_listOf hb)⟩
  | Ok val =>
    obtain ⟨hρl, hval⟩ := hok0 val rfl
    have hA := P.recs _ hρl
    have hgl := P.goods _ hρl
    simp only [QueryWorld.branch_ok', bind_ok]
    obtain ⟨g0, hg0e, hg0⟩ := spec_imp_exists (gathered_new_spec nodes heap)
    rw [hg0e, bind_ok]
    obtain ⟨t, hte, ht⟩ := spec_imp_exists (rep_is_top_spec hval)
    rw [hte, bind_ok]
    cases t with
    | true =>
      obtain ⟨p, hp⟩ := ht.mp rfl
      have hm : Late.MayBePresent w ⟨Φ, l⟩ := hA.top.mp ⟨p, hp⟩
      simp only [↓reduceIte]
      exact spec_bind (batch_top (more := more) F P hb hρl hm hg0) fun _ ok => (spec_ok _).mpr ok
    | false =>
      have hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩ := fun hm => by
        obtain ⟨p, hp⟩ := hA.top.mpr hm
        have := ht.mpr ⟨p, hp⟩
        cases this
      have hch : ¬ w.Changes ⟨Φ, l⟩ := fun hc => hnt (F.changes _ hc)
      have hpu : ∀ o o', Late.MayOut w ⟨Φ, l⟩ o → Late.MayOut w ⟨Φ, l⟩ o' → o = o' :=
        fun _ _ => pinned F hgl hnt
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hop := Q.rep.2
      rcases bodyOp_cases hb with rfl | hX
      · -- `map`: the search in the mode `Pass`
        obtain ⟨a', b', hnode⟩ : ∃ a b : Usize, nodes[place.expr.val]? = some (.Map a b) := by
          cases hop with
          | map h _ _ => exact ⟨_, _, h⟩
        rw [HeapSpec.vec_index_ok hnode, bind_ok]
        simp only [eval.query.astep.lists.is_map, ↓reduceIte, lift, bind_ok]
        have Sr := map_searchAt P Q
        refine spec_bind (Sr.search _ rfl more hmore) ?_
        rintro ⟨res, heap1, more1⟩ hpost
        have finish := map_batch P Q hρl hnt hch hpost
        cases res with
        | Err err =>
          simp only [Std.uncurry_apply_pair, QueryWorld.branch_err', bind_ok,
            QueryWorld.from_residual_err', spec_ok]
          exact finish
        | Ok g =>
          simp only [Std.uncurry_apply_pair, QueryWorld.branch_ok', bind_ok]
          exact spec_bind (batch_success finish) fun _ ok => (spec_ok _).mpr ok
      · -- the other operators: `over_list` over each list
        have main := body_rest_spec P Q val g0 hl hX hval hρl hnt hch hpu hg0 hmore
        have hX0 := hX
        rcases hX0 with (rfl | ⟨d, rfl⟩ | ⟨ty, rfl⟩ | rfl) | rfl | rfl | rfl <;>
          cases hop <;> rename_i h _ _ <;>
          rw [HeapSpec.vec_index_ok (by first | exact h | assumption), bind_ok] <;>
          simp only [eval.query.astep.lists.is_map, bind_ok, Bool.false_eq_true, ↓reduceIte] <;> exact main

end Lemma.Link.QueryLists
