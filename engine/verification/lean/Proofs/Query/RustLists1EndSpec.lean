module
public import Proofs.Query.DirectOperators

public import Proofs.Query.RustLists1EndSets
public import Proofs.Query.RustSearchMiss

/-! **`end_spec`**, the whole `end` of `astep/lists.rs` (`first` and `last`).

The list place not given is the error. Else the search in the mode `Pass` (`end_searchAt`); then the
loop over the lists of the rep of the list place (`ends_of_spec`). Every place that an error reports
is asked for (`AskErr`). When no place is missing: over a list place that is not `Top` the rep is
exact for the closure of the outcomes of the abstract step and the reads are its reads (`end_exact`,
`end_reads`); over a `Top` list place the rep is exact for the closure of its outcomes with a
`present` source and the list alone is read (`end_top_exact`, `end_top_reads`; the other outcomes are
`PickOut`, `end_top_pick`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.Rank

theorem repLists_listLike {w : Late.World} {ρ : Place} {a : ARec} (hA : Late.ARec.Rep w ρ a) :
    ∀ v ∈ repLists a.rep, v.IsListLike := by
  intro v hv
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · rw [hr] at hv; simp [repLists,Lemma.Ir.Record.listsOf] at hv
  · rw [hr] at hv; simp [repLists,Lemma.Ir.Record.listsOf] at hv
  · rw [hr] at hv
    exact hA.listsLike v (by rw [hr]; exact hv)

theorem repLists_top {w : Late.World} {ρ : Place} {a : ARec} (hA : Late.ARec.Rep w ρ a)
    (hm : Late.MayBePresent w ρ) : repLists a.rep = [] := by
  obtain ⟨p, hp⟩ := hA.top.mpr hm
  rw [hp]
  rfl

/-- The flag `first` of `end`: the node of the place is `First`. -/
theorem end_first_node {nodes : List ir.program.Node} {i : Nat} {first : Bool} {l : Expr}
    (h : ExprRep nodes i (endX first l)) :
    ∃ a : Usize, nodes[i]? = some (if first then .First a else .Last a) := by
  cases first
  · change ExprRep nodes i (.last l) at h
    cases h with
    | last h _ => exact ⟨_, h⟩
  · change ExprRep nodes i (.first l) at h
    cases h with
    | first h _ => exact ⟨_, h⟩

/-- What `end` gives when no place is missing. -/
abbrev EndOk (nodes : List ir.program.Node) (w : Late.World) (Φ : Ir.Frame)
    (l : Expr) (first : Bool) (heap' : eval.heap.Heap) (res : eval.query.astep.AResult) : Prop :=
  ∃ sv rds, RepRep nodes heap' res.rep sv ∧
    List.Forall₂ (PlaceRep nodes heap') res.reads.val rds ∧ rds.Nodup ∧
    (¬ Late.MayBePresent w ⟨Φ, l⟩ → Exact (Clo (StepOut w ⟨Φ, endX first l⟩)) sv ∧
      ∀ ρ, ρ ∈ rds ↔ ∃ M rs o, Late.AStep w M ⟨Φ, endX first l⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
    (Late.MayBePresent w ⟨Φ, l⟩ →
      Exact (Clo (fun o => StepOut w ⟨Φ, endX first l⟩ o ∧ o.HasPresent)) sv ∧
      ∀ ρ, ρ ∈ rds ↔ ρ = ⟨Φ, l⟩)

variable {w : Late.World} {A : Annotations} {look : eval.query.astep.Look} {heap : eval.heap.Heap}
  {gv : List Place} {R : Place → ARec} {place : eval.outcome.Place} {Φ : Ir.Frame} {l : Expr}
  {first : Bool}

/-- **The search of `first` and `last`**: the mode `Pass`, nothing fixed. -/
theorem end_searchAt (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, endX first l⟩) :
    SearchAt w A look heap gv R place ⟨Φ, endX first l⟩ .Pass [] [] where
  toRepsAt := P
  toPlaceAt := Q
  fam := by
    cases first
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))
  step := searchStep_pass
  keyed := fun _ h => by cases first <;> rcases h with h | h <;> cases h
  fix := fixOk_nil _ _ _ _
  fixRep := .nil
  fixLen := Nat.zero_le _
  known := fun l' fb rv h => by cases first <;> cases h
  values := fun h => by cases h

/-- The list place of a list operator is below it: the rule reads it first. -/
theorem below_list (F : FamWorld w A) {x : Expr} (hg : Late.GoodP w A ⟨Φ, x⟩) (hx : listOf? x = some l) :
    Below w A ⟨Φ, x⟩ ⟨Φ, l⟩ :=
  below_of_errRead F hg (errRead_head (ps := [])
    (step_none (M := fun _ => some (finalWitness w.ctx ⟨Φ, l⟩)) hx rfl
      (finalWitness_noValue w.ctx ⟨Φ, l⟩)) rfl
      ⟨fun y hy _ => Or.inl (by cases x <;> simp_all [Expr.through?, Expr.bodyOp?, listOf?]),
        fun y b hb _ => by cases x <;> simp_all [Expr.bodyOp?, listOf?]⟩)

theorem wanted_list (F : FamWorld w A) {x : Expr} (hg : Late.GoodP w A ⟨Φ, x⟩) (hx : listOf? x = some l) :
    Wanted w A ⟨Φ, x⟩ ⟨Φ, l⟩ :=
  ⟨below_list F hg hx, .read (k := 0) (step_none (M := fun _ => some (finalWitness w.ctx ⟨Φ, l⟩)) hx rfl
    (finalWitness_noValue w.ctx ⟨Φ, l⟩)) rfl fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem endT_mem {v : Value} {ts : List Thunk} {t : Thunk} (hv : v.asList? = some ts)
    (h : endT first v = some t) : t ∈ ts := by
  simp only [endT, hv, Option.bind_some] at h
  split at h
  · exact List.mem_of_head? h
  · exact List.mem_of_getLast? h

/-- **`end`** of `astep/lists.rs`. -/
theorem end_with_storage {M : Type} {buffer : eval.query.astep.SearchBuffer M}
    {step : eval.query.astep.SearchStep M} {rows : eval.cells.RowBuffer M}
    {active : M → Prop} {denied : eval.storage.Stop → Prop} {state : M} (start : active state)
    {fits : eval.heap.Heap → eval.query.astep.Gathered → Prop}
    (F : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, endX first l⟩) {lI : Usize}
    (hl : ExprRep look.ctx.program.exprs.nodes.val lI.val l)
    {more : alloc.vec.Vec eval.outcome.Place}
    (search : eval.query.astep.try_search buffer step heap look place .Pass
      (Array.to_slice (Std.Array.empty eval.outcome.Entry)) more state ⦃ r =>
        (active r.2.2.2 ∧
          directSearch heap look place .Pass (Array.to_slice (Std.Array.empty eval.outcome.Entry)) more =
            ok (r.1,r.2.1,r.2.2.1) ∧ (∀ g, r.1 = .Ok g → fits r.2.1 g) ∧
          SearchPost (end_searchAt P Q).loop more (r.1,r.2.1,r.2.2.1)) ∨
        ∃ reason, r.1 = .Err (.Stop reason) ∧ denied reason ⦄)
    (ends : ∀ {heap1 g state1 lists a rs},
      active state1 → fits heap1 g → (⟨Φ,l⟩ : Place) ∈ gv → Kept look.ctx.program.exprs.nodes.val heap heap1 →
      List.Forall₂ (fun (i : Usize) x => ValueRep look.ctx.program.exprs.nodes.val heap1 i.val x)
        (Slice.val lists) (repLists (R ⟨Φ,l⟩).rep) →
      (∀ v ∈ repLists (R ⟨Φ,l⟩).rep, v.IsListLike) →
      GatheredRep look.ctx.program.exprs.nodes.val heap1 g a rs g.any →
      Exact (Clo (WitOut w R .pass ⟨Φ,endX first l⟩)) a →
      eval.query.astep.lists.ends_of rows buffer.tableIndexBufferInst buffer.plantypingSlotSelfPlaceInst
        heap1 ⟨look.ctx,look,place,{ place with expr := lI }⟩ lists first g state1 ⦃ r =>
          (active r.2.2.2 ∧
            eval.query.astep.lists.ends_of Lemma.Link.Lists.directRows directIds
              (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
              heap1 ⟨look.ctx,look,place,{ place with expr := lI }⟩ lists first g () =
                ok (r.1,r.2.1,r.2.2.1,()) ∧ EndsPost look.ctx.program.exprs.nodes.val heap1 w gv R ⟨Φ,l⟩ first
            (repLists (R ⟨Φ,l⟩).rep) rs (WitOut w R .pass ⟨Φ,endX first l⟩) (r.1,r.2.1,r.2.2.1)) ∨
          ∃ reason, r.1 = .Err (.Stop reason) ∧ denied reason ⦄) :
    eval.query.astep.lists.try_end buffer step rows look.ctx heap look place lI more state ⦃ r =>
      (active r.2.2.2 ∧ directEnd look.ctx heap look place lI more = ok (r.1,r.2.1,r.2.2.1) ∧
      Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧
      (∀ e, r.1 = .Err e → AskErr look.ctx.program.exprs.nodes.val w A gv ⟨Φ, endX first l⟩ r.2.1
        more r.2.2.1 e) ∧
      (∀ res, r.1 = .Ok res → r.2.2.1.val = more.val ∧
        EndOk look.ctx.program.exprs.nodes.val w Φ l first r.2.1 res)) ∨
      ∃ reason, r.1 = .Err (.Stop reason) ∧ denied reason ⦄ := by
  classical
  set nodes := look.ctx.program.exprs.nodes.val with hnodes
  set vs := repLists (R ⟨Φ, l⟩).rep with hvs
  set π : Place := ⟨Φ, endX first l⟩ with hπ
  have hn : WfExprs nodes := P.env.wf.1.1
  have hw : WfHeap nodes heap := P.env.wf.2.2.1
  have hcs : CellsSmall heap := P.env.small
  have hA := P.recs
  have hrr := P.reps
  have hrho : PlaceRep nodes heap { place with expr := lI } ⟨Φ, l⟩ := ⟨Q.rep.1, hl⟩
  have hpk : endX first l = .first l ∨ endX first l = .last l ∨
      (∃ cnd, endX first l = .find l cnd) ∨ endX first l = .unique l ∨
      endX first l = .index l := by cases first <;> simp [endX]
  generalize entry : directEnd look.ctx heap look place lI more = direct
  unfold directEnd eval.query.astep.lists.try_end at entry
  unfold eval.query.astep.lists.try_end
  obtain ⟨r0, hr0, herr0, hok0⟩ := spec_imp_exists (rep_of_spec hn hw hrr hrho)
  simp only [hr0, bind_ok] at entry ⊢
  cases r0 with
  | Err q =>
    obtain ⟨rfl, hq⟩ := (herr0 q).mp rfl
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',uncurry] at entry
    refine Or.inl ⟨start,entry.symm,Kept.refl hw hcs, fun e he => ?_, fun res hres => by cases hres⟩
    cases he
    refine askErr_one hrho ⟨hq, ?_⟩
    exact wanted_list F Q.good (endX_listOf first l)
  | Ok val =>
    obtain ⟨hρl, hval⟩ := hok0 val rfl
    have hAl := hA _ hρl
    simp only [QueryWorld.branch_ok', bind_ok]
    obtain ⟨a, hnode⟩ := end_first_node Q.rep.2
    simp only [HeapSpec.vec_index_ok hnode, bind_ok]
    refine spec_bind (Pₘ := fun b => b = first) (by cases first <;> exact (spec_ok _).mpr rfl) ?_
    intro b hb
    rw [hb]
    obtain ⟨lists, hls, hlv⟩ := spec_imp_exists (lists_of_spec (nodes := nodes) hval)
    rw [hls, bind_ok]
    simp only [lift, bind_ok]
    have Sr := end_searchAt P Q
    refine spec_bind search ?_
    rintro ⟨res, heap1, more1, state1⟩ (⟨current,ordinary,cap,hpost⟩ | ⟨reason,eq,stop⟩)
    case inr =>
      dsimp only at eq
      subst res
      simp only [uncurry,QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
      exact .inr ⟨reason,rfl,stop⟩
    dsimp only at current ordinary cap hpost
    simp only [QueryWorld.branch_ok',bind_ok,HeapSpec.vec_index_ok hnode,hls,lift,direct_search,
      ordinary,uncurry] at entry
    simp only [Std.uncurry_apply_pair]
    cases res with
    | Err e =>
      obtain ⟨hk, hask⟩ := Sr.askErr_values (fun hs hq => end_prefix_val hs hq) (fun hs hq hW => by
          by_cases hc : w.CutAt Φ l
          · rw [end_top_first hAl (F.changes _ hc.2) hs hq hW]
            exact ⟨fun y hy _ => Or.inl (by cases first <;> simp_all [Expr.through?, Expr.bodyOp?, endX]),
              fun y b hb => by cases first <;> cases hb⟩
          · exact throughOk_of_not_cut (fun y hy h => by
              obtain rfl : l = y := by cases first <;> simp_all [Expr.through?, Expr.bodyOp?, endX]
              exact hc h) (fun y b hb => by cases first <;> cases hb) _) hpost
      simp only [QueryWorld.branch_err', bind_ok,
        QueryWorld.from_residual_err', spec_ok]
      refine Or.inl ⟨current,?_,hk, fun e' he' => by cases he'; exact hask, fun res hres => by cases hres⟩
      cases first <;> simp only [Bool.false_eq_true,↓reduceIte,bind_ok,QueryWorld.branch_err',
        QueryWorld.from_residual_err',uncurry] at entry <;> exact entry.symm
    | Ok g =>
      obtain ⟨hK1, rfl, ⟨-, a, rs, hg, hex, hrd, -⟩, -⟩ := Sr.ok hpost
      simp only [QueryWorld.branch_ok', bind_ok]
      have hexW : Exact (Clo (WitOut w R .pass π)) a :=
        exact_congr (clo_congr fun o => witOutF_nil o) hex
      have hrdW : ∀ ρ, ρ ∈ rs ↔ WitRead w R .pass π ρ := fun ρ => (hrd ρ).trans (witReadF_nil ρ)
      have hlv1 : List.Forall₂ (fun (i : Usize) x => ValueRep nodes heap1 i.val x)
          lists.val vs := by
        exact hlv.imp fun _ _ h => heapExtends_value hK1.1 h
      refine spec_bind (ends current (cap g rfl) hρl hK1 (lists := lists) hlv1
        (repLists_listLike hAl) hg hexW) ?_
      rintro ⟨r2, heap2, g2, state2⟩ (⟨last,replay,hK2,herr,hok⟩ | ⟨reason,eq,stop⟩)
      case inr =>
        dsimp only at eq
        subst r2
        simp only [uncurry,QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err',spec_ok]
        exact .inr ⟨reason,rfl,stop⟩
      dsimp only at replay hK2 herr hok
      have hK := hK1.trans hK2
      simp only [Std.uncurry_apply_pair]
      cases r2 with
      | Err e =>
        simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
        refine Or.inl ⟨last,?_,hK, fun e' he' => ?_, fun res hres => by cases hres⟩
        · cases first <;> simp only [Bool.false_eq_true,↓reduceIte,bind_ok,QueryWorld.branch_ok'] at entry <;>
            erw [replay,bind_ok] at entry <;>
            simp only [uncurry,bind_ok,QueryWorld.branch_err',QueryWorld.from_residual_err'] at entry <;>
            exact entry.symm
        cases he'
        rcases herr e rfl with rfl | ⟨q, j, ρ, rfl, hp, hng, hq⟩
        · rfl
        · refine askErr_one hq ⟨hng, ?_⟩
          obtain ⟨v, e, Ψ, hv, hte, rfl⟩ := hp
          have hvm := List.mem_of_getElem? hv
          obtain ⟨ts, hts⟩ := repLists_listLike hAl v hvm
          have hnt : ¬ Late.MayBePresent w ⟨Φ, l⟩ := fun hm => by
            rw [hvs, repLists_top hAl hm] at hvm; cases hvm
          exact wanted_picked F Q.good hpk (fun h => hnt (F.changes _ h)) ((mem_repLists hAl hnt v).mp hvm).2 hts
            (endT_mem hts hte) (by simp [Thunk.reads])
      | Ok u =>
        obtain ⟨-, hEP, C', any', hg2, hC'⟩ := hok u rfl
        simp only [QueryWorld.branch_ok', bind_ok]
        obtain ⟨res,into,hr1,hr2⟩ := spec_imp_exists (gathered_into_result_spec g2)
        rw [into,bind_ok,spec_ok]
        refine Or.inl ⟨last,?_,hK, fun e he => (by cases he), fun res' hres' => ?_⟩
        · cases first <;> simp only [Bool.false_eq_true,↓reduceIte,bind_ok,QueryWorld.branch_ok'] at entry <;> erw [replay,bind_ok] at entry <;>
            simp only [uncurry,bind_ok,QueryWorld.branch_ok',into] at entry <;> exact entry.symm
        simp only [core.result.Result.Ok.injEq] at hres'
        subst hres'
        refine ⟨rfl, C', readsAdd rs (EReadsL ⟨Φ, l⟩ R first vs vs.length),
          by rw [hr1]; exact hg2.1, by rw [hr2]; exact hg2.2.1.1, hg2.2.1.2.1, ?_, ?_⟩
        · intro hnt
          have hE : EndRecs w R first vs := fun v e Ψ hv ht => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
            exact hA _ (hEP j _ hj ⟨_, e, Ψ, List.getElem?_eq_getElem hj, ht, rfl⟩)
          have h1 : Exact (Clo (Union (Union (fun _ => False) (WitOut w R .pass ⟨Φ, endX first l⟩))
              (EHead w first vs vs.length))) C' := by
            refine exact_congr (clo_congr fun o => ?_) hC'
            simp [RecordJoin.Union, hπ]
          have h2 := end_exact (first := first) (T := fun _ => False) F.tops hAl hnt h1
          refine ⟨exact_congr (clo_congr fun o => ?_) h2, fun ρ => ?_⟩
          · simp [RecordJoin.Union]
          · rw [mem_readsAdd, hrdW ρ]
            exact end_reads F.tops hAl hnt hE ρ
        · intro hmp
          have hvs0 : vs = [] := repLists_top hAl hmp
          have hC2 : Exact (Clo (Union (fun _ => False)
              (WitOut w R .pass ⟨Φ, endX first l⟩))) C' := by
            refine exact_congr (clo_congr fun o => ?_) hC'
            simp [RecordJoin.Union, hvs0, EHead, hπ]
          refine ⟨exact_congr (clo_congr fun o => ?_) (end_top_exact (first := first) hAl hmp hC2),
            fun ρ => ?_⟩
          · simp [RecordJoin.Union]
          · rw [mem_readsAdd, hrdW ρ, end_top_reads hAl hmp ρ]
            simp [hvs0, EReadsL]

/-- **`end`** of `astep/lists.rs`. -/
theorem end_spec (F : FamWorld w A) (P : RepsAt w A look heap gv R)
    (Q : PlaceAt w A look.ctx.program.exprs.nodes.val heap place ⟨Φ, endX first l⟩) {lI : Usize}
    (hl : ExprRep look.ctx.program.exprs.nodes.val lI.val l)
    {more : alloc.vec.Vec eval.outcome.Place} (hmore : more.val.length ≤ heapRoom) :
    Lemma.Link.QueryLists.directEnd look.ctx heap look place lI more ⦃ r =>
      Kept look.ctx.program.exprs.nodes.val heap r.2.1 ∧
      (∀ e, r.1 = .Err e → AskErr look.ctx.program.exprs.nodes.val w A gv ⟨Φ, endX first l⟩ r.2.1
        more r.2.2 e) ∧
      (∀ res, r.1 = .Ok res → r.2.2.val = more.val ∧
        EndOk look.ctx.program.exprs.nodes.val w Φ l first r.2.1 res) ⦄ := by
  unfold Lemma.Link.QueryLists.directEnd
  refine spec_bind (end_with_storage (active := fun _ => True) (denied := fun _ => False)
    (fits := fun _ _ => True) trivial F P Q hl ?_ ?_) ?_
  · rw [direct_search]
    obtain ⟨⟨r,h,ms⟩,call,post⟩ := spec_imp_exists ((end_searchAt P Q).search
      (Array.to_slice (Std.Array.empty eval.outcome.Entry)) rfl more hmore)
    simp only [call,bind_ok,uncurry,spec_ok]
    exact .inl ⟨trivial,trivial,fun _ _ => trivial,post⟩
  · rintro heap1 g ⟨⟩ lists a rs _ _ _ hk values like hg exactA
    obtain ⟨⟨r,h2,g2,⟨⟩⟩,call,post⟩ := spec_imp_exists (ends_of_spec (ρl := ⟨Φ,l⟩) (w := w) (S := WitOut w R .pass ⟨Φ,endX first l⟩)
      («at» := ⟨look.ctx,look,place,{place with expr := lI}⟩)
      P.env.wf.1.1 hk.2.1 hk.2.2 (readRepsRep_mono hk.1 P.reps) P.recs
      (placeRep_mono (nodesMono_refl _) hk.1 ⟨Q.rep.1,hl⟩) first values like hg exactA)
    rw [call,spec_ok]
    exact .inl ⟨trivial,rfl,post⟩
  · rintro ⟨r,h,ms,⟨⟩⟩ (⟨_,_,post⟩ | ⟨_,_,absurd⟩)
    · exact (spec_ok _).mpr post
    · contradiction

end Lemma.Link.QueryLists
