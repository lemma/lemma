module

public import Proofs.Query.RustLists1Ew
public import Proofs.Query.RustLists1Join
public import Proofs.Query.RustSearchTotalEw
public import Proofs.Query.RustSearchMakers

/-! Part C7b of goal 5 (proof plan 2.5), run 5: **`elementwise_spec`**, the whole `elementwise` of
`astep/lists.rs` (`filter`, `sort`, `sum`, `product`) over the one list `v` of a list place pinned
to it.

The element places (`element_places_spec`); `need_in_order` over them: they are read in order up
to and with the first one given with an empty set (`readPrefix`); its error is the first of those
not given, read by a step of the operator after outcomes of the world (`ew_errRead`, when the list
place is given), the others of those not given go to `more`; a place given with an empty set gives
nothing. When all are given and none is empty, the flags of their reps
(`ew_loop0_spec`): an empty one gives nothing; a `Top` one gives `Top` with no parts
(`ew_top_exact`); otherwise the final violation when one may be one (`ew_fin_exact`) and, when each
may be a value, the search in the mode `values` with the fixed entry of the list (`search_spec`,
`leaves_witOutF`, `witOutF_ew`). The list and the element places are read exactly when the operator
has an outcome (`ew_exact`).

Premises of the search: `LoopHyp`, asked only when it runs (`EwRuns`), and those of `searchTotal_ew`
(the typed world, `GoodP`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

/-- The search of `elementwise` runs: every element place is given, none is empty or `Top`, and
each may be a value. -/
def EwRuns (gv : List Place) (R : Place → ARec) (πs : List Place) : Prop :=
  (∀ ρ ∈ πs, ρ ∈ gv) ∧ (πs.map fun ρ => (R ρ).rep).any ARep.isEmptyB = false ∧
    (πs.map fun ρ => (R ρ).rep).any ARep.isTop = false ∧
    (πs.map fun ρ => (R ρ).rep).all ARep.foldValues = true

/-- What `elementwise` gives when every element place is given: the rep is exact for the closure of
what it had joined with the outcomes of the abstract step, the size, the reads (those it had and the
reads of the abstract step), and `any`. -/
abbrev EwOk (nodes : List ir.program.Node) (w : World) (Φ : Ir.Frame) (x : Expr) (A : ARep)
    (rs : List Place) (any : Bool) (T : Outcome → Prop) (bound : Nat) (heap' : eval.heap.Heap)
    (g' : eval.query.astep.Gathered) : Prop :=
  ∃ C rs', GatheredRep nodes heap' g' C rs' g'.any ∧
    Exact (Clo (Union T (StepOut w ⟨Φ, x⟩))) C ∧ C.size ≤ A.size + bound ∧
    (rs.Nodup → rs'.Nodup) ∧
    (∀ ρ, ρ ∈ rs' ↔ ρ ∈ rs ∨ ∃ M rs o, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ∧
    (g'.any = true ↔ any = true ∨ ∃ o, StepOut w ⟨Φ, x⟩ o)

open Classical in
theorem mem_ew_reads (rs : List Place) (ρl : Place) (πs : List Place) (b : Bool) (ρ : Place) :
    ρ ∈ (if b then readsAdd rs (ρl :: πs) else rs) ↔ ρ ∈ rs ∨ (b = true ∧ (ρ = ρl ∨ ρ ∈ πs)) := by
  cases b
  · simp
  · simp [mem_readsAdd]

open Classical in
/-- **The error read of `elementwise`** (part EP): at an operator of `EwX` over a list place
given and pinned to the list `v`, the first element place not given, after element places given
whose sets are not empty, is read by a step of the operator after outcomes of the world
(`AStepErrRead`): the list place at the position `0`, then the element places in order. -/
theorem ew_errRead {w : World} {gs : List Place} {R : Place → ARec} {Φ : Ir.Frame}
    {x l e : Expr} {v : Value} {ts : List Thunk} (hX : EwX x l e) (hv : v.asList? = some ts)
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hl : (⟨Φ, l⟩ : Place) ∈ gs)
    (hA : ∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) {k : Nat}
    (hm : FirstMissing gs (elementPlaces x Φ ts e) k)
    (hne : ∀ j < k, ∀ ρ, (elementPlaces x Φ ts e)[j]? = some ρ → (R ρ).rep.isEmptyB = false) :
    ∃ σ, (elementPlaces x Φ ts e)[k]? = some σ ∧ AStepErrRead w gs ⟨Φ, x⟩ σ := by
  set πs := elementPlaces x Φ ts e with hπs
  obtain ⟨⟨σ, hσ, hσg⟩, hpre⟩ := hm
  have hk' : k < πs.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hσ
    cases hσ
  have hout : ∀ (i : Nat) (hi : i < k), ∃ o, MayOut w (πs[i]'(by omega)) o := by
    intro i hi
    have hg := hpre i hi _ (List.getElem?_eq_getElem (by omega))
    by_contra hn
    have := hne i hi _ (List.getElem?_eq_getElem (by omega))
    rw [(Decide.rep_isEmpty (hA _ hg)).mpr hn] at this
    cases this
  let fill : Outcome := w.ctx.raise Φ .present
  let g : Place → Outcome := fun r =>
    if r = ⟨Φ, l⟩ then .val v else
    if h : r ∈ gs ∧ ∃ o, MayOut w r o then Classical.choose h.2 else fill
  have hσl : σ ≠ ⟨Φ, l⟩ := fun h => hσg (h ▸ hl)
  have hgσ : g σ = fill := by simp [g, hσl, hσg]
  have hnall : ¬ (πs.map g).all Outcome.IsVal = true := by
    intro hall
    have := List.all_eq_true.mp hall (g σ) (List.mem_map_of_mem (List.mem_of_getElem? hσ))
    rw [hgσ] at this
    simp [fill, Ctx.raise, Outcome.IsVal] at this
  obtain ⟨o, hop, -, -⟩ := (strictLike_strict πs (ewVal w.ctx Φ ts x)).viol (πs.map g) (by simp)
    hnall
  have hM : (fun r => some (g r)) ⟨Φ, l⟩ = some (.val v) := by simp [g]
  have hs : Step w.ctx (fun r => some (g r)) ⟨Φ, x⟩ (⟨Φ, l⟩ :: πs) o :=
    (ew_step hX hv hM _ o).mpr ⟨rfl, _, gets_everywhere g πs, hop⟩
  refine ⟨σ, hσ, _, _, o, k + 1, hs, by simpa using hσ, fun i hi r hr => ?_⟩
  rcases i with _ | i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    refine ⟨hl, fun o' hM' => ?_⟩
    simp only [g, ↓reduceIte, Option.some.injEq] at hM'
    exact (hpin o').mpr hM'.symm
  · simp only [List.getElem?_cons_succ] at hr
    have hil : i < πs.length := by omega
    have hrg := hpre i (by omega) r hr
    rw [List.getElem?_eq_getElem hil] at hr
    cases hr
    refine ⟨hrg, fun o' hM' => ?_⟩
    simp only [Option.some.injEq] at hM'
    subst hM'
    by_cases hrl : πs[i] = ⟨Φ, l⟩
    · rw [hrl]
      simp only [g, ↓reduceIte]
      exact (hpin _).mpr rfl
    · have hc : πs[i] ∈ gs ∧ ∃ o, MayOut w πs[i] o := ⟨hrg, hout i (by omega)⟩
      show MayOut w πs[i] (g πs[i])
      simp only [g, hrl, ↓reduceIte]
      split
      · next h => exact Classical.choose_spec h.2
      · next h => exact absurd hc h

open Classical in
/-- The scan constructs the element places before starting the search.
Only a scan with values at every position needs search room. The uniform
room for intermediate arithmetic is independent of the cumulative bill. -/
def EwSearch (L : LoopEnv) (Lim : Nat) («at» : eval.query.astep.lists.At)
    (n bill size : Nat) : Prop :=
  LoopHyp L Lim «at».look.ctx.program «at».look.ctx.annotations «at».look.ctx.tables
    «at».look.ctx.request «at».place .Values «at».look.reps «at».look.limit ∧
  L.heap0.cells.val.length + 3 * n + L.T * (L.Cost + 5) ≤ Lim ∧ L.T ≤ size ∧
  ∀ heap1, HeapExtends L.heap0 heap1 → heap1.cells.val.length ≤ L.heap0.cells.val.length + 3 * n →
    ∃ paid, SearchCharge { L with heap0 := heap1 } «at».look.ctx «at».place paid ∧ paid L.T ≤ bill

open Classical in
/-- **`elementwise`** of `astep/lists.rs` over the one list `v` (at `vI`) of its list place, for an
operator `x` of `EwX` with the body `e` (at `eI`). The heap and the nodes are those of the loop
environment `L` of the search. -/
theorem elementwise_spec {w : World} {A : Annotations} {LL : Limits} {L : LoopEnv} {Lim bill size : Nat} {«at» : eval.query.astep.lists.At}
    {depths : eval.query.table.DepthTable}
    (hn : WfExprs L.nodes) (hw : WfHeap L.nodes L.heap0) (hroom : ListRoom L.heap0)
    (hD : DepthRep L.nodes L.heap0 depths)
    (hrr : ReadRepsRep L.nodes L.heap0 «at».look.reps L.ps L.R)
    (hEx : ∀ ρ ∈ L.ps, ARec.Rep w ρ (L.R ρ))
    {Φ : Ir.Frame} {x l e : Expr} {vI eI : Usize} {v : Value} {ts : List Thunk}
    (hX : EwX x l e)
    (hΦ : FrameRep L.nodes L.heap0 «at».place.frame.val Φ)
    (hop : ExprRep L.nodes «at».place.expr.val x) (he : ExprRep L.nodes eI.val e)
    (hrho : PlaceRep L.nodes L.heap0 «at».rho ⟨Φ, l⟩)
    (hx : ValueRep L.nodes L.heap0 vI.val v) (hv : v.asList? = some ts)
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hrig : ∀ u, StepOut w ⟨Φ, x⟩ (.val u) → u.Rigid ∨ u.IsListLike)
    (hfR : L.fixedR = [{ place := «at».rho, outcome := .Val vI }])
    (hfL : L.fixedL = ewF ⟨Φ, l⟩ v)
    (hc : L.c = w.ctx) (hS : L.S = stepRes L.c ⟨Φ, x⟩) (hlim : L.lim = w.depthLimit)
    (hH : EwRuns L.ps L.R (elementPlaces x Φ ts e) →
      EwSearch L Lim «at» ts.length bill size)
    (HW : TS.Hyp w A LL) (hgs : ∀ ρ ∈ L.ps, GoodP w A ρ) (hgπ : GoodP w A ⟨Φ, x⟩)
    {g : eval.query.astep.Gathered} {Ag : ARep} {rs : List Place} {any : Bool}
    {T : Outcome → Prop} (hg : GatheredRep L.nodes L.heap0 g Ag rs any) (hAg : Exact (Clo T) Ag)
    {more : alloc.vec.Vec eval.outcome.Place} (hmore : more.val.length + ts.length ≤ Usize.max)
    (hroomR : rs.length + ts.length + 3 ≤ Usize.max)
    (hroomA : Ag.size + size + 2 ≤ Usize.max) (hOb : L.Ob = []) :
    eval.query.astep.lists.elementwise L.heap0 depths «at» vI eI g more ⦃ r =>
      HeapExtends L.heap0 r.2.1 ∧ WfHeap L.nodes r.2.1 ∧ CellsSmall r.2.1 ∧
      DepthRep L.nodes r.2.1 r.2.2.1 ∧
      r.2.1.cells.val.length ≤ L.heap0.cells.val.length + 3 * ts.length + bill ∧
      (∀ q, r.1 = .Err q → r.2.2.2.1 = g ∧ ∃ miss : List eval.outcome.Place,
        List.Forall₂ (PlaceRep L.nodes r.2.1) miss
          ((readPrefix L.ps L.R (elementPlaces x Φ ts e)).filter fun π => π ∉ L.ps) ∧
        miss.head? = some q ∧ r.2.2.2.2.val = more.val ++ miss.drop 1 ∧
        ((⟨Φ, l⟩ : Place) ∈ L.ps → ∃ σ, PlaceRep L.nodes r.2.1 q σ ∧
          AStepErrRead w L.ps ⟨Φ, x⟩ σ)) ∧
      (∀ u, r.1 = .Ok u → (∀ ρ ∈ readPrefix L.ps L.R (elementPlaces x Φ ts e), ρ ∈ L.ps) ∧
        r.2.2.2.2.val = more.val ∧ EwOk L.nodes w Φ x Ag rs any T size r.2.1 r.2.2.2.1) ⦄ := by
  classical
  have hn30 : ts.length ≤ 2 ^ 30 := hroom.asList_len hx hv
  have hr40 := hroom.1
  have hcs := hroom.2
  have hπl : (elementPlaces x Φ ts e).length = ts.length := elementPlaces_length _ _
  have hρn : (⟨Φ, l⟩ : Place) ∉ elementPlaces x Φ ts e := Decide.not_mem_elementPlaces _ _ _ _ _
  have hel : ¬ (⟨Φ, x⟩ : Place).IsElement := ewX_notElement hX
  obtain ⟨hO, hRd⟩ := ew_exact (w := w) (Φ := Φ) hX hpin hv hch
  have hstep : ∀ M rs o, M ⟨Φ, l⟩ = some (.val v) →
      (Step w.ctx M ⟨Φ, x⟩ rs o ↔ rs = ⟨Φ, l⟩ :: elementPlaces x Φ ts e ∧
        ∃ os, Gets M (elementPlaces x Φ ts e) os ∧ strict os (ewVal w.ctx Φ ts x) = some o) :=
    fun M rs o hM => ew_step hX hv hM rs o
  have hSt := strictLike_strict (elementPlaces x Φ ts e) (ewVal w.ctx Φ ts x)
  have hfp := ewVal_notPresent w.ctx Φ ts hX
  have hReads : ∀ ρ, (∃ M rs o, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      (∃ o, StepOut w ⟨Φ, x⟩ o) ∧ (ρ = ⟨Φ, l⟩ ∨ ρ ∈ elementPlaces x Φ ts e) := by
    intro ρ
    rw [hRd ρ]
    exact and_congr_left fun _ => exists_congr fun o => (hO o).symm
  unfold eval.query.astep.lists.elementwise
  obtain ⟨⟨⟨tv, pv⟩, heap1⟩, hep, hG1, -, hpv⟩ := spec_imp_exists
    (element_places_spec hw hn hroom «at».place vI eI hx hv hΦ hop he)
  rw [hep, bind_ok]
  dsimp only at hG1 hpv
  obtain ⟨hx1, hw1, hl1, hcs1f⟩ := hG1
  have hcs1 := hcs1f hcs
  have hrr1 := readRepsRep_mono hx1 hrr
  have hD1 := depthRep_extend hx1 hD
  have hg1 := gatheredRep_mono hx1 hg
  have hpv' : List.Forall₂ (PlaceRep L.nodes heap1) (alloc.vec.Vec.deref pv).val
      (elementPlaces x Φ ts e) := by
    rw [s1_deref_val]
    exact hpv
  obtain ⟨⟨r1, more1⟩, hne, miss, hmiss, herr, herrk, hok1, hok0, hmore1⟩ := spec_imp_exists
    (need_in_order_spec hn hw1 hrr1 hpv' more (by omega))
  simp only [hne, bind_ok, Std.uncurry_apply_pair]
  dsimp only at herr herrk hok1 hok0 hmore1
  cases r1 with
  | Err q =>
    rw [QueryWorld.branch_err', bind_ok]
    simp only
    rw [QueryWorld.from_residual_err', bind_ok, spec_ok]
    dsimp only
    refine ⟨hx1, hw1, hcs1, hD1, by omega, fun q' hq' => ?_, fun u hu => by cases hu⟩
    cases hq'
    refine ⟨rfl, miss, hmiss, (herr q).mp rfl, hmore1, fun hl => ?_⟩
    obtain ⟨k, hk, hm, hne'⟩ := herrk q rfl
    obtain ⟨σ', hσ', hqσ⟩ := Lists.forall₂_getElem?_left hpv' hk
    obtain ⟨σ, hσ, hrd⟩ := ew_errRead hX hv hpin hl hEx hm hne'
    rw [hσ] at hσ'
    obtain rfl := Option.some.inj hσ'
    exact ⟨_, hqσ, hrd⟩
  | Ok b =>
    rw [QueryWorld.branch_ok', bind_ok]
    simp only
    have hmnil : miss = [] := by
      cases hm : miss with
      | nil => rfl
      | cons q _ =>
        have := (herr q).mpr (by simp [hm])
        cases this
    subst hmnil
    have hpre : ∀ ρ ∈ readPrefix L.ps L.R (elementPlaces x Φ ts e), ρ ∈ L.ps := by
      have h0 := hmiss
      rw [List.forall₂_nil_left_iff, List.filter_eq_nil_iff] at h0
      intro ρ hρ
      simpa using h0 ρ hρ
    have hmoreE : more1.val = more.val := by simpa using hmore1
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      obtain ⟨ρ, hρ, hs⟩ := hok0 rfl
      have hnone : ∀ o, ¬ StepOut w ⟨Φ, x⟩ o := fun o ho =>
        fold_empty hρ (fun y hy => (Decide.rep_isEmpty (hEx ρ hs.1)).mp hs.2 ⟨y, hy⟩) o
          ((hO o).mp ho).1
      refine ⟨hx1, hw1, hcs1, hD1, by omega, fun q hq => (by cases hq), fun u hu => ⟨hpre, hmoreE,
        Ag, rs, ⟨hg1.1, hg1.2.1, rfl⟩,
        exact_congr (clo_congr fun o => by simp [RecordJoin.Union, hnone o]) hAg, by omega, id,
        fun ρ => ?_, ?_⟩⟩
      · rw [hReads]
        simp [hnone]
      · rw [hg1.2.2]
        simp [hnone]
    | true =>
      simp only [↓reduceIte]
      have hall' := hok1 rfl
      have hall : ∀ ρ ∈ elementPlaces x Φ ts e, ρ ∈ L.ps := fun ρ h => (hall' ρ h).1
      have hA' : ∀ ρ ∈ elementPlaces x Φ ts e, ARec.Rep w ρ (L.R ρ) := fun ρ h => hEx ρ (hall ρ h)
      refine spec_bind (ew_loop0_spec hn hw1 _ _ _ _ _ hrr1 hpv hall) ?_
      rintro ⟨e0, t0, f0, v0⟩ hfl
      simp only [foldFlags, Prod.mk.injEq] at hfl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hfl
      -- the final read of the list and the element places, from the gathered set and the flag
      have hfinish : ∀ (heap2 : eval.heap.Heap) (depths1 : eval.query.table.DepthTable)
          (g1 : eval.query.astep.Gathered) (gives : Bool),
          HeapExtends heap1 heap2 → WfHeap L.nodes heap2 → CellsSmall heap2 →
          DepthRep L.nodes heap2 depths1 →
          heap2.cells.val.length ≤ heap1.cells.val.length + bill →
          (∃ C, GatheredRep L.nodes heap2 g1 C rs (any || gives) ∧
            Exact (Clo (Union T (StepOut w ⟨Φ, x⟩))) C ∧ C.size ≤ Ag.size + size ∧
            (gives = true ↔ ∃ o, StepOut w ⟨Φ, x⟩ o)) →
          (if gives then do
              let g2 ← eval.query.astep.Gathered.read g1 «at».rho
              let g3 ← eval.query.astep.lists.elementwise_loop1 g2 pv 0#usize
              ok (core.result.Result.Ok (), heap2, depths1, g3, more1)
            else ok (core.result.Result.Ok (), heap2, depths1, g1, more1)) ⦃ r =>
            HeapExtends L.heap0 r.2.1 ∧ WfHeap L.nodes r.2.1 ∧ CellsSmall r.2.1 ∧
            DepthRep L.nodes r.2.1 r.2.2.1 ∧
            r.2.1.cells.val.length ≤ L.heap0.cells.val.length + 3 * ts.length + bill ∧
            (∀ q, r.1 = .Err q → r.2.2.2.1 = g ∧ ∃ miss : List eval.outcome.Place,
              List.Forall₂ (PlaceRep L.nodes r.2.1) miss
                ((readPrefix L.ps L.R (elementPlaces x Φ ts e)).filter fun π => π ∉ L.ps) ∧
              miss.head? = some q ∧ r.2.2.2.2.val = more.val ++ miss.drop 1 ∧
              ((⟨Φ, l⟩ : Place) ∈ L.ps → ∃ σ, PlaceRep L.nodes r.2.1 q σ ∧
                AStepErrRead w L.ps ⟨Φ, x⟩ σ)) ∧
            (∀ u, r.1 = .Ok u → (∀ ρ ∈ readPrefix L.ps L.R (elementPlaces x Φ ts e), ρ ∈ L.ps) ∧
              r.2.2.2.2.val = more.val ∧ EwOk L.nodes w Φ x Ag rs any T size r.2.1 r.2.2.2.1) ⦄ := by
        intro heap2 depths1 g1 gives hx2 hw2 hcs2 hD2 hl2 ⟨C, hgC, hC, hCs, hgv⟩
        have hx02 := heapExtends_trans hx1 hx2
        have hl02 : heap2.cells.val.length ≤
            L.heap0.cells.val.length + 3 * ts.length + bill := by omega
        have hmain : ∀ rs', GatheredRep L.nodes heap2 g1 C rs (any || gives) →
            (∀ ρ, ρ ∈ rs' ↔ ρ ∈ (if gives then readsAdd rs (⟨Φ, l⟩ :: elementPlaces x Φ ts e)
              else rs)) → (rs.Nodup → rs'.Nodup) → ∀ g3 : eval.query.astep.Gathered,
            GatheredRep L.nodes heap2 g3 C rs' (any || gives) →
            EwOk L.nodes w Φ x Ag rs any T size heap2 g3 := by
          intro rs' _ hrs' hnd' g3 hg3
          refine ⟨C, rs', ⟨hg3.1, hg3.2.1, rfl⟩, hC, hCs, hnd', fun ρ => ?_, ?_⟩
          · rw [hrs', mem_ew_reads, hReads, hgv]
          · rw [hg3.2.2, Bool.or_eq_true, hgv]
        cases hgives : gives with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]

          refine ⟨hx02, hw2, hcs2, hD2, hl02, fun q hq => (by cases hq), fun u hu => ⟨hpre, hmoreE,
            hmain rs hgC (fun ρ => by simp [hgives]) id g1 hgC⟩⟩
        | true =>
          simp only [↓reduceIte]
          have hrho2 : PlaceRep L.nodes heap2 «at».rho ⟨Φ, l⟩ :=
            placeRep_mono (nodesMono_refl _) hx02 hrho
          refine spec_bind (gathered_read_spec hn hw2 hgC hrho2 (by omega)) ?_
          rintro g2 ⟨hg2, -⟩
          rw [ew_loop1_eq]
          have hpv2 : List.Forall₂ (PlaceRep L.nodes heap2) pv.val (elementPlaces x Φ ts e) :=
            hpv.imp fun _ _ hp => placeRep_mono (nodesMono_refl _) hx2 hp
          refine spec_bind (strict_fold_loop1_spec hn hw2 hg2 hpv2 ?_) ?_
          · have : (if (⟨Φ, l⟩ : Place) ∈ rs then rs else rs ++ [⟨Φ, l⟩]).length ≤ rs.length + 1 := by
              split <;> simp
            have := length_readsAdd (if (⟨Φ, l⟩ : Place) ∈ rs then rs else rs ++ [⟨Φ, l⟩])
              (elementPlaces x Φ ts e)
            omega
          rintro g3 ⟨hg3, -⟩
          rw [spec_ok]
          dsimp only
          refine ⟨hx02, hw2, hcs2, hD2, hl02, fun q hq => (by cases hq), fun u hu => ⟨hpre, hmoreE,
            hmain _ hgC (fun ρ => ?_) ?_ g3 hg3⟩⟩
          · rw [hgives]
            exact Iff.rfl
          · intro hnd
            exact nodup_readsAdd (nodup_readsAdd hnd [⟨Φ, l⟩]) _
      -- the four flags
      simp only [Std.uncurry_apply_pair]
      cases hemp : ((elementPlaces x Φ ts e).map fun ρ => (L.R ρ).rep).any ARep.isEmptyB with
      | true =>
        simp only [↓reduceIte, spec_ok]
        have hnone := ew_empty_none hO hA' hemp
        refine ⟨hx1, hw1, hcs1, hD1, by omega, fun q hq => (by cases hq), fun u hu => ⟨hpre, hmoreE,
          Ag, rs, ⟨hg1.1, hg1.2.1, rfl⟩,
          exact_congr (clo_congr fun o => by simp [RecordJoin.Union, hnone o]) hAg, by omega, id,
          fun ρ => ?_, ?_⟩⟩
        · rw [hReads]
          simp [hnone]
        · rw [hg1.2.2]
          simp [hnone]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine spec_bind (Pₘ := fun y : eval.heap.Heap × eval.query.table.DepthTable ×
            eval.query.astep.Gathered × Bool =>
            HeapExtends heap1 y.1 ∧ WfHeap L.nodes y.1 ∧ CellsSmall y.1 ∧
            DepthRep L.nodes y.1 y.2.1 ∧
            y.1.cells.val.length ≤ heap1.cells.val.length + bill ∧
            ∃ C, GatheredRep L.nodes y.1 y.2.2.1 C rs (any || y.2.2.2) ∧
              Exact (Clo (Union T (StepOut w ⟨Φ, x⟩))) C ∧ C.size ≤ Ag.size + size ∧
              (y.2.2.2 = true ↔ ∃ o, StepOut w ⟨Φ, x⟩ o)) ?_ ?_
        rotate_left
        · rintro ⟨heap2, depths1, g1, gives⟩ ⟨hx2, hw2, hcs2, hD2, hl2, hC⟩
          exact hfinish heap2 depths1 g1 gives hx2 hw2 hcs2 hD2 hl2 hC
        cases htop : ((elementPlaces x Φ ts e).map fun ρ => (L.R ρ).rep).any ARep.isTop with
        | true =>
          simp only [↓reduceIte]
          refine spec_bind (top_rep_spec L.nodes heap1) ?_
          intro r1 hr1
          obtain ⟨hxT, hsomeT⟩ := ew_top_exact hO hA' hSt hrig hemp htop
          refine spec_bind (gathered_join_rep_spec hw1 hg1 hr1 (by
            have : topR.size = 0 := rfl
            omega) hAg hxT) ?_
          rintro g2 ⟨C, hgC, hC, hCs⟩
          rw [spec_ok]
          dsimp only
          have : topR.size = 0 := rfl
          exact ⟨heapExtends_refl _, hw1, hcs1, hD1, by omega, C, by simpa using hgC, hC,
            by omega, by simpa using hsomeT⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          set fin := ((elementPlaces x Φ ts e).map fun ρ => (L.R ρ).rep).any ARep.isFin with hfin
          refine spec_bind (Pₘ := fun g2 => ∃ C, GatheredRep L.nodes heap1 g2 C rs (any || fin) ∧
              Exact (Clo (Union T (FinOut w ⟨Φ, x⟩ fin))) C ∧ C.size ≤ Ag.size) ?_ ?_
          · have hfx := ew_fin_exact hO hA' hSt hfp hemp htop
            rw [← hfin] at hfx
            cases hf : fin
            · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, Bool.or_false]
              exact ⟨Ag, hg1, exact_congr (clo_congr fun o => by
                simp [RecordJoin.Union, FinOut]) hAg, le_refl _⟩
            · simp only [↓reduceIte]
              rw [hf] at hfx
              simp only [↓reduceIte] at hfx
              refine spec_bind (final_rep_spec L.nodes heap1) ?_
              intro r1 hr1
              refine spec_mono (gathered_join_rep_spec hw1 hg1 hr1 (by
                have : (ARep.plain true AParts.empty).size = 0 := rfl
                omega) hAg hfx) ?_
              rintro g2 ⟨C, hgC, hC, hCs⟩
              have : (ARep.plain true AParts.empty).size = 0 := rfl
              exact ⟨C, by simpa using hgC, hC, by omega⟩
          rintro g2 ⟨C2, hgC2, hC2, hC2s⟩
          have hU := ew_union hO hA' hSt htop
          rw [← hfin] at hU
          cases hvv : ((elementPlaces x Φ ts e).map fun ρ => (L.R ρ).rep).all ARep.foldValues with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
            have hnov := fold_noValues (f := ewVal w.ctx Φ ts x) hA' htop hvv
            refine ⟨heapExtends_refl _, hw1, hcs1, hD1, by omega, C2, hgC2,
              exact_congr (clo_congr fun o => ?_) hC2, by omega, ?_⟩
            · simp only [RecordJoin.Union, hU o]
              constructor
              · rintro (h | h)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
              · rintro (h | (h | h))
                · exact Or.inl h
                · exact Or.inr h
                · exact (hnov o h.1).elim
            · rw [ew_any_iff hO hA' hSt hemp htop, ← hfin]
              constructor
              · exact Or.inl
              · rintro (h | ⟨o, h, -⟩)
                · exact h
                · exact (hnov o h).elim
          | true =>
            simp only [↓reduceIte, lift, bind_ok]
            have hruns : EwRuns L.ps L.R (elementPlaces x Φ ts e) := ⟨hall, hemp, htop, hvv⟩
            obtain ⟨H, hroomLim, hsize, charge⟩ := hH hruns
            obtain ⟨paid, C, cap⟩ := charge heap1 hx1 hl1
            have hT3 : L.T + 3 ≤ Usize.max := H.room.rep
            have hT1 : LoopEnv.T { L with heap0 := heap1 } = L.T := rfl
            have H1 := loopHyp_heap H hx1 (by rw [hOb, unheld_nil]; omega)
            have hfx : List.Forall₂ (EntryRep L.nodes heap1) L.fixedR L.fixedL := by
              rw [hfR, hfL]
              exact .cons ⟨placeRep_mono (nodesMono_refl _) hx1 hrho,
                .val (heapExtends_value hx1 hx)⟩ .nil
            have hnd : (L.fixedL.map (·.place)).Nodup := by rw [hfL]; simp [ewF]
            have hm : L.m = .values := by rw [H.modeEq]; rfl
            have hTt' : SearchTotal w.ctx ⟨Φ, x⟩ (SKF w.ctx L.R L.ps .values ⟨Φ, x⟩ (ewF ⟨Φ, l⟩ v))
                (ewF ⟨Φ, l⟩ v) :=
              searchTotal_ew HW (m := .values) (by decide) hX ((hpin _).mpr rfl) hv hEx hgs hgπ
            have hreads : ∀ M rs o, ExtOf (ewF ⟨Φ, l⟩ v) M → Step w.ctx M ⟨Φ, x⟩ rs o →
                ∀ ρ ∈ rs, Memo.ofEntries (ewF ⟨Φ, l⟩ v) ρ = none → ρ ∈ L.ps := by
              intro M rs o hF hs ρ hρ hn0
              obtain ⟨rfl, -⟩ := (hstep M rs o (extOf_ewF.mp hF)).mp hs
              rcases List.mem_cons.mp hρ with rfl | h
              · rw [ofEntries_ewF] at hn0
                simp at hn0
              · exact hall ρ h
            have hK1 := loopKF_eq (L := { L with heap0 := heap1 }) hS
            refine spec_bind (search_spec_charged (L := { L with heap0 := heap1 }) H1 C depths _
              (alloc.vec.Vec.new eval.outcome.Place) (by rw [hfR]; rfl) hw1 hcs1 hD1 hfx hnd
              (by rw [hT1]; simp; omega)) ?_
            rintro ⟨res, heap3, depths2, more3⟩ hpost
            cases res with
            | Err q =>
              exfalso
              obtain ⟨-, -, -, -, -, π', ms, tl, -, -, hmiss', -⟩ := hpost
              obtain ⟨gs, ⟨hr, -⟩, hk⟩ := (hmiss' π').mp List.mem_cons_self
              rw [hK1] at hr hk
              simp only [hc, hm, hfL] at hr hk
              exact no_missF hTt' hreads gs π' hr hk
            | Ok values =>
              obtain ⟨hx3, hw3, hcs3, hD3, hl3, -, hnm, a, rs3, any3, hg3, hex, -, hany, hasz, -⟩ :=
                hpost
              rw [hT1] at hasz
              dsimp only at hx3 hw3 hcs3 hD3 hl3 hg3
              have hl3 := LoopEnv.grow_ob_nil (L := { L with heap0 := heap1 }) hOb hl3
              rw [hT1] at hl3
              rw [hK1] at hnm hex hany
              simp only [hc, hm, hfL, hlim] at hnm hex hany
              have hnm' := no_miss_of_missed hnm
              have hwit := leaves_witOutF (w := w) hEx hel hTt' hnm'
              have hsx : Exact (Clo (WitOutF w L.R .values (ewF ⟨Φ, l⟩ v) ⟨Φ, x⟩)) a :=
                exact_congr (clo_congr hwit) hex
              have hsa : any3 = true ↔ ∃ o, WitOutF w L.R .values (ewF ⟨Φ, l⟩ v) ⟨Φ, x⟩ o := by
                rw [hany]
                exact exists_congr hwit
              have hWV := witOutF_ew (w := w) (R := L.R) hρn hel hstep hSt hA' htop
              have hg2' := gatheredRep_mono hx3 hgC2
              simp only [Std.uncurry_apply_pair]
              cases hva : values.any with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair, spec_ok]
                have hany3 : any3 = false := by rw [← hg3.2.2, hva]
                have hnoW : ∀ o, ¬ (ValOut w (elementPlaces x Φ ts e) (ewVal w.ctx Φ ts x) o ∧
                    o.DepthLE w.depthLimit) := fun o h => by
                  have := hsa.mpr ⟨o, (hWV o).mpr h⟩
                  rw [hany3] at this
                  cases this
                refine ⟨hx3, hw3, hcs3, hD3, by omega, C2, hg2',
                  exact_congr (clo_congr fun o => ?_) hC2, by omega, ?_⟩
                · simp only [RecordJoin.Union, hU o]
                  constructor
                  · rintro (h | h)
                    · exact Or.inl h
                    · exact Or.inr (Or.inl h)
                  · rintro (h | (h | h))
                    · exact Or.inl h
                    · exact Or.inr h
                    · exact (hnoW o h).elim
                · rw [ew_any_iff hO hA' hSt hemp htop, ← hfin]
                  constructor
                  · exact Or.inl
                  · rintro (h | ⟨o, h⟩)
                    · exact h
                    · exact (hnoW o h).elim
              | true =>
                obtain ⟨g4, hj4, C, hgC, hC, hCs⟩ := spec_imp_exists
                  (gathered_join_rep_spec hw3 hg2' hg3.1 (by omega) hC2 hsx)
                simp only [↓reduceIte, hj4, bind_ok, Std.uncurry_apply_pair, spec_ok]
                obtain ⟨o3, ho3⟩ := hsa.mp (by rw [← hg3.2.2, hva])
                refine ⟨hx3, hw3, hcs3, hD3, by omega, C, by simpa using hgC,
                  exact_congr (clo_congr fun o => ?_) hC, by omega, ?_⟩
                · simp only [RecordJoin.Union, hU o, hWV o, or_assoc]
                · simp only [true_iff]
                  exact ⟨o3, (hU o3).mpr (Or.inr ((hWV o3).mp ho3))⟩
