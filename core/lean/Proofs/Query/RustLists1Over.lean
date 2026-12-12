module

public import Proofs.Query.RustLists1Body
public import Proofs.Query.RustLists1BodyAbs
public import Proofs.Query.RustLists1Comp

/-! Part C7b of goal 5 (proof plan 2.5), run 6, item 1: **`over_list_spec`**, `over_list` of
`astep/lists.rs` (the rule of a list operator with a body but `map`, over one list `v` of its list
place, a place pinned to `v`), one post for the three rules:

- `filter`, `sort`, `sum`, `product`: `elementwise_spec` (`over_list_ew`), with the premises of its
  search in `EwPrem`;
- `find`: `find_spec` (`over_list_find`);
- `any`, `all`: `element_places_spec` and `anyAll_junction_spec` (`over_list_junction`).

`OverErr` is the error of the rule of the operator; `OverOk`: the rep is exact for the closure of
what it had joined with the outcomes of the abstract step, the size grows by at most `Sz`, the
reads are those it had and the reads of the abstract step. The heap grows by at most `Hb`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

/-- The premises of the search of `elementwise` over the list `v` at the id `vI`, at the heap
`heap`, with `more` (those of `elementwise_spec` that are not about the gathered set): a loop
environment whose heap, nodes, given places and records are those of `over_list`, its fixed entry
the list, with no objects (`Ob`: the cells of a node are bounded by `Cost`); the typed world
(`TS.Hyp`) and `GoodP` of the given places and of the operator; the bounds `Hb` on the growth of the
heap and `Sz` on that of the rep. -/
def EwPrem (w : World) (A : Annotations) (LL : Limits) («at» : eval.query.astep.lists.At)
    (nodes : List ir.program.Node)
    (heap : eval.heap.Heap) (gv : List Place) (R : Place → ARec) (Φ : Ir.Frame) (x l e : Expr)
    (vI : Usize) (v : Value) (ts : List Thunk) (more : alloc.vec.Vec eval.outcome.Place)
    (Hb Sz : Nat) : Prop :=
  ∃ (L : LoopEnv) (Lim bill : Nat), L.nodes = nodes ∧ L.heap0 = heap ∧ L.ps = gv ∧ L.R = R ∧
    L.Ob = [] ∧ (∀ u, StepOut w ⟨Φ, x⟩ (.val u) → u.Rigid ∨ u.IsListLike) ∧
    L.fixedR = [{ place := «at».rho, outcome := .Val vI }] ∧ L.fixedL = ewF ⟨Φ, l⟩ v ∧
    L.c = w.ctx ∧ L.S = stepRes L.c ⟨Φ, x⟩ ∧ L.lim = w.depthLimit ∧
    (EwRuns gv R (elementPlaces x Φ ts e) →
      EwSearch L Lim «at» ts.length bill Sz) ∧
    TS.Hyp w A LL ∧ (∀ ρ ∈ gv, GoodP w A ρ) ∧ GoodP w A ⟨Φ, x⟩ ∧
    more.val.length + ts.length ≤ Usize.max ∧
    3 * ts.length + bill ≤ Hb

open Classical in
/-- The error of `over_list`: the error of the rule of the operator. -/
def OverErr (nodes : List ir.program.Node) (heap' : eval.heap.Heap) (gv : List Place)
    (R : Place → ARec) (Φ : Ir.Frame) (x l e : Expr) (ts : List Thunk)
    (more more' : alloc.vec.Vec eval.outcome.Place) (q : eval.outcome.Place) : Prop :=
  (EwX x l e ∧ ∃ miss : List eval.outcome.Place,
    List.Forall₂ (PlaceRep nodes heap') miss
      ((readPrefix gv R (elementPlaces x Φ ts e)).filter fun π => π ∉ gv) ∧
    miss.head? = some q ∧ more'.val = more.val ++ miss.drop 1) ∨
  (x = .find l e ∧ more' = more ∧ FindErr nodes heap' gv R (elementPlaces x Φ ts e) ts q) ∨
  (∃ b, ((x = .any l e ∧ b = true) ∨ (x = .all l e ∧ b = false)) ∧ more' = more ∧
    ∃ k π qs, (jScan b R (elementPlaces x Φ ts e))[k]? = some π ∧ π ∉ gv ∧
      (∀ ρ ∈ (jScan b R (elementPlaces x Φ ts e)).take k, ρ ∈ gv) ∧
      List.Forall₂ (PlaceRep nodes heap') qs (elementPlaces x Φ ts e) ∧ qs[k]? = some q)

/-- **`over_list` ends `Ok`**: at `filter`, `sort`, `sum` and `product` every place of the prefix
read is given; at `find` `FindDone`; at `any` and `all` every place of the scan is given. -/
def OverDone (gv : List Place) (R : Place → ARec) (Φ : Ir.Frame) (x l e : Expr) (ts : List Thunk) :
    Prop :=
  (EwX x l e → ∀ ρ ∈ readPrefix gv R (elementPlaces x Φ ts e), ρ ∈ gv) ∧
  (x = .find l e → FindDone gv R (elementPlaces x Φ ts e) ts) ∧
  (∀ b, ((x = .any l e ∧ b = true) ∨ (x = .all l e ∧ b = false)) →
    ∀ ρ ∈ jScan b R (elementPlaces x Φ ts e), ρ ∈ gv)

/-- `OverErr` contradicts `OverDone`. -/
theorem overDone_not_err {nodes : List ir.program.Node} {heap' : eval.heap.Heap} {gv : List Place}
    {R : Place → ARec} {Φ : Ir.Frame} {x l e : Expr} {ts : List Thunk}
    {more more' : alloc.vec.Vec eval.outcome.Place} {q : eval.outcome.Place}
    (hD : OverDone gv R Φ x l e ts) (hE : OverErr nodes heap' gv R Φ x l e ts more more' q) :
    False := by
  classical
  rcases hE with ⟨hX, miss, hmiss, hhd, -⟩ | ⟨hx, -, hF⟩ | ⟨b, hb, -, k, π, -, hk, hπ, -⟩
  · obtain ⟨q0, rest, rfl⟩ : ∃ q0 rest, miss = q0 :: rest := by
      cases miss with
      | nil => cases hhd
      | cons a t => exact ⟨a, t, rfl⟩
    obtain ⟨ρ, hρ, -⟩ := forall₂_mem_left hmiss List.mem_cons_self
    rw [List.mem_filter] at hρ
    exact (of_decide_eq_true hρ.2) (hD.1 hX ρ hρ.1)
  · exact findDone_not_err (hD.2.1 hx) hF
  · exact hπ (hD.2.2 b hb π (List.mem_of_getElem? hk))

/-- What `over_list` gives when no place is missing. -/
abbrev OverOk (nodes : List ir.program.Node) (w : World) (Φ : Ir.Frame) (x : Expr) (A : ARep)
    (rs : List Place) (T : Outcome → Prop) (Sz : Nat) (heap' : eval.heap.Heap)
    (g' : eval.query.astep.Gathered) : Prop :=
  ∃ C rs', GatheredRep nodes heap' g' C rs' g'.any ∧
    Exact (Clo (Union T (StepOut w ⟨Φ, x⟩))) C ∧ C.size ≤ A.size + Sz ∧
    (rs.Nodup → rs'.Nodup) ∧
    ∀ ρ, ρ ∈ rs' ↔ ρ ∈ rs ∨ ∃ M rs o, AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ ρ ∈ rs

/-- The post of `over_list`. -/
def OverPost (nodes : List ir.program.Node) (w : World) (heap : eval.heap.Heap) (gv : List Place)
    (R : Place → ARec) (Φ : Ir.Frame) (x l e : Expr) (ts : List Thunk)
    (g : eval.query.astep.Gathered) (A : ARep) (rs : List Place) (T : Outcome → Prop)
    (more : alloc.vec.Vec eval.outcome.Place) (Hb Sz : Nat)
    (r : core.result.Result Unit eval.outcome.Place × eval.heap.Heap ×
      eval.query.table.DepthTable × eval.query.astep.Gathered × alloc.vec.Vec eval.outcome.Place) :
    Prop :=
  Grew nodes heap r.2.1 Hb ∧ DepthRep nodes r.2.1 r.2.2.1 ∧
  (∀ q, r.1 = .Err q → r.2.2.2.1 = g ∧ OverErr nodes r.2.1 gv R Φ x l e ts more r.2.2.2.2 q) ∧
  (∀ u, r.1 = .Ok u → r.2.2.2.2.val = more.val ∧ OverOk nodes w Φ x A rs T Sz r.2.1 r.2.2.2.1) ∧
  (∀ u, r.1 = .Ok u → OverDone gv R Φ x l e ts)

section

variable {w : World} {«at» : eval.query.astep.lists.At} {nodes : List ir.program.Node}
  {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {gv : List Place}
  {R : Place → ARec} {Φ : Ir.Frame} {x l e : Expr} {vI : Usize} {v : Value} {ts : List Thunk}
  {g : eval.query.astep.Gathered} {Ag : ARep} {rs : List Place} {any : Bool}
  {T : Outcome → Prop} {more : alloc.vec.Vec eval.outcome.Place} {Hb Sz : Nat}
  {A : Annotations} {LL : Limits}

/-- `over_list` at `filter`, `sort`, `sum` and `product`. -/
theorem over_list_ew_spec (hN : «at».ctx.program.exprs.nodes.val = nodes)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (hroom : ListRoom heap)
    (hD : DepthRep nodes heap depths)
    (hrr : ReadRepsRep nodes heap «at».look.reps gv R) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hX : EwX x l e) (hΦ : FrameRep nodes heap «at».place.frame.val Φ)
    (hop : ExprRep nodes «at».place.expr.val x) (hrho : PlaceRep nodes heap «at».rho ⟨Φ, l⟩)
    (hx : ValueRep nodes heap vI.val v) (hv : v.asList? = some ts)
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hg : GatheredRep nodes heap g Ag rs any) (hAg : Exact (Clo T) Ag)
    (hP : EwPrem w A LL «at» nodes heap gv R Φ x l e vI v ts more Hb Sz)
    (hroomR : rs.length + ts.length + 3 ≤ Usize.max) (hroomA : Ag.size + Sz + 2 ≤ Usize.max) :
    eval.query.astep.lists.over_list heap depths «at» vI g more ⦃ r =>
      OverPost nodes w heap gv R Φ x l e ts g Ag rs T more Hb Sz r ⦄ := by
  obtain ⟨L, Lim, bill, rfl, rfl, rfl, rfl, hOb, hrig, hfR, hfL, hc, hS, hlim, hH, HW, hgs, hgπ, hmore, hHb⟩ := hP
  obtain ⟨eI, he, heq⟩ : ∃ eI : Usize, ExprRep L.nodes eI.val e ∧
      eval.query.astep.lists.over_list L.heap0 depths «at» vI g more =
        eval.query.astep.lists.elementwise L.heap0 depths «at» vI eI g more := by
    rcases hX with rfl | ⟨d, rfl⟩ | ⟨ty, rfl⟩ | rfl
    · cases hop with
      | filter h _ he => exact ⟨_, he, over_list_ew vI g more (Or.inl (by rw [hN]; exact h))⟩
    · cases hop with
      | sort h _ he =>
        exact ⟨_, he, over_list_ew vI g more (Or.inr (Or.inl ⟨_, by rw [hN]; exact h⟩))⟩
    · cases hop with
      | sum h _ he _ =>
        exact ⟨_, he, over_list_ew vI g more (Or.inr (Or.inr (Or.inl ⟨_, by rw [hN]; exact h⟩)))⟩
    · cases hop with
      | product h _ he =>
        exact ⟨_, he, over_list_ew vI g more (Or.inr (Or.inr (Or.inr (by rw [hN]; exact h))))⟩
  rw [heq]
  refine spec_mono (elementwise_spec (L := L) (Lim := Lim) hn hw hroom hD hrr hEx hX hΦ hop he
    hrho hx hv hpin hch hrig hfR hfL hc hS hlim hH HW hgs hgπ hg hAg hmore hroomR
    hroomA hOb) ?_
  rintro r ⟨hx1, hw1, hcs1, hD1, hl1, herr, hok⟩
  refine ⟨⟨hx1, hw1, by omega, fun _ => hcs1⟩, hD1, fun q hq => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨hgq, miss, hmiss, hhd, hm, -⟩ := herr q hq
    exact ⟨hgq, Or.inl ⟨hX, miss, hmiss, hhd, hm⟩⟩
  · obtain ⟨-, hm, C, rs', hgC, hC, hCs, hnd, hrs', -⟩ := hok u hu
    exact ⟨hm, C, rs', hgC, hC, by omega, hnd, hrs'⟩
  · refine ⟨fun _ => (hok u hu).1, fun hf => ?_, fun b hb => ?_⟩
    · rcases hX with rfl | ⟨d, rfl⟩ | ⟨ty, rfl⟩ | rfl <;> cases hf
    · rcases hb with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
        rcases hX with rfl | ⟨d, rfl⟩ | ⟨ty, rfl⟩ | rfl <;> cases hb

/-- `over_list` at `find`. -/
theorem over_list_find_spec (hN : «at».ctx.program.exprs.nodes.val = nodes)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (hroom : ListRoom heap)
    (hD : DepthRep nodes heap depths) (hE : RaiseEnv «at».ctx w.ctx)
    (hrr : ReadRepsRep nodes heap «at».look.reps gv R) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    (hΦ : FrameRep nodes heap «at».place.frame.val Φ)
    (hop : ExprRep nodes «at».place.expr.val (.find l e))
    (hrho : PlaceRep nodes heap «at».rho ⟨Φ, l⟩)
    (hx : ValueRep nodes heap vI.val v) (hv : v.asList? = some ts)
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hg : GatheredRep nodes heap g Ag rs any) (hAg : Exact (Clo T) Ag)
    (hFz : 6 * (heap.cells.val.length + Hb) + 2 ≤ Usize.max ∧
      3 * (heap.cells.val.length + Hb) ≤ Sz)
    (hHb : 3 * ts.length + 3 ≤ Hb)
    (hroomR : rs.length + 2 * ts.length + 3 ≤ Usize.max) :
    eval.query.astep.lists.over_list heap depths «at» vI g more ⦃ r =>
      OverPost nodes w heap gv R Φ (.find l e) l e ts g Ag rs T more Hb Sz r ⦄ := by
  obtain ⟨lI, eI, hnode, -, he⟩ : ∃ lI eI : Usize, nodes[«at».place.expr.val]? = some (.Find lI eI) ∧
      ExprRep nodes lI.val l ∧ ExprRep nodes eI.val e := by
    cases hop with
    | find h hl he => exact ⟨_, _, h, hl, he⟩
  rw [over_list_find vI g more (by rw [hN]; exact hnode)]
  refine spec_bind (find_spec hN.symm hn hw hroom hE hrr hEx hsz hΦ hop he hrho hx hv hpin hch hg
    hAg hroomR (by have := hFz.1; omega)) ?_
  rintro ⟨r, heap1, g1⟩ ⟨herr, hok, hdn⟩
  dsimp only at herr hok hdn
  simp only [Std.uncurry_apply_pair, spec_ok]
  have hcs := hroom.2
  refine ⟨?_, ?_, fun q hq => ?_, fun u hu => ?_, fun u hu => ⟨fun hX => ?_, fun _ => hdn u hu,
    fun b hb => ?_⟩⟩
  · cases r with
    | Err q => exact ((herr q rfl).2.1).mono (by omega)
    | Ok u => exact ((hok u rfl).1).mono (by omega)
  · have hx1 : HeapExtends heap heap1 := by
      cases r with
      | Err q => exact (herr q rfl).2.1.1
      | Ok u => exact (hok u rfl).1.1
    exact depthRep_extend hx1 hD
  · obtain ⟨hg1, -, hF⟩ := herr q hq
    exact ⟨hg1, Or.inr (Or.inl ⟨rfl, rfl, hF⟩)⟩
  · obtain ⟨hG, C, rs', hgC, hC, -, hnd, hrs'⟩ := hok u hu
    have := repRep_size_le_cells hgC.1
    have := hG.2.2.1
    have := hFz.2
    exact ⟨rfl, C, rs', hgC, hC, by omega, hnd, hrs'⟩
  · rcases hX with h | ⟨d, h⟩ | ⟨ty, h⟩ | h <;> cases h
  · rcases hb with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

/-- `over_list` at `any` (`b = true`) and `all` (`b = false`). -/
theorem over_list_anyAll_spec (hN : «at».ctx.program.exprs.nodes.val = nodes)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (hroom : ListRoom heap)
    (hD : DepthRep nodes heap depths)
    (hrr : ReadRepsRep nodes heap «at».look.reps gv R) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max) {b : Bool}
    (hxb : (x = .any l e ∧ b = true) ∨ (x = .all l e ∧ b = false))
    (hΦ : FrameRep nodes heap «at».place.frame.val Φ)
    (hop : ExprRep nodes «at».place.expr.val x) (hrho : PlaceRep nodes heap «at».rho ⟨Φ, l⟩)
    (hx : ValueRep nodes heap vI.val v) (hv : v.asList? = some ts)
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hg : GatheredRep nodes heap g Ag rs any) (hAg : Exact (Clo T) Ag)
    (hHb : 4 * ts.length + 3 ≤ Hb)
    (hroomR : rs.length + 2 * ts.length + 3 ≤ Usize.max) (hroomA : Ag.size + Sz + 2 ≤ Usize.max) :
    eval.query.astep.lists.over_list heap depths «at» vI g more ⦃ r =>
      OverPost nodes w heap gv R Φ x l e ts g Ag rs T more Hb Sz r ⦄ := by
  have hn30 : ts.length ≤ 2 ^ 30 := hroom.asList_len hx hv
  have hr40 := hroom.1
  obtain ⟨lI, eI, hnode, he⟩ : ∃ lI eI : Usize,
      nodes[«at».place.expr.val]? = some (if b then .Any lI eI else .All lI eI) ∧
      ExprRep nodes eI.val e := by
    rcases hxb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hop with
      | any h _ he => exact ⟨_, _, h, he⟩
    · cases hop with
      | all h _ he => exact ⟨_, _, h, he⟩
  rw [over_list_junction vI g more b (by rw [hN]; exact hnode)]
  obtain ⟨⟨⟨tv, pv⟩, heap1⟩, hep, hG1, -, hpv⟩ := spec_imp_exists
    (element_places_spec hw hn hroom «at».place vI eI hx hv hΦ hop he)
  rw [hep, bind_ok]
  dsimp only at hG1 hpv
  have hrr1 := readRepsRep_mono hG1.1 hrr
  have hg1 := gatheredRep_mono hG1.1 hg
  have hrho1 := placeRep_mono (nodesMono_refl _) hG1.1 hrho
  have hpv' : List.Forall₂ (PlaceRep nodes heap1) (alloc.vec.Vec.deref pv).val
      (elementPlaces x Φ ts e) := by
    rw [s1_deref_val]
    exact hpv
  have hl1 : heap1.cells.val.length ≤ heap.cells.val.length + 3 * ts.length := hG1.2.2.1
  refine spec_bind (anyAll_junction_spec hn hG1.2.1 hrr1 hEx hsz hxb hpin hv hch hrho1 hpv' hg1
    hAg (by omega) (by omega) (Nat.le_trans (by omega) hroomA)) ?_
  rintro ⟨r, heap2, g2⟩ ⟨herr, hok⟩
  dsimp only at herr hok
  simp only [Std.uncurry_apply_pair, spec_ok]
  have hG2 : Grew nodes heap heap2 Hb := by
    cases r with
    | Err q =>
      obtain ⟨rfl, -⟩ := herr q rfl
      exact hG1.mono (by omega)
    | Ok u => exact (hG1.trans (hok u rfl).2.1).mono (by omega)
  refine ⟨hG2, depthRep_extend hG2.1 hD, fun q hq => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨-, hg2, k, π, hk, hng, hpre, hq'⟩ := herr q hq
    rw [s1_deref_val] at hq'
    have hpv2 : List.Forall₂ (PlaceRep nodes heap2) pv.val (elementPlaces x Φ ts e) := by
      obtain ⟨rfl, -⟩ := herr q hq
      exact hpv
    exact ⟨hg2, Or.inr (Or.inr ⟨b, hxb, rfl, k, π, pv.val, hk, hng, hpre, hpv2, hq'⟩)⟩
  · obtain ⟨-, -, C, rs', hgC, hC, hCs, hnd, hrs', -⟩ := hok u hu
    exact ⟨rfl, C, rs', hgC, hC, by omega, hnd, hrs'⟩
  · refine ⟨fun hX => ?_, fun hf => ?_, fun b' hb' => ?_⟩
    · rcases hxb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hX with h | ⟨d, h⟩ | ⟨ty, h⟩ | h <;> cases h
    · rcases hxb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hf
    · have hbb : b' = b := by
        rcases hxb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb' with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
          first | rfl | cases h
      subst hbb
      exact (hok u hu).1

/-- **`over_list`** of `astep/lists.rs`: the rule of a list operator with a body but `map` over the
one list `v` (at `vI`) of its list place, pinned to `v`. -/
theorem over_list_spec (hN : «at».ctx.program.exprs.nodes.val = nodes)
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (hroom : ListRoom heap)
    (hD : DepthRep nodes heap depths) (hE : RaiseEnv «at».ctx w.ctx)
    (hrr : ReadRepsRep nodes heap «at».look.reps gv R) (hEx : ∀ ρ ∈ gv, ARec.Rep w ρ (R ρ))
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    (hX : ListBody x l e) (hΦ : FrameRep nodes heap «at».place.frame.val Φ)
    (hop : ExprRep nodes «at».place.expr.val x) (hrho : PlaceRep nodes heap «at».rho ⟨Φ, l⟩)
    (hx : ValueRep nodes heap vI.val v) (hv : v.asList? = some ts)
    (hpin : ∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hg : GatheredRep nodes heap g Ag rs any) (hAg : Exact (Clo T) Ag)
    (hEw : EwX x l e → EwPrem w A LL «at» nodes heap gv R Φ x l e vI v ts more Hb Sz)
    (hFz : x = .find l e → 6 * (heap.cells.val.length + Hb) + 2 ≤ Usize.max ∧
      3 * (heap.cells.val.length + Hb) ≤ Sz)
    (hHb : 4 * ts.length + 3 ≤ Hb)
    (hroomR : rs.length + 2 * ts.length + 3 ≤ Usize.max) (hroomA : Ag.size + Sz + 2 ≤ Usize.max) :
    eval.query.astep.lists.over_list heap depths «at» vI g more ⦃ r =>
      OverPost nodes w heap gv R Φ x l e ts g Ag rs T more Hb Sz r ⦄ := by
  rcases hX with hX | rfl | rfl | rfl
  · exact over_list_ew_spec hN hn hw hroom hD hrr hEx hX hΦ hop hrho hx hv hpin hch hg hAg
      (hEw hX) (by omega) hroomA
  · exact over_list_find_spec hN hn hw hroom hD hE hrr hEx hsz hΦ hop hrho hx hv hpin hch hg hAg
      (hFz rfl) (by omega) hroomR
  · exact over_list_anyAll_spec hN hn hw hroom hD hrr hEx hsz (Or.inl ⟨rfl, rfl⟩) hΦ hop hrho hx
      hv hpin hch hg hAg hHb hroomR hroomA
  · exact over_list_anyAll_spec hN hn hw hroom hD hrr hEx hsz (Or.inr ⟨rfl, rfl⟩) hΦ hop hrho hx
      hv hpin hch hg hAg hHb hroomR hroomA

end

end Lemma.Link.QueryLists
