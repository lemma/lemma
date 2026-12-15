module
public import Proofs.Query.RustWorldRulesPick
public import Proofs.Query.RustWorldRulesBody

/-! Part C9b of goal 5, run 7: **`body_rules`** (`world.rs`; `MayRead'.listOf`, `body`;
`MayOut.product`, `changing`; `ElemFrom.map`) against `bodyRep`, `bodyReads` and `mapEls`
(QueryRecordJoin.lean, QueryRecord.lean) at the map of the records of the world (`recOf`).

A list operator with a body (`Expr.bodyOp?`) whose list place is `Top` reads the list place and the
body at the unknown element (`bodyPlace`), joins `Top` (and for `product` the record of the body),
and for `map` adds the body at the unknown element to the elements. The heap grows by the pending
thunk of the list and the frame of the unknown element (`thunk_pending_grow`,
`frame_extend_grow`), and for `map` by the pending thunk of the body. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}

/-! ## Sets of thunks -/

/-- A set of ids stands for the thunks of which `E` holds: each id stands for a thunk. -/
def ThunksOf (nodes : List ir.program.Node) (heap : eval.heap.Heap) (s : eval.query.table.IdSet)
    (E : Thunk → Prop) : Prop :=
  ∃ ts, IdSetRep s ts ∧ (∀ i ∈ ts, ∃ t, ThunkRep nodes heap i t) ∧
    ∀ t, E t ↔ ∃ i ∈ ts, ThunkRep nodes heap i t

theorem thunksOf_iff {heap : eval.heap.Heap} {s : eval.query.table.IdSet} {E E' : Thunk → Prop}
    (h : ThunksOf nodes heap s E) (he : ∀ t, E t ↔ E' t) : ThunksOf nodes heap s E' := by
  obtain ⟨ts, hs, ht, hE⟩ := h
  exact ⟨ts, hs, ht, fun t => (he t).symm.trans (hE t)⟩

theorem thunksOf_mono {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap')
    {s : eval.query.table.IdSet} {E : Thunk → Prop} (h : ThunksOf nodes heap s E) :
    ThunksOf nodes heap' s E := by
  obtain ⟨ts, hs, ht, hE⟩ := h
  refine ⟨ts, hs, fun i hi => ?_, fun t => ?_⟩
  · obtain ⟨t, h1⟩ := ht i hi
    exact ⟨t, thunkRep_mono (nodesMono_refl nodes) he h1⟩
  · rw [hE t]
    constructor
    · rintro ⟨i, hi, h1⟩
      exact ⟨i, hi, thunkRep_mono (nodesMono_refl nodes) he h1⟩
    · rintro ⟨i, hi, h1⟩
      obtain ⟨t0, h0⟩ := ht i hi
      have e := thunkRep_fun' i t t0 h1 (thunkRep_mono (nodesMono_refl nodes) he h0)
      subst e
      exact ⟨i, hi, h0⟩

theorem thunksOf_length {heap : eval.heap.Heap} {s : eval.query.table.IdSet} {ts : List Nat}
    (hs : IdSetRep s ts) (ht : ∀ i ∈ ts, ∃ t, ThunkRep nodes heap i t) :
    ts.length ≤ heap.cells.val.length := by
  have h := List.Nodup.length_le_of_subset hs.2.1 (l₂ := List.range heap.cells.val.length)
    (fun i hi => by
      obtain ⟨t, h1⟩ := ht i hi
      exact List.mem_range.mpr (Lists.thunk_lt h1))
  simpa using h

/-- `IdSet::insert` of the id of a thunk. -/
theorem thunksOf_insert {heap : eval.heap.Heap} {s : eval.query.table.IdSet} {E : Thunk → Prop}
    (h : ThunksOf nodes heap s E) {id : Usize} {t : Thunk} (hid : ThunkRep nodes heap id.val t)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.query.table.IdSet.insert s id ⦃ r => ThunksOf nodes heap r.2 (fun t' => E t' ∨ t' = t) ⦄ := by
  obtain ⟨ts, hs, ht, hE⟩ := h
  have hlen := thunksOf_length hs ht
  refine spec_mono (idSet_insert_spec hs id (by omega)) fun r hr' => ?_
  refine ⟨_, hr'.2, fun i hi => ?_, fun t' => ?_⟩
  · split at hi
    · exact ht i hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact ht i hi
      · simp only [List.mem_singleton] at hi; subst hi; exact ⟨t, hid⟩
  · show E t' ∨ t' = t ↔ _
    rw [hE t']
    constructor
    · rintro (⟨i, hi, h1⟩ | rfl)
      · refine ⟨i, ?_, h1⟩
        split
        · exact hi
        · exact List.mem_append_left _ hi
      · refine ⟨id.val, ?_, hid⟩
        split
        · assumption
        · exact List.mem_append_right _ (List.mem_singleton_self _)
    · rintro ⟨i, hi, h1⟩
      split at hi
      · exact Or.inl ⟨i, hi, h1⟩
      · rcases List.mem_append.mp hi with hi | hi
        · exact Or.inl ⟨i, hi, h1⟩
        · simp only [List.mem_singleton] at hi
          subst hi
          exact Or.inr (thunkRep_fun' _ _ _ h1 hid)

/-! ## The node -/

/-- The nodes of a list operator with a body: the list, the body, whether it is `product`, whether
it is `map`. -/
def bodyNode2 : ir.program.Node → Option (Usize × Usize × Bool × Bool)
  | .Map l b => some (l, b, false, true)
  | .Filter l b | .Sort l b _ | .Find l b | .Any l b | .All l b | .Sum l b _ =>
    some (l, b, false, false)
  | .Product l b => some (l, b, true, false)
  | _ => none

theorem bodyNode2_of_expr {i : Nat} {x : Expr} (hx : ExprRep nodes i x) :
    ∃ n, nodes[i]? = some n ∧
      ((x.bodyOp? = none ∧ bodyNode2 n = none) ∨
       ∃ l b ul ub pb mb, x.bodyOp? = some (l, b) ∧ bodyNode2 n = some (ul, ub, pb, mb) ∧
         ExprRep nodes ul.val l ∧ ExprRep nodes ub.val b ∧ (pb = true ↔ x = .product l b) ∧
         (mb = true ↔ x = .map l b)) := by
  cases hx <;> refine ⟨_, by assumption, ?_⟩ <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨_, _, _, _, _, _, rfl, rfl, by assumption, by assumption, by simp, by simp⟩

/-- The rest of `body_rules` once the node is known: the list `l`, the body `b`, whether it is
`product`, whether it is `map` (the text of the translation). -/
def bodyCore (self : eval.query.world.World) (heap : eval.heap.Heap) (pi : eval.outcome.Place)
    (rep : eval.query.table.Rep) (reads : eval.query.table.IdSet) (el : eval.query.world.Elems)
    (l b : Usize) (product map : Bool) :
    Result ((core.result.Result Unit eval.outcome.Place) ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.Rep ×
      eval.query.table.IdSet × eval.query.world.Elems) := do
  let (r, self1, heap1) ←
    eval.query.world.World.rep self heap { pi with expr := l }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b1 ← eval.query.table.Rep.is_top val
    if b1
    then
      let (i, self2) ←
        eval.query.world.World.id self1 { pi with expr := l }
      let (_, reads1) ← eval.query.table.IdSet.insert reads i
      let (lt, heap2) ← eval.cells.thunk_pending heap1 l pi.frame
      let (bf, heap3) ←
        eval.cells.frame_extend heap2 pi.frame pi.expr lt 0#usize
      let (i1, self3) ←
        eval.query.world.World.id self2 { frame := bf, expr := b }
      let (_, reads2) ← eval.query.table.IdSet.insert reads1 i1
      if product
      then
        let (r1, self4, heap4) ←
          eval.query.world.World.rep self3 heap3 { frame := bf, expr := b }
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let rep1 ← eval.query.table.Rep.join rep val1
          let p ← eval.query.table.Parts.empty
          let rep2 ←
            eval.query.table.Rep.join rep1 (eval.query.table.Rep.Top p)
          if map
          then
            let (i2, heap5) ← eval.cells.thunk_pending heap4 b bf
            let (_, is) ← eval.query.table.IdSet.insert el.elems i2
            ok (core.result.Result.Ok (), self4, heap5, rep2, reads2,
              { el with elems := is })
          else ok (core.result.Result.Ok (), self4, heap4, rep2, reads2, el)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame eval.outcome.Place) residual
          ok (r2, self4, heap4, rep, reads2, el)
      else
        let p ← eval.query.table.Parts.empty
        let rep1 ←
          eval.query.table.Rep.join rep (eval.query.table.Rep.Top p)
        if map
        then
          let (i2, heap4) ← eval.cells.thunk_pending heap3 b bf
          let (_, is) ← eval.query.table.IdSet.insert el.elems i2
          ok (core.result.Result.Ok (), self3, heap4, rep1, reads2,
            { el with elems := is })
        else ok (core.result.Result.Ok (), self3, heap3, rep1, reads2, el)
    else ok (core.result.Result.Ok (), self1, heap1, rep, reads, el)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame eval.outcome.Place) residual
    ok (r1, self1, heap1, rep, reads, el)

theorem body_rules_none {self : eval.query.world.World} {heap : eval.heap.Heap}
    {pi : eval.outcome.Place} {rep : eval.query.table.Rep} {reads : eval.query.table.IdSet}
    {el : eval.query.world.Elems} {n : ir.program.Node}
    (hn : self.ctx.program.exprs.nodes.val[pi.expr.val]? = some n) (hb : bodyNode2 n = none) :
    eval.query.world.World.body_rules self heap pi rep reads el =
      ok (core.result.Result.Ok (), self, heap, rep, reads, el) := by
  unfold eval.query.world.World.body_rules
  rw [s1_node_index self.ctx pi n hn, bind_ok]
  cases n <;> simp_all [bodyNode2, eval.query.world.body_op]

theorem body_rules_some {self : eval.query.world.World} {heap : eval.heap.Heap}
    {pi : eval.outcome.Place} {rep : eval.query.table.Rep} {reads : eval.query.table.IdSet}
    {el : eval.query.world.Elems} {n : ir.program.Node} {l b : Usize} {pb mb : Bool}
    (hn : self.ctx.program.exprs.nodes.val[pi.expr.val]? = some n)
    (hb : bodyNode2 n = some (l, b, pb, mb)) :
    eval.query.world.World.body_rules self heap pi rep reads el =
      bodyCore self heap pi rep reads el l b pb mb := by
  unfold eval.query.world.World.body_rules
  rw [s1_node_index self.ctx pi n hn, bind_ok]
  cases n <;> simp only [bodyNode2, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hb <;> simp only [eval.query.world.body_op, bind_ok] <;> rfl

/-! ## The post -/

/-- The places that `body_rules` finishes: the list place, and the body at the unknown element of
`product` of a `Top` list. -/
noncomputable def bodyFin (R : Place → ARec) (π : Place) : List Place :=
  match π.expr.bodyOp? with
  | some (l, b) => ⟨π.frame, l⟩ ::
      (if (R ⟨π.frame, l⟩).rep.isTop ∧ π.expr = .product l b then [bodyPlace π l b] else [])
  | none => []

/-- The places on which `body_rules` stops: the list place or the body at the unknown element. -/
def BodyErr (R : Place → ARec) (π σ : Place) : Prop :=
  ∃ l b, π.expr.bodyOp? = some (l, b) ∧
    (σ = ⟨π.frame, l⟩ ∨ ((R ⟨π.frame, l⟩).rep.isTop = true ∧ σ = bodyPlace π l b))

/-- What `body_rules` gives: `RulePost` for `bodyRep`, `bodyReads`, `bodyFin`, `BodyErr`, and the
elements: on `Ok` those of `E0` and `mapEls`; the families kept. -/
def BodyPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (B : Nat)
    (π : Place) (A0 : ARep) (S0 : Place → Prop) (E0 : Thunk → Prop)
    (el0 : eval.query.world.Elems)
    (q : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.table.Rep × eval.query.table.IdSet × eval.query.world.Elems) : Prop :=
  ∃ ps', StpR nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ B ∧
    (CellsSmall heap0 → CellsSmall q.2.2.1) ∧ q.2.2.2.2.2.families = el0.families ∧
    (q.1 = .Ok () →
      (∃ C, RepRep nodes q.2.2.1 q.2.2.2.1 C ∧
        ARep.Same C (bodyRep (recOf nodes q.2.1 q.2.2.1 ps') π A0)) ∧
      (∀ σ ∈ bodyFin (recOf nodes q.2.1 q.2.2.1 ps') π,
        ∃ a, FinRec nodes q.2.1 q.2.2.1 ps' σ a) ∧
      PlacesOf ps' q.2.2.2.2.1 (fun σ => S0 σ ∨ σ ∈ bodyReads (recOf nodes q.2.1 q.2.2.1 ps') π) ∧
      ThunksOf nodes q.2.2.1 q.2.2.2.2.2.elems
        (fun t => E0 t ∨ t ∈ mapEls (recOf nodes q.2.1 q.2.2.1 ps') π)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Unfin q.2.1 ps' σ ∧
      BodyErr (recOf nodes q.2.1 q.2.2.1 ps') π σ)

/-- The load bound of `body_rules`: two recalls, two places and three cells. -/
def bodyF (g : Nat → Nat) (n : Nat) : Nat := recF g (recF g n + 8) + 2

theorem grows_bodyF {g : Nat → Nat} (hg : Grows g) : Grows (bodyF g) := by
  have hR := grows_recF hg
  refine ⟨fun a b h => ?_, fun n => ?_⟩
  · unfold bodyF
    have := hR.1 (show recF g a + 8 ≤ recF g b + 8 by have := hR.1 h; omega)
    omega
  · unfold bodyF
    have h1 := hR.2 n
    have h2 := hR.2 (recF g n + 8)
    omega

theorem stpR_heap {T : List Key} {W : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps : List Place} {k : Nat} (h : WorldRep nodes heap W w wid ps T)
    (hs : HeapGrow nodes k heap heap') :
    StpR nodes w wid T W heap ps W heap' ps ∧ load W heap' ps ≤ load W heap ps + k :=
  ⟨⟨(Stp.heap h hs).1, recKeep_same rfl⟩, (Stp.heap h hs).2⟩

theorem stpF_heap {T : List Key} {W : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps : List Place} {k : Nat} (h : WorldRep nodes heap W w wid ps T)
    (hs : HeapGrow nodes k heap heap') :
    StpF nodes w wid T W heap ps W heap' ps ∧ load W heap' ps ≤ load W heap ps + k :=
  ⟨StpF.of_stp_same (Stp.heap h hs).1, (Stp.heap h hs).2⟩

theorem mapEls_notTop {R : Place → ARec} {Φ : Frame} {x l b : Expr}
    (hbo : x.bodyOp? = some (l, b)) (ht : (R ⟨Φ, l⟩).rep.isTop = false) :
    mapEls R ⟨Φ, x⟩ = [] := by
  cases x <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hbo <;>
    simp [mapEls]
  obtain ⟨rfl, rfl⟩ := hbo
  simp [ht]

theorem mapEls_notMap {R : Place → ARec} {Φ : Frame} {x l b : Expr}
    (hm : x ≠ .map l b) (hbo : x.bodyOp? = some (l, b)) : mapEls R ⟨Φ, x⟩ = [] := by
  cases x <;> simp only [Expr.bodyOp?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hbo <;>
    simp [mapEls]
  obtain ⟨rfl, rfl⟩ := hbo
  exact absurd rfl hm

theorem mapEls_map {R : Place → ARec} {Φ : Frame} {l b : Expr}
    (ht : (R ⟨Φ, l⟩).rep.isTop = true) :
    mapEls R ⟨Φ, .map l b⟩ = [.pending b (bodyPlace ⟨Φ, .map l b⟩ l b).frame] := by
  simp [mapEls, ht]

theorem natRep_zero : NatRep 0#usize 0 := ⟨rfl, by unfold nameLimit; norm_num⟩

/-- A call that gives `x`, as a spec. -/
theorem spec_eq_ok {α : Type} {m : Result α} {x : α} (h : m = ok x) : m ⦃ r => r = x ⦄ := by
  rw [h]
  exact (spec_ok _).mpr rfl

/-- **`body_rules` once the node is known.** -/
theorem body_core_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {p : eval.outcome.Place} {Φ : Frame} {x l b : Expr} (hp : PlaceRep nodes heap p ⟨Φ, x⟩)
    (hbo : x.bodyOp? = some (l, b)) {ul ub : Usize} (hul : ExprRep nodes ul.val l)
    (hub : ExprRep nodes ub.val b) {pb mb : Bool} (hpb : pb = true ↔ x = .product l b)
    (hmb : mb = true ↔ x = .map l b) {rep : eval.query.table.Rep} {A : ARep}
    (hA : RepRep nodes heap rep A) {reads : eval.query.table.IdSet} {S : Place → Prop}
    (hS : PlacesOf ps reads S) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    (hE : ThunksOf nodes heap el.elems E0)
    (hroom : 6 * bodyF g (load W heap ps) + 3 ≤ Usize.max) :
    bodyCore W heap p rep reads el ul ub pb mb ⦃ BodyPost nodes w wid T W heap ps
      (bodyF g (load W heap ps)) ⟨Φ, x⟩ A S E0 el ⦄ := by
  have hRf := grows_recF hg
  have hBF := grows_bodyF hg
  obtain ⟨L, hL⟩ : ∃ L, load W heap ps = L := ⟨_, rfl⟩
  rw [hL] at hroom ⊢
  have hrL : recF g L + 8 ≤ recF g (recF g L + 8) := by
    have := hRf.2 (recF g L + 8)
    unfold recF at this ⊢
    omega
  have hBF1 : recF g (recF g L + 8) + 2 ≤ bodyF g L := le_refl _
  have hlp : PlaceRep nodes heap { p with expr := ul } ⟨Φ, l⟩ := ⟨hp.1, hul⟩
  unfold bodyCore
  have hroom1 : recF g (load W heap ps) + 2 ≤ Usize.max := by rw [hL]; omega
  step with rep_R hR hw h hlp hroom1 as ⟨r, W1, heap1, ps1, hS1, hmem1, hl1, hok1, herr1, hcs1⟩
  rw [hL] at hl1
  have hc1 : heap1.cells.val.length + ps1.length ≤ load W1 heap1 ps1 := by unfold load; omega
  cases r with
  | Err e =>
    obtain ⟨rfl, hu1⟩ := herr1 _ rfl
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    refine ⟨ps1, hS1, le_trans hl1 (by omega), hcs1, rfl, fun h => (nomatch h), fun e' he' => ?_⟩
    injection he' with he'
    subst he'
    exact ⟨⟨Φ, l⟩, heapExtends_place hS1.1.ext hlp, hu1, l, b, hbo, Or.inl rfl⟩
  | Ok val =>
    obtain ⟨a, hra, hFa⟩ := hok1 val rfl
    rw [branch_ok', bind_ok]
    dsimp only
    have hnd1 := hS1.1.rep.table.2.1
    have hRa1 : recOf nodes W1 heap1 ps1 ⟨Φ, l⟩ = a := recOf_eq hnd1 hFa
    step with rep_is_top_spec hra as ⟨bt, hbt⟩
    by_cases hbtt : bt = true
    swap
    · have hbf : bt = false := by simpa using hbtt
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
      have hntop : a.rep.isTop = false := by
        cases e : a.rep.isTop
        · rfl
        · exact absurd (hbt.mpr ((isTop_iff _).mp e)) hbtt
      have hntop' : (recOf nodes W1 heap1 ps1 ⟨Φ, l⟩).rep.isTop = false := by rw [hRa1]; exact hntop
      refine ⟨ps1, hS1, le_trans hl1 (by omega), hcs1, rfl, fun _ => ⟨⟨A, repRep_mono hS1.1.ext hA, ?_⟩, ?_, ?_, ?_⟩,
        fun e he => (nomatch he)⟩
      · simp only [bodyRep, hbo, hntop', Bool.false_eq_true, ↓reduceIte]
        exact ARep.Same.refl _
      · intro σ hσ
        simp only [bodyFin, hbo, hntop', Bool.false_eq_true, false_and, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false] at hσ
        subst hσ
        exact ⟨a, hFa⟩
      · exact placesOf_iff (placesOf_mono hS1.1.pre hS) (fun σ => by
          simp [bodyReads, hbo, hntop'])
      · exact thunksOf_iff (thunksOf_mono hS1.1.ext hE) (fun t => by
          simp [mapEls_notTop hbo hntop'])
    · simp only [hbtt, ↓reduceIte]
      have htop : a.rep.isTop = true := (isTop_iff _).mpr (hbt.mp hbtt)
      -- the list place
      have hlp1 : PlaceRep nodes heap1 { p with expr := ul } ⟨Φ, l⟩ :=
        placeRep_mono (nodesMono_refl nodes) hS1.1.ext hlp
      step with id_R hwe hS1.1.wf hS1.1.rep hlp1 (by omega) as ⟨i, W2, ps2, hS2, hi2, hl2⟩
      have hc2 : heap1.cells.val.length + kidsSum heap1 heap1.cells.val.length + ps2.length ≤
          load W2 heap1 ps2 := by unfold load; omega
      step with placesOf_insert (placesOf_mono (hS1.1.pre.trans hS2.1.pre) hS) hi2 (by omega)
        as ⟨u1, reads1, hrd1⟩
      have hΦ1 : FrameRep nodes heap1 p.frame.val Φ := frameRep_mono (nodesMono_refl nodes) hS1.1.ext hp.1
      obtain ⟨lt0, heap20, e2, hg2, hcs2g, hlt⟩ := thunk_pending_grow hwe hS2.1.wf (by omega) hul hΦ1
      step with spec_eq_ok e2 as ⟨lt, heap2, h2a, h2b⟩
      subst h2a h2b
      have hg2c := hg2.2.2
      have hΦ2 : FrameRep nodes heap2 p.frame.val Φ := frameRep_mono (nodesMono_refl nodes) hg2.1 hΦ1
      obtain ⟨bf0, heap30, e3, hg3, hcs3g, hbf⟩ := frame_extend_grow hwe hg2.2.1 (by omega) hΦ2 hp.2
        hlt natRep_zero
      step with spec_eq_ok e3 as ⟨bf, heap3, h3a, h3b⟩
      subst h3a h3b
      obtain ⟨hS3, hl3⟩ := stpR_heap hS2.1.rep (hg2.trans hg3)
      have hcs3 : CellsSmall heap → CellsSmall heap3 := fun x => hcs3g (hcs2g (hcs1 x))
      have hbp : PlaceRep nodes heap3 { frame := bf, expr := ub } (bodyPlace ⟨Φ, x⟩ l b) := ⟨hbf, hub⟩
      have hc3 : heap3.cells.val.length + ps2.length ≤ load W2 heap3 ps2 := by unfold load; omega
      step with id_R hwe hS3.1.wf hS3.1.rep hbp (by omega) as ⟨i1, W3, ps3, hS4, hi3, hl4⟩
      have hc4 : heap3.cells.val.length + ps3.length ≤ load W3 heap3 ps3 := by unfold load; omega
      step with placesOf_insert (placesOf_mono hS4.1.pre hrd1) hi3 (by omega) as ⟨u2, reads2, hrd2⟩
      have hS13 : StpR nodes w wid T W heap ps W3 heap3 ps3 := ((hS1.trans hS2).trans hS3).trans hS4
      have hL3 : load W3 heap3 ps3 ≤ recF g L + 8 := by omega
      have hnd3 := hS13.1.rep.table.2.1
      obtain ⟨hFa3, hRa3⟩ := recOf_stable (hS2.trans (hS3.trans hS4)).keepsR
        (hS2.trans (hS3.trans hS4)).1.ext (hS2.trans (hS3.trans hS4)).1.pre hnd1 hnd3 hFa
      rw [hRa1] at hRa3
      by_cases hpbt : pb = true
      · -- `product`
        have hxp := hpb.mp hpbt
        have hmbf : mb = false := by
          cases e : mb
          · rfl
          · have := hmb.mp e; rw [hxp] at this; cases this
        simp only [hpbt, ↓reduceIte]
        step with rep_R hR hS13.1.wf hS13.1.rep hbp (by
            have := hRf.1 hL3
            omega) as ⟨r1, W4, heap4, ps4, hS5, hmem5, hl5, hok5, herr5, hcs5⟩
        have hL4 : load W4 heap4 ps4 ≤ bodyF g L := by
          have := hRf.1 hL3
          unfold bodyF; omega
        have hc5 : heap4.cells.val.length + ps4.length ≤ load W4 heap4 ps4 := by unfold load; omega
        have hS15 := hS13.trans hS5
        cases r1 with
        | Err e =>
          obtain ⟨rfl, hu5⟩ := herr5 _ rfl
          rw [branch_err', bind_ok]
          simp only [from_residual_err', bind_ok, spec_ok]
          refine ⟨ps4, hS15, hL4, fun x => hcs5 (hcs3 x), rfl, fun h => (nomatch h), fun e' he' => ?_⟩
          injection he' with he'
          subst he'
          have hnd4 := hS15.1.rep.table.2.1
          obtain ⟨-, hRa4⟩ := recOf_stable hS5.keepsR hS5.1.ext hS5.1.pre hnd3 hnd4 hFa3
          rw [hRa3] at hRa4
          exact ⟨_, heapExtends_place hS5.1.ext hbp, hu5, l, b, hbo, Or.inr ⟨by rw [hRa4]; exact htop,
            rfl⟩⟩
        | Ok val1 =>
          obtain ⟨a1, hra1, hFa1⟩ := hok5 val1 rfl
          rw [branch_ok', bind_ok]
          dsimp only
          have hnd4 := hS15.1.rep.table.2.1
          obtain ⟨hFa4, hRa4⟩ := recOf_stable hS5.keepsR hS5.1.ext hS5.1.pre hnd3 hnd4 hFa3
          rw [hRa3] at hRa4
          have hRb4 : recOf nodes W4 heap4 ps4 (bodyPlace ⟨Φ, x⟩ l b) = a1 := recOf_eq hnd4 hFa1
          have hA4 := repRep_mono hS15.1.ext hA
          have hszA := repSize_le hA4
          have hsz1 := repSize_le hra1
          step with rep_join_spec eqvV (eqvV_iff hS15.1.wf) hA4 hra1 (by omega)
            as ⟨rep1, C1, hC1, hC1s⟩
          step with parts_empty_spec nodes heap4 as ⟨pp, hpp⟩
          have hszC := repSize_le hC1
          step with rep_join_spec eqvV (eqvV_iff hS15.1.wf) hC1 (top_empty_rep hpp)
            (by rw [topR_size]; omega) as ⟨rep2, C2, hC2, hC2s⟩
          simp only [hmbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
          refine ⟨ps4, hS15, hL4, fun x => hcs5 (hcs3 x), rfl, fun _ => ⟨⟨C2, hC2, ?_⟩, ?_, ?_, ?_⟩, fun e he => (nomatch he)⟩
          · have e1 : bodyRep (recOf nodes W4 heap4 ps4) ⟨Φ, x⟩ A =
                ARep.join eqvV (ARep.join eqvV A a1.rep) topR := by
              simp only [bodyRep, hbo, hRa4, htop, hRb4, ↓reduceIte]
              simp only [hxp, ↓reduceIte]
            rw [e1]
            exact ARep.Same.trans' hC2s (ARep.Same.join' eqvV hC1s (ARep.Same.refl _))
          · intro σ hσ
            have hbf : bodyFin (recOf nodes W4 heap4 ps4) ⟨Φ, x⟩ = [⟨Φ, l⟩, bodyPlace ⟨Φ, x⟩ l b] := by
              simp only [bodyFin, hbo, hRa4, htop, true_and]
              simp only [hxp, ↓reduceIte]
            rw [hbf] at hσ
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
            rcases hσ with rfl | rfl
            · exact ⟨a, hFa4⟩
            · exact ⟨a1, hFa1⟩
          · refine placesOf_iff (placesOf_mono hS5.1.pre hrd2) (fun σ => ?_)
            simp only [bodyReads, hbo, hRa4, htop, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false, or_assoc]
          · refine thunksOf_iff (thunksOf_mono hS15.1.ext hE) (fun t => ?_)
            rw [mapEls_notMap (fun hm => by rw [hxp] at hm; cases hm) hbo]
            simp
      · have hpbf : pb = false := by simpa using hpbt
        simp only [hpbf, Bool.false_eq_true, ↓reduceIte]
        have hxp : x ≠ .product l b := fun hx => absurd (hpb.mpr hx) hpbt
        have hA3 := repRep_mono hS13.1.ext hA
        have hszA := repSize_le hA3
        step with parts_empty_spec nodes heap3 as ⟨pp, hpp⟩
        step with rep_join_spec eqvV (eqvV_iff hS13.1.wf) hA3 (top_empty_rep hpp)
          (by rw [topR_size]; omega) as ⟨rep1, C1, hC1, hC1s⟩
        have hBL3 : load W3 heap3 ps3 + 2 ≤ bodyF g L := by unfold bodyF; omega
        have e1 : bodyRep (recOf nodes W3 heap3 ps3) ⟨Φ, x⟩ A = ARep.join eqvV A topR := by
          simp only [bodyRep, hbo, hRa3, htop, ↓reduceIte]
          simp only [hxp, ↓reduceIte]
        have hfin : ∀ σ ∈ bodyFin (recOf nodes W3 heap3 ps3) ⟨Φ, x⟩,
            ∃ a, FinRec nodes W3 heap3 ps3 σ a := by
          intro σ hσ
          simp only [bodyFin, hbo, hRa3, htop, hxp, and_false, ↓reduceIte, List.mem_cons,
            List.not_mem_nil, or_false] at hσ
          subst hσ
          exact ⟨a, hFa3⟩
        have hrd : PlacesOf ps3 reads2 (fun σ => S σ ∨
            σ ∈ bodyReads (recOf nodes W3 heap3 ps3) ⟨Φ, x⟩) := by
          refine placesOf_iff hrd2 (fun σ => ?_)
          simp only [bodyReads, hbo, hRa3, htop, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc]
        by_cases hmbt : mb = true
        · have hxm := hmb.mp hmbt
          subst hxm
          simp only [hmbt, ↓reduceIte]
          have hbf3 : FrameRep nodes heap3 bf.val (bodyPlace ⟨Φ, .map l b⟩ l b).frame := hbf
          obtain ⟨i20, heap40, e4, hg4, hcs4g, hi2t⟩ := thunk_pending_grow hwe hS13.1.wf (by omega) hub hbf3
          step with spec_eq_ok e4 as ⟨i2, heap4, h4a, h4b⟩
          subst h4a h4b
          obtain ⟨hS6, hl6⟩ := stpR_heap hS13.1.rep hg4
          have hc6 : heap4.cells.val.length ≤ load W3 heap4 ps3 := by unfold load; omega
          have hE4 := thunksOf_mono (heapExtends_trans hS13.1.ext hg4.1) hE
          step with thunksOf_insert hE4 hi2t (by omega) as ⟨u3, is, his⟩
          have hS16 := hS13.trans hS6
          have hnd6 := hS16.1.rep.table.2.1
          have hFa6 := (recOf_stable hS6.keepsR hS6.1.ext hS6.1.pre hnd3 hnd6 hFa3).1
          have hRa6 : recOf nodes W3 heap4 ps3 ⟨Φ, l⟩ = a := recOf_eq hnd6 hFa6
          have hxp' : (Expr.map l b) ≠ .product l b := by intro e; cases e
          refine ⟨ps3, hS16, le_trans hl6 (by omega), fun x => hcs4g (hcs3 x), rfl, fun _ => ⟨⟨C1, repRep_mono hg4.1 hC1, ?_⟩, ?_, ?_, ?_⟩,
            fun e he => (nomatch he)⟩
          · have e6 : bodyRep (recOf nodes W3 heap4 ps3) ⟨Φ, .map l b⟩ A =
                ARep.join eqvV A topR := by
              simp only [bodyRep, hbo, hRa6, htop, ↓reduceIte]
              simp only [hxp', ↓reduceIte]
            rw [e6]; exact hC1s
          · intro σ hσ
            simp only [bodyFin, hbo, hRa6, htop, hxp', and_false, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at hσ
            subst hσ
            exact ⟨a, hFa6⟩
          · refine placesOf_iff hrd2 (fun σ => ?_)
            simp only [bodyReads, hbo, hRa6, htop, ↓reduceIte, List.mem_cons, List.not_mem_nil,
              or_false, or_assoc]
          · rw [mapEls_map (by rw [hRa6]; exact htop)]
            exact thunksOf_iff his (fun t => by simp)
        · have hmbf : mb = false := by simpa using hmbt
          have hxm : x ≠ .map l b := fun hx => absurd (hmb.mpr hx) hmbt
          simp only [hmbf, Bool.false_eq_true, ↓reduceIte, spec_ok]
          refine ⟨ps3, hS13, le_trans (Nat.le_add_right _ 2) hBL3, hcs3, rfl, fun _ => ⟨⟨C1, hC1, ?_⟩, hfin, hrd, ?_⟩,
            fun e he => (nomatch he)⟩
          · rw [e1]; exact hC1s
          · exact thunksOf_iff (thunksOf_mono hS13.1.ext hE) (fun t => by
              simp [mapEls_notMap hxm hbo])

theorem mapEls_none {R : Place → ARec} {Φ : Frame} {x : Expr} (hbo : x.bodyOp? = none) :
    mapEls R ⟨Φ, x⟩ = [] := by
  cases x <;> simp_all [Expr.bodyOp?, mapEls]

/-- **`body_rules`** (`MayOut` of the list operators with a body; `MayRead'.body`): `bodyRep`, the
reads `bodyReads`, the places `bodyFin` finished and the elements `mapEls`; on `Err`, the list place
or the body at the unknown element, not finished. -/
theorem body_rules_R (hR : RecallFSpec nodes w wid g) (hg : Grows g) (hwe : WfExprs nodes)
    {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hN : W.ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap)
    (h : WorldRep nodes heap W w wid ps T) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) {rep : eval.query.table.Rep} {A : ARep}
    (hA : RepRep nodes heap rep A) {reads : eval.query.table.IdSet} {S : Place → Prop}
    (hS : PlacesOf ps reads S) {el : eval.query.world.Elems} {E0 : Thunk → Prop}
    (hE : ThunksOf nodes heap el.elems E0)
    (hroom : 6 * bodyF g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.body_rules W heap p rep reads el ⦃ BodyPost nodes w wid T W heap ps
      (bodyF g (load W heap ps)) π A S E0 el ⦄ := by
  obtain ⟨Φ, x⟩ := π
  obtain ⟨n, hn, hcase⟩ := bodyNode2_of_expr hp.2
  rcases hcase with ⟨hbo, hb⟩ | ⟨l, b, ul, ub, pb, mb, hbo, hb, hul, hub, hpb, hmb⟩
  · rw [body_rules_none (hN ▸ hn) hb, spec_ok]
    refine ⟨ps, StpR.refl hw h, (grows_bodyF hg).2 _, id, rfl,
      fun _ => ⟨⟨A, hA, ?_⟩, ?_, ?_, ?_⟩, fun e he => (nomatch he)⟩
    · simp only [bodyRep, hbo]; exact ARep.Same.refl _
    · simp [bodyFin, hbo]
    · exact placesOf_iff hS (fun σ => by simp [bodyReads, hbo])
    · exact thunksOf_iff hE (fun t => by simp [mapEls_none (R := recOf nodes W heap ps) (Φ := Φ) hbo])
  · rw [body_rules_some (hN ▸ hn) hb]
    exact body_core_R hR hg hwe hw h hp hbo hul hub hpb hmb hA hS hE hroom

end Lemma.Link.QueryWorld
