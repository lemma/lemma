module
public import Proofs.Query.RustWorldGlobalWalk

/-! Part C9d of goal 5: what reading a unit along a path reads (`World::unit_reads_of`): a `wild`
walk to the instances at the keys that match the key of the unit, the size of the unit at each, and
the lists of rows read on the way (`UnitReads`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## `UnitReads` by the states of a walk -/

/-- What a state of a walk to the unit reads: what the way to its instance reads, and the size of
the unit `(ml, ul)` there. -/
abbrev UnitP (ml ul : Nat) : Instance → (Place → Prop) → Instance → Place → Prop :=
  fun I B _ ρ => B ρ ∨ ρ = ⟨I.sizeFrame, .sizeOf ml ul⟩

/-- `UnitReads` by the states of a `wild` walk along the key of the unit and the lists it read. -/
theorem unitReads_iff {nodes : List ir.program.Node} {w : World} {heap : eval.heap.Heap}
    {ps : List Place} {R : Key} {L : List eval.query.world.Reached}
    (hc : AtKeyW nodes w heap ps true R L) (ml ul : Nat) (z : Int) (ρ : Place) :
    (∃ rs, UnitReads w (R, ml, ul, z) rs ∧ ρ ∈ rs) ↔ LRd w true R R.length ρ ∨
      ∃ x ∈ L, ∃ I, InstanceRep nodes heap x.«instance».val I ∧
        (Holds ps x.reads ρ ∨ ρ = ⟨I.sizeFrame, .sizeOf ml ul⟩) := by
  constructor
  · rintro ⟨rs', h, hρ⟩
    cases h with
    | @size f κ I rs hκ hA =>
      rcases List.mem_append.mp hρ with hρ | hρ
      · obtain ⟨x, hx, hxI, hh⟩ := hc.2.2 I ρ ⟨κ, rs, hκ, hA, hρ⟩
        exact Or.inr ⟨x, hx, I, hxI, Or.inl hh⟩
      · obtain ⟨x, hx, hxI⟩ := hc.1.2.2 I ⟨κ, rs, hκ, hA⟩
        exact Or.inr ⟨x, hx, I, hxI, Or.inr (List.mem_singleton.mp hρ)⟩
    | @list f κ q rest I rs l j D m hq hκ hA hD hm hr =>
      refine Or.inl ⟨q, l, j, rest, κ, I, rs, D, m, hq, ?_, hκ, hA, hD, hm, hr, ?_⟩
      · have := congrArg List.length hq
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      · rcases List.mem_append.mp hρ with hρ | hρ
        · exact Or.inl hρ
        · exact Or.inr (List.mem_singleton.mp hρ)
  · rintro (⟨q, l, j, rest, κ, I, rs, D, m, hq, -, hκ, hA, hD, hm, hr, hρ⟩ |
      ⟨x, hx, I, hxI, hρ⟩)
    · refine ⟨_, UnitReads.list (f := (R, ml, ul, z)) hq hκ hA hD hm hr, ?_⟩
      rcases hρ with hρ | rfl
      · exact List.mem_append_left _ hρ
      · exact List.mem_append_right _ (List.mem_singleton_self _)
    · rcases hρ with hρ | rfl
      · obtain ⟨J, hJ, hq⟩ := hc.2.1 x hx
        rw [← Lists.instanceFun hxI _ hJ] at hq
        obtain ⟨κ, rs, hκ, hA, hρ'⟩ := hq ρ hρ
        exact ⟨_, UnitReads.size (f := (R, ml, ul, z)) hκ hA, List.mem_append_left _ hρ'⟩
      · obtain ⟨J, hJ, κ, rs, hκ, hA⟩ := hc.1.2.1 x hx
        rw [← Lists.instanceFun hxI _ hJ] at hA
        exact ⟨_, UnitReads.size (f := (R, ml, ul, z)) hκ hA,
          List.mem_append_right _ (List.mem_singleton_self _)⟩

/-! ## The loop of `unit_reads_of` -/

/-- The invariant of the loop of `unit_reads_of`. -/
abbrev UnitLoopInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (states : List eval.query.world.Reached) (out0 : eval.query.table.IdSet) (ml ul : Nat)
    (q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet × Usize) : Prop :=
  ∃ ps', q.2.2.2.val ≤ states.length ∧ Stp nodes w wid T W0 heap0 ps0 q.1 q.2.1 ps' ∧
    load q.1 q.2.1 ps' ≤ load W0 heap0 ps0 + 3 * q.2.2.2.val ∧ ReadsOk ps' q.2.2.1 ∧
    (∀ ρ, Holds ps' q.2.2.1 ρ ↔ Holds ps0 out0 ρ ∨
      SQ nodes heap0 ps0 states (UnitP ml ul) q.2.2.2.val J0 ρ) ∧
    (CellsSmall heap0 → CellsSmall q.2.1)

/-- What the loop of `unit_reads_of` gives. -/
abbrev UnitLoopDone (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (states : List eval.query.world.Reached) (out0 : eval.query.table.IdSet) (ml ul : Nat)
    (r : WTup (eval.heap.Heap × eval.query.table.IdSet)) : Prop :=
  ∃ (W' : eval.query.world.World) (heap' : eval.heap.Heap) (out : eval.query.table.IdSet)
    (ps' : List Place), r = tup W' (heap', out) ∧ Stp nodes w wid T W0 heap0 ps0 W' heap' ps' ∧
    load W' heap' ps' ≤ load W0 heap0 ps0 + 3 * states.length ∧ ReadsOk ps' out ∧
    (∀ ρ, Holds ps' out ρ ↔ Holds ps0 out0 ρ ∨
      SQ nodes heap0 ps0 states (UnitP ml ul) states.length J0 ρ) ∧
    (CellsSmall heap0 → CellsSmall heap')

/-- **The loop of `unit_reads_of`**: what each state reads, and the size of the unit at its
instance. -/
theorem unit_loop_spec {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    (hwe : WfExprs nodes) {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} (hw0 : WfHeap nodes heap0) (h0 : WorldRep nodes heap0 W0 w wid ps0 T)
    {states : alloc.vec.Vec eval.query.world.Reached}
    (hst : ∀ x ∈ states.val, ∃ I, InstanceRep nodes heap0 x.«instance».val I)
    (hsr : ReadsAll ps0 states.val) {out0 : eval.query.table.IdSet} (hout : ReadsOk ps0 out0)
    {expr : Usize} {ml ul : Nat} (hex : ExprRep nodes expr.val (.sizeOf ml ul))
    (hroom : 3 * (load W0 heap0 ps0 + 3 * states.val.length) + 8 ≤ Usize.max) :
    eval.query.world.World.unit_reads_of_loop W0 heap0 states out0 expr 0#usize ⦃
      UnitLoopDone nodes w wid T W0 heap0 ps0 states.val out0 ml ul ⦄ := by
  unfold eval.query.world.World.unit_reads_of_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet × Usize =>
      states.val.length + 1 - q.2.2.2.val)
    (inv := UnitLoopInv nodes w wid T W0 heap0 ps0 states.val out0 ml ul)
  · rintro ⟨W1, heap1, out, i⟩ ⟨ps1, hi, hS1, hl1, hout1, hh1, hsm1⟩
    dsimp only at hi hS1 hl1 hout1 hh1 hsm1 ⊢
    unfold eval.query.world.World.unit_reads_of_loop.body
    have hL1 : heap1.cells.val.length + ps1.length ≤ load W1 heap1 ps1 := by unfold load; omega
    have hp01 : ps0.length ≤ ps1.length := hS1.pre.length_le
    by_cases hlt : i < alloc.vec.Vec.len states
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < states.val.length := by simpa using hlt
      obtain ⟨x, hx⟩ : ∃ x, states.val[i.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hx, bind_ok]
      have hxm : x ∈ states.val := List.mem_of_getElem? hx
      obtain ⟨I, hI0⟩ := hst x hxm
      have hI1 := gv_instanceRep_ext hS1.ext hI0
      obtain ⟨frame, heap2, hfr, hst2, hfrr⟩ := make_frame_step (o := none) (ol := none) hwe hS1.wf
        (by omega) hI1 trivial
      have hsm2 := make_frame_small (o := none) (ol := none) hwe hS1.wf (by omega) hI1 trivial hfr
      rw [hfr, bind_ok]
      obtain ⟨hS2, hl2⟩ := Stp.heap hS1.rep hst2
      obtain ⟨xs, hxs, hxl⟩ := hout1
      obtain ⟨ys, hys, hyl⟩ := hsr x hxm
      have hxlen := readsOk_length hxs hxl
      have hylen := readsOk_length hys hyl
      refine spec_bind (idSet_insert_all_spec hxs hys (by omega)) ?_
      rintro ⟨b, out1⟩ ⟨-, hout1'⟩
      have hp : PlaceRep nodes heap2 { frame := frame, expr := expr }
          ⟨I.sizeFrame, .sizeOf ml ul⟩ := ⟨hfrr, hex⟩
      have hL2 : heap2.cells.val.length + ps1.length ≤ load W1 heap2 ps1 := by unfold load; omega
      step with id_walk hwe hst2.2.1 hS2.rep hp (by omega) as ⟨sid, W3, ps3, hS3, hid, hps3, hl3⟩
      have hzl : (idUnion xs ys).length ≤ xs.length + ys.length := idUnion_length
      refine spec_bind (idSet_insert_spec hout1' sid (by omega)) ?_
      rintro ⟨b2, out2⟩ ⟨-, hout2⟩
      obtain ⟨i2, hi2e, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      rw [hi2e]
      show (do let i2 ← (ok i2 : Result Usize); ok (cont (W3, heap2, out2, i2))) ⦃ _ ⦄
      rw [bind_ok, spec_ok]
      have hp13 : ps1 <+: ps3 := hS3.pre
      have hp03 : ps0 <+: ps3 := hS1.pre.trans hp13
      refine ⟨⟨ps3, show i2.val ≤ _ by omega, hS1.trans (hS2.trans hS3),
        show load W3 heap2 ps3 ≤ _ by rw [hi2']; omega, ⟨_, hout2, ?_⟩, ?_,
        fun h => hsm2 (hsm1 h)⟩, show _ - i2.val < _ by omega⟩
      · intro y hy
        have hy' : y ∈ idUnion xs ys ∨ y = sid.val := by
          split at hy
          · exact Or.inl hy
          · simpa using hy
        rcases hy' with hy' | rfl
        · rcases mem_idUnion.mp hy' with hy' | hy'
          · exact lt_of_lt_of_le (hxl y hy') hp13.length_le
          · exact lt_of_lt_of_le (hyl y hy') hp03.length_le
        · exact (List.getElem?_eq_some_iff.mp hid).1
      · intro ρ
        rw [hi2', holds_ins hout1' hout2 hid, holds_idUnion hxs hys hout1',
          holds_iff hp13 ⟨xs, hxs, hxl⟩, holds_iff hp03 ⟨ys, hys, hyl⟩, hh1 ρ, sq_succ hx hI0]
        tauto
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : i.val = states.val.length := by
        have : ¬ i.val < states.val.length := by simpa using hlt
        omega
      refine ⟨W1, heap1, out, ps1, rfl, hS1, by rw [← hie]; exact hl1, hout1, fun ρ => ?_, hsm1⟩
      rw [← hie]
      exact hh1 ρ
  · refine ⟨ps0, by simp, Stp.refl hw0 h0, by simp, hout, fun ρ => ?_, id⟩
    exact ⟨Or.inl, fun h => h.elim id (fun h' => absurd h' sq_zero)⟩

/-! ## `unit_reads_of` -/

/-- What `World::unit_reads_of` gives. -/
def UnitOut (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (R : Key)
    (ml ul : Nat) (B : Nat)
    (r : core.result.Result eval.query.table.IdSet eval.outcome.Place × eval.query.world.World ×
      eval.heap.Heap) : Prop :=
  ∃ ps', Stp nodes w wid T W heap ps r.2.1 r.2.2 ps' ∧ load r.2.1 r.2.2 ps' ≤ B ∧
    (CellsSmall heap → CellsSmall r.2.2) ∧
    match r.1 with
    | .Ok out => ReadsOk ps' out ∧
        ∀ z ρ, Holds ps' out ρ ↔ ∃ rs, UnitReads w (R, ml, ul, z) rs ∧ ρ ∈ rs
    | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ WalkDem w (ToUnit R) σ ∧ Unfin r.2.1 ps' σ

/-- **`World::unit_reads_of`**: the places that reading the unit `(ml, ul)` along the key `R` reads
(`UnitReads`, at every `z`), or a place on the way that is not finished (`WalkDem` to `ToUnit R`).
The key has no position `0` (the keys of sites have none), and the program has the node of the
size. -/
theorem unit_reads_of_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) {key : Usize} {R : Key}
    (hp : PathRep heap key.val R) (hz : Segment.position 0 ∉ R) {m u : Usize} {ml ul : Nat}
    (hm : NatRep m ml) (hu : NatRep u ul) (hex : ∃ i, ExprRep nodes i (.sizeOf ml ul))
    (hroom : 12 * walkG g (load W heap ps) + 8 ≤ Usize.max) :
    eval.query.world.World.unit_reads_of W heap key m u ⦃
      UnitOut nodes w wid T W heap ps R ml ul (4 * walkG g (load W heap ps)) ⦄ := by
  unfold eval.query.world.World.unit_reads_of
  step with walk_spec E hg hK hwe hc hreq hw h hp (wild := true) (fun _ => hz) (by omega) as
    ⟨r, W1, heap1, hpost⟩
  obtain ⟨ps1, hS1, hl1, hsm1, hres⟩ := hpost
  cases r with
  | Err q =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    exact ⟨ps1, hS1, by omega, hsm1, hres⟩
  | Ok val =>
    rw [branch_ok', bind_ok]
    obtain ⟨states, out0⟩ := val
    obtain ⟨hat, hout0, hlr, hsl⟩ := hres
    dsimp only at hS1 hl1 hat hout0 hlr hsl ⊢
    have hex' : ∃ i, ExprRep W1.ctx.program.exprs.nodes.val i (.sizeOf ml ul) := by
      rw [hS1.ctx, ← hc.nodes]; exact hex
    refine spec_bind (size_of_expr_rep (hS1.ctx ▸ hc.agree.tables) hm hu hex') ?_
    intro expr hexpr
    rw [hS1.ctx, ← hc.nodes] at hexpr
    have hL1 : heap1.cells.val.length ≤ load W1 heap1 ps1 := by unfold load; omega
    have hst : ∀ x ∈ states.val, ∃ I, InstanceRep nodes heap1 x.«instance».val I := fun x hx => by
      obtain ⟨J, hJ, -⟩ := hat.1.2.1 x hx
      exact ⟨J, hJ⟩
    refine spec_bind (unit_loop_spec hwe hS1.wf hS1.rep hst hat.1.1 hout0 hexpr (by omega)) ?_
    rintro _ ⟨W2, heap2, out, ps2, rfl, hS2, hl2, hout, hh, hsm2⟩
    show (ok (core.result.Result.Ok out, W2, heap2) : Result _) ⦃ _ ⦄
    rw [spec_ok]
    refine ⟨ps2, hS1.trans hS2, show load W2 heap2 ps2 ≤ _ by omega, fun h => hsm2 (hsm1 h), hout,
      fun z ρ => ?_⟩
    rw [hh ρ, unitReads_iff hat ml ul z ρ, hlr, sq_all]

end Lemma.Link.QueryWorld
