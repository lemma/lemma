module
public import Proofs.Query.RustWorldDemand

/-! Part C9a of goal 5, continued: `World::canonicalize` of `engine/src/core/eval/query/world.rs` against
the loop of the model (`Loop`, `Done` of `Proofs/QueryDemandRunLoop.lean`).

The loop of the Rust is at a state `(start, cur, swaps)` of the loop of the model from the place
`ρ` of `id`: `Loop w T 0 ρ start π` with `cur` the place `π`, under the table `T` of the roots met
so far; its swaps `ks` give `π` from `ρ` (`canonOf`) and are swaps of roots of one class
(`SwapsOk`). Each turn meets the first root after `start` (`first_root`), whose class `class_root`
puts in the table, and moves `start` past its representative, swapping the root for it when they
differ (`Renamer::place`); it ends when no root is after `start` (`Done`), and stops with the place
of the walk to the root that `class_root` needs (`Asked.walk`).

`Renamer::place` and `all_below` (part C4) are used by their proven specs (`place_spec`,
`all_below_spec`, with `allBelow_of_oP`); what the model gives at a state of the loop of a place asked
for (`CanonModel`: the facts of `state_panics`, `run_query`, `run_must`) is a premise over a set `G`
of tables that a turn keeps. The room is explicit: `g` bounds the growth of the load by the walk and
of the cells held by new cells (`KidsSpec`), and the loop turns at most `|path ρ| + 1` times. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## The loop of the model -/

/-- A turn of the loop at the end of a run of it. -/
theorem loop_snoc {w : World} {T : List Key} {s0 s n : Nat} {ρ π : Place}
    (h : Loop w T s0 ρ s π) (hf : FirstRoot (Place.path π) s n)
    (hs : Sited w ((Place.path π).take n)) (hin : InT w T ((Place.path π).take n))
    (hb : firstMet w T ((Place.path π).take n) ≠ (Place.path π).take n →
      oP (Below ((Place.path π).take n) ((Place.path π).take n)) π) :
    Loop w T s0 ρ (firstMet w T ((Place.path π).take n)).length
      (next (firstMet w T) ((Place.path π).take n) π) := by
  induction h with
  | refl => exact .step hf hs hin hb .refl
  | step hf' hs' hin' hb' _ ih => exact .step hf' hs' hin' hb' (ih hf hs hin hb)

/-- The loop ends at one place: a run that no root is after the end of. -/
theorem loop_done_unique {w : World} {T : List Key} {s s1 s2 : Nat} {ρ c1 c2 : Place}
    (h1 : Loop w T s ρ s1 c1) (hn1 : ∀ n, RootAt (Place.path c1) n → n ≤ s1)
    (h2 : Loop w T s ρ s2 c2) (hn2 : ∀ n, RootAt (Place.path c2) n → n ≤ s2) : c1 = c2 := by
  induction h1 with
  | refl =>
    cases h2 with
    | refl => rfl
    | step hf _ _ _ _ =>
      have := hn1 _ hf.1
      have := hf.2.1
      omega
  | step hf _ _ _ _ ih =>
    cases h2 with
    | refl =>
      have := hn2 _ hf.1
      have := hf.2.1
      omega
    | step hf' _ _ _ h2' =>
      have e := FirstRoot.unique hf hf'
      subst e
      exact ih hn1 h2'

/-- `canonicalize` of a place ends at one place. -/
theorem done_unique {w : World} {T : List Key} {ρ c1 c2 : Place} (h1 : Done w T ρ c1)
    (h2 : Done w T ρ c2) : c1 = c2 := by
  obtain ⟨s1, l1, n1⟩ := h1
  obtain ⟨s2, l2, n2⟩ := h2
  exact loop_done_unique l1 n1 l2 n2

/-! ## The swaps -/

theorem canonOf_snoc (ks : List (Key × Key)) (k : Key × Key) (π : Place) :
    canonOf (ks ++ [k]) π = rP (swapK k.1 k.2) (canonOf ks π) := by
  induction ks generalizing π with
  | nil => rfl
  | cons s ss ih => exact ih _

theorem swapsOk_snoc {w : World} (ks : List (Key × Key)) (k : Key × Key) (π : Place)
    (h : SwapsOk w ks π) (hk : (∃ dd, OneClass w k.1 k.2 dd) ∧ WLaws w (swapK k.1 k.2) (Below k.1 k.2) ∧
      oP (Below k.1 k.2) (canonOf ks π)) : SwapsOk w (ks ++ [k]) π := by
  induction ks generalizing π with
  | nil => exact ⟨hk.1, hk.2.1, hk.2.2, trivial⟩
  | cons s ss ih => exact ⟨h.1, h.2.1, h.2.2.1, ih _ h.2.2.2 hk⟩

/-! ## Premises -/

/-- What the model gives at a state `(s, π)` of the loop of a place, under the table `T`, where
the root `R` of length `n` is met next: it is at a site, reached when the world widens
(`class_root`), the place is below it (`all_below`), and its representative after `class_root`,
when it differs, is a root of its class that it may be swapped for (`SwapsOk`). -/
def StateFacts (w : World) (wid : Bool) (T : List Key) (π : Place) (n : Nat) : Prop :=
  (∃ d, w.ctx.evidence.site (Demand.zeroToOne ((Place.path π).take n)) = some d) ∧
  (wid = true → ∀ dd, w.ctx.evidence.site (Demand.zeroToOne ((Place.path π).take n)) = some dd →
    Ren.Reached w ((Place.path π).take n) dd) ∧
  oP (Below ((Place.path π).take n) ((Place.path π).take n)) π ∧
  (firstMet w (ins w T ((Place.path π).take n)) ((Place.path π).take n) ≠ (Place.path π).take n →
    (∃ dd, OneClass w ((Place.path π).take n)
      (firstMet w (ins w T ((Place.path π).take n)) ((Place.path π).take n)) dd) ∧
    WLaws w (swapK ((Place.path π).take n)
      (firstMet w (ins w T ((Place.path π).take n)) ((Place.path π).take n)))
      (Below ((Place.path π).take n)
        (firstMet w (ins w T ((Place.path π).take n)) ((Place.path π).take n))) ∧
    oP (Below ((Place.path π).take n)
      (firstMet w (ins w T ((Place.path π).take n)) ((Place.path π).take n))) π)

/-- **Premise (the model): canonicalizing `ρ`.** Under a table of `G`, at every state of the loop
of `ρ` the model gives `StateFacts`, and the table with the root met is of `G`; the place it ends at
is its own canonical place. -/
def CanonModel (w : World) (wid : Bool) (G : List Key → Prop) (ρ : Place) : Prop :=
  (∀ T π s n, G T → Loop w T 0 ρ s π → FirstRoot (Place.path π) s n →
    StateFacts w wid T π n ∧ G (ins w T ((Place.path π).take n))) ∧
  ∀ T c, G T → Done w T ρ c → Done w T c c

/-! ## Room -/

/-- The growth of the load in a turn of the loop: `path_of` (one `stepF`), `class_root` (three:
`zero_to_one`, `make_instance`, the walk) and `Renamer::place` (one). -/
def turnF (g : Nat → Nat) (n : Nat) : Nat := (stepF g)^[5] n

theorem grows_turnF {g : Nat → Nat} (hg : Grows g) : Grows (turnF g) :=
  ⟨iterate_mono (grows_stepF hg) 5, fun n => iterate_le_iterate (grows_stepF hg) (Nat.zero_le 5) n⟩

/-! ## The state of the loop -/

/-- The state of the loop of `canonicalize`: the fields of the world, the heap, the place, its
swaps, `start` and whether to go on. -/
abbrev CState := ir.program.Program × ir.annotations.Annotations × eval.context.Tables ×
  eval.request.Request × eval.query.world.Kind × Usize × Usize × eval.query.table.PlaceTable ×
  alloc.vec.Vec (Option Usize) × alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap) ×
  alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
  alloc.vec.Vec eval.outcome.Place × Usize × Usize × eval.table.KeyTable × eval.table.KeyTable ×
  eval.query.canon.Renamer × eval.query.table.DepthTable × eval.table.KeyTable ×
  alloc.vec.Vec eval.query.world.Globals × eval.heap.Heap × eval.outcome.Place ×
  alloc.vec.Vec eval.query.canon.Swap × Usize × Bool

/-- The state of a world, a heap, a place, its swaps, `start` and whether to go on. -/
def ctup (W : eval.query.world.World) (heap : eval.heap.Heap) (cur : eval.outcome.Place)
    (swaps : alloc.vec.Vec eval.query.canon.Swap) (start : Usize) (more : Bool) : CState :=
  (W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind, W.rows_limit,
    W.depth_limit, W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, W.wanted, W.runs,
    W.gives, W.classes, W.reached, W.renamer, W.depths, W.globals, W.global_sets, heap, cur, swaps,
    start, more)

/-- The length of the path of the place that a cell stands for. -/
noncomputable def pathLen (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (cur : eval.outcome.Place) : Nat :=
  if h : ∃ π, PlaceRep nodes heap cur π then (Place.path h.choose).length else 0

theorem pathLen_eq {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {cur : eval.outcome.Place} {π : Place} (h : PlaceRep nodes heap cur π) :
    pathLen nodes heap cur = (Place.path π).length := by
  have hex : ∃ π, PlaceRep nodes heap cur π := ⟨π, h⟩
  unfold pathLen
  simp only [hex, ↓reduceDIte]
  rw [Lists.placeFun hex.choose_spec h]

/-- The measure of the loop: the parts of the path after `start`, while it goes on. -/
noncomputable def cmeasure (nodes : List ir.program.Node) : CState → Nat
  | (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heap, cur, _, start, more) =>
    if more then pathLen nodes heap cur + 1 - start.val else 0

/-- The invariant of the loop of `canonicalize` of the place `ρ` (`id`) from the world `W0`, the
heap `heap0`, its places `ps0` and roots met `T0`: a state of the loop of the model under a table
of `G`, with its swaps; when it stops, no root is after `start`; the turns so far, `k`, bound the
room used. -/
def CInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat)
    (G : List Key → Prop) (ρ : Place) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (T0 : List Key) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (cur : eval.outcome.Place) (swaps : alloc.vec.Vec eval.query.canon.Swap) (start : Usize)
    (more : Bool) : Prop :=
  HeapExtends heap0 heap ∧ WfHeap nodes heap ∧ CellsSmall heap ∧ W.ctx = W0.ctx ∧ KeepsR W0 W ∧
  ∃ ps T π ks, ps0 <+: ps ∧ G T ∧ WorldRep nodes heap W w wid ps T ∧ PlaceRep nodes heap cur π ∧
    SwapsRep heap swaps.val ks ∧ canonOf ks ρ = π ∧ SwapsOk w ks ρ ∧ Loop w T 0 ρ start.val π ∧
    (more = false → ∀ n, RootAt (Place.path π) n → n ≤ start.val) ∧
    start.val ≤ (Place.path π).length ∧
    (Place.path π).length - start.val ≤ (Place.path ρ).length ∧
    load W heap ps ≤ (turnF g)^[(Place.path ρ).length -
      ((Place.path π).length - start.val)] (load W0 heap0 ps0) ∧
    T.length ≤ T0.length + ((Place.path ρ).length - ((Place.path π).length - start.val)) ∧
    W.reached.entries.val.length ≤ W0.reached.entries.val.length +
      ((Place.path ρ).length - ((Place.path π).length - start.val)) ∧
    ks.length ≤ (Place.path ρ).length - ((Place.path π).length - start.val)

/-- What `canonicalize` of `ρ` (`id`) gives: a world of the model with more places, under a table
of `G`, within the room; either `ρ` is decided (its canonical place is where the loop of the model
ends, `Done`), or a place on the walk to the root met next at a state of the loop (`Asked.walk`). -/
def CPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat)
    (G : List Key → Prop) (ρ : Place) (id : Usize) (W0 : eval.query.world.World)
    (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (y : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap) :
    Prop :=
  HeapExtends heap0 y.2.2 ∧ WfHeap nodes y.2.2 ∧ CellsSmall y.2.2 ∧ y.2.1.ctx = W0.ctx ∧
  KeepsR W0 y.2.1 ∧
  ∃ ps T, ps0 <+: ps ∧ G T ∧ WorldRep nodes y.2.2 y.2.1 w wid ps T ∧
    load y.2.1 y.2.2 ps ≤ (turnF g)^[(Place.path ρ).length + 1] (load W0 heap0 ps0) ∧
    T.length ≤ T0.length + (Place.path ρ).length + 1 ∧
    y.2.1.reached.entries.val.length ≤ W0.reached.entries.val.length + (Place.path ρ).length + 1 ∧
    match y.1 with
    | .Ok _ => ∃ c j, Done w T ρ c ∧ y.2.1.canon.val[id.val]? = some (some j) ∧ ps[j.val]? = some c
    | .Err q => ∃ π s n σ, Loop w T 0 ρ s π ∧ FirstRoot (Place.path π) s n ∧
        PlaceRep nodes y.2.2 q σ ∧ WalkDem w (ToRoot ((Place.path π).take n)) σ ∧ Unfin y.2.1 ps σ

/-- A world with another renamer whose memo holds renamed cells. -/
theorem worldRep_renamer {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {w : World} {wid : Bool} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) {r : eval.query.canon.Renamer}
    (hr : RenamerRep nodes heap r) : WorldRep nodes heap { W with renamer := r } w wid ps T :=
  ⟨h.kind, h.table, h.canonLen, h.swapsLen, h.finishedLen, h.waitingLen, h.askedLen, h.undecided,
    h.canon, h.finished, h.classes, h.reached, hr, h.swapsLe, h.askedDem, h.askedFin, h.depths,
    h.rowsLimit, h.depthLimit, h.askedNodup, h.globals, h.finCanon, h.canonFin⟩

/-! ## A turn of the loop -/

theorem ins_length_le (w : World) (T : List Key) (R : Key) : (ins w T R).length ≤ T.length + 1 := by
  unfold ins
  split <;> simp

/-- **A turn of the loop of `canonicalize`** that goes on: it stops when no root is after `start`;
else it meets the first root after it, whose class `class_root` puts in the table, and either stops
with a place of the walk to it, or swaps it for its representative when they differ and goes on
after the representative. -/
theorem canon_turn {nodes : List ir.program.Node} (hn : WfExprs nodes) {w : World} {wid : Bool}
    {g : Nat → Nat} {G : List Key → Prop} {ρ : Place} (hg : Grows g)
    (hK : KidsSpec nodes g) (h64 : Usize.max = 2 ^ 64 - 1)
    (hM : CanonModel w wid G ρ) {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {T0 : List Key} (hwalk : WalkSpec nodes W0.ctx w wid g)
    (hreq : RequestRep heap0 W0.ctx.request w.ctx.req) (hsite : SiteSpec nodes W0.ctx w)
    (hroomF : (turnF g)^[(Place.path ρ).length + 1] (load W0 heap0 ps0) + 2 ≤ Usize.max)
    (hroomT : T0.length + (Place.path ρ).length + 3 ≤ Usize.max)
    (hroomR : W0.reached.entries.val.length + (Place.path ρ).length + 3 ≤ Usize.max)
    (id : Usize) {W : eval.query.world.World} {heap : eval.heap.Heap} {cur : eval.outcome.Place}
    {swaps : alloc.vec.Vec eval.query.canon.Swap} {start : Usize}
    (hI : CInv nodes w wid g G ρ W0 heap0 ps0 T0 W heap cur swaps start true) :
    eval.query.world.World.canonicalize_loop.body id W.ctx.program W.ctx.annotations
      W.ctx.tables W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps
      W.finished W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths
      W.globals W.global_sets heap cur swaps start true ⦃ r =>
      match r with
      | .done y => CPost nodes w wid g G ρ id W0 heap0 ps0 T0 y
      | .cont x' => (∃ W' heap' cur' swaps' start' more', x' = ctup W' heap' cur' swaps' start' more' ∧
          CInv nodes w wid g G ρ W0 heap0 ps0 T0 W' heap' cur' swaps' start' more') ∧
          cmeasure nodes x' < cmeasure nodes (ctup W heap cur swaps start true) ⦄ := by
  obtain ⟨hext, hw, hcs, hctx, hkp, ps, T, π, ks, hps, hG, h, hcur, hsw, hcan, hok, hl, -, hst, hm,
    hload, hT, hR, hks⟩ := hI
  have hF := grows_turnF hg
  have hS := grows_stepF hg
  have hk1 : (Place.path ρ).length - ((Place.path π).length - start.val) ≤
      (Place.path ρ).length := Nat.sub_le _ _
  have hFk : (turnF g)^[(Place.path ρ).length - ((Place.path π).length - start.val) + 1]
      (load W0 heap0 ps0) ≤ (turnF g)^[(Place.path ρ).length + 1] (load W0 heap0 ps0) :=
    iterate_le_iterate hF (by omega) _
  have hstep : turnF g (load W heap ps) ≤
      (turnF g)^[(Place.path ρ).length - ((Place.path π).length - start.val) + 1]
        (load W0 heap0 ps0) := by
    rw [Function.iterate_succ_apply']
    exact hF.1 hload
  have hgrow := hF.2 (load W heap ps)
  -- the five steps of a turn
  have hT5 : turnF g (load W heap ps) =
      stepF g (stepF g (stepF g (stepF g (stepF g (load W heap ps))))) := rfl
  have hL1 := hS.2 (load W heap ps)
  have hL2 := hS.2 (stepF g (load W heap ps))
  have hL3 := hS.2 (stepF g (stepF g (load W heap ps)))
  have hL4 := hS.2 (stepF g (stepF g (stepF g (load W heap ps))))
  have hL5 := hS.2 (stepF g (stepF g (stepF g (stepF g (load W heap ps)))))
  have hsg := stepF_ge g (load W heap ps)
  have hc0 : heap.cells.val.length ≤ load W heap ps := by unfold load; omega
  unfold eval.query.world.World.canonicalize_loop.body
  simp only [↓reduceIte]
  step with gv_frame_instance hcur.1 as ⟨i4, hi4⟩
  step with gv_instance_path hi4 as ⟨path, hpath⟩
  step with Encode.path_segments_spec heap hw path _ hpath as ⟨segs, hsegs, hsegl⟩
  have hpl : (Place.path π).length < heap.cells.val.length :=
    lt_of_le_of_lt (pathRep_length_le hw hpath) hpath.lt
  obtain ⟨i5, hi5, hi5v⟩ := usize_add_ok (x := start) (y := 1#usize) (by simp; omega)
  rw [hi5, bind_ok]
  have hi5' : i5.val = start.val + 1 := by simpa using hi5v
  have hsegs' : List.Forall₂ SegRep (alloc.vec.Vec.deref segs).val (Place.path π) := by
    simpa [alloc.vec.Vec.deref] using hsegs
  step with first_root_spec hsegs' i5 as ⟨o, hsome, hnone⟩
  have hmeas : cmeasure nodes (ctup W heap cur swaps start true) =
      (Place.path π).length + 1 - start.val := by
    simp only [cmeasure, ctup, ↓reduceIte, pathLen_eq hcur]
  cases o with
  | none =>
    rw [spec_ok]
    refine ⟨⟨W, heap, cur, swaps, start, false, rfl, hext, hw, hcs, hctx, hkp, ps, T, π, ks, hps, hG, h,
      hcur,
      hsw, hcan, hok, hl, fun _ n hr => ?_, hst, hm, hload, hT, hR, hks⟩, ?_⟩
    · have := hnone rfl n hr
      omega
    · rw [hmeas]
      simp only [cmeasure, Bool.false_eq_true, ↓reduceIte]
      omega
  | some len =>
    obtain ⟨hr, hle, hmin⟩ := hsome len rfl
    have hf : FirstRoot (Place.path π) start.val len.val :=
      ⟨hr, by omega, fun n' h1 h2 => hmin n' h1 (by omega)⟩
    have hlenl := hr.le_length
    obtain ⟨⟨hex, hwid', hbR, hswapF⟩, hG'⟩ := hM.1 T π start.val len.val hG hl hf
    have hsl : segs.val.length = (Place.path π).length := hsegs.length_eq
    step with alloc.vec.Vec.index_RangeTo_spec segs { «end» := len } (by simp; omega) as
      ⟨s1, hs1v, hs1l⟩
    have hs1 : List.Forall₂ SegRep s1.val ((Place.path π).take len.val) := by
      rw [hs1v]
      simpa [List.slice] using List.forall₂_take len.val hsegs
    have hs1len : s1.val.length = len.val := by simpa using hs1l
    have hpo := spec_and (path_of_small_spec heap hw s1 _ hs1 (by omega))
      (hK.1 heap s1 _ hw hs1 (by omega))
    refine spec_bind hpo ?_
    rintro ⟨root, heap1⟩ ⟨⟨hext1, hw1, hroot, hlen1, hcs1⟩, hk1⟩
    replace hcs1 := hcs1 hcs
    change HeapExtends heap heap1 at hext1
    change WfHeap nodes heap1 at hw1
    change PathRep heap1 root.val _ at hroot
    have h1 := worldRep_mono hext1 h
    have hgk : g (heap.cells.val.length + kidsSum heap heap.cells.val.length) ≤
        g (load W heap ps) := hg.1 (by unfold load; omega)
    have hld1 : load W heap1 ps ≤ stepF g (load W heap ps) := by
      have hl1 : heap1.cells.val.length ≤ heap.cells.val.length + s1.val.length := hlen1
      have hk1' : kidsSum heap1 heap1.cells.val.length ≤
          g (heap.cells.val.length + kidsSum heap heap.cells.val.length) := hk1
      have : load W heap1 ps ≤ load W heap ps + len.val + g (load W heap ps) := by
        unfold load at hgk ⊢; omega
      omega
    have hcr : stepF g (stepF g (stepF g (load W heap1 ps))) ≤
        stepF g (stepF g (stepF g (stepF g (load W heap ps)))) := hS.1 (hS.1 (hS.1 hld1))
    have hcr5 : stepF g (stepF g (stepF g (load W heap1 ps))) ≤ turnF g (load W heap ps) := by
      rw [hT5]; exact le_trans hcr hL5
    step with class_root_small_spec hn hg hK hw1 (by rw [hctx]; exact hwalk)
      (by rw [hctx]; exact gv_requestRep_ext (heapExtends_trans hext hext1) hreq)
      (by rw [hctx]; exact hsite) h1 hroot hex hwid'
      (by omega) (by omega) (by omega) as ⟨r2, self, heap2, hext2, hw2, hcs2, hctx2, hkp2, hrl2, ps',
        hps', hlen2, hres⟩
    replace hcs2 := hcs2 hcs1
    have hhe2 := heapExtends_trans hext (heapExtends_trans hext1 hext2)
    have hL2l : load self heap2 ps' ≤ stepF g (stepF g (stepF g (stepF g (load W heap ps)))) := by
      omega
    have hroom2 : load self heap2 ps' ≤
        (turnF g)^[(Place.path ρ).length + 1] (load W0 heap0 ps0) := by omega
    have hT2 : T.length ≤ T0.length + (Place.path ρ).length + 1 := by omega
    have hR2 : self.reached.entries.val.length ≤
        W0.reached.entries.val.length + (Place.path ρ).length + 1 := by
      have : self.reached.entries.val.length ≤ W.reached.entries.val.length + 1 := hrl2
      omega
    cases r2 with
    | Err q =>
      obtain ⟨h2, σ, hσ, hwd, hun⟩ := hres
      simp only [branch_err', bind_ok, from_residual_err', spec_ok]
      exact ⟨hhe2, hw2, hcs2, hctx2.trans hctx, keepsR_trans hkp hkp2, ps', T, hps.trans hps', hG, h2,
        hroom2, hT2, hR2, π,
        start.val, len.val, σ, hl, hf, hσ, hwd, hun⟩
    | Ok val =>
      obtain ⟨h2, hval⟩ := hres
      simp only [branch_ok', bind_ok]
      have hroot2 := heapExtends_path hext2 hroot
      have he12 := heapExtends_trans hext1 hext2
      have hcur2 := placeRep_mono (nodesMono_refl nodes) he12 hcur
      have hsw2 : SwapsRep heap2 swaps.val ks :=
        hsw.imp fun _ _ hp => ⟨heapExtends_path he12 hp.1, heapExtends_path he12 hp.2⟩
      have hs : Sited w ((Place.path π).take len.val) := sited_iff.mpr hex
      have hloop := loop_snoc (loop_ins (R := (Place.path π).take len.val) hl) hf hs
        (inT_ins_self T _) (fun _ => hbR)
      have hinsl := ins_length_le w T ((Place.path π).take len.val)
      have hRlen : ((Place.path π).take len.val).length = len.val := by simp; omega
      have hk' : (Place.path ρ).length - ((Place.path π).length - start.val) + 1 ≤
          (Place.path ρ).length - ((Place.path π).length - len.val) := by omega
      have hFk' := iterate_le_iterate hF hk' (load W0 heap0 ps0)
      have hrl2' : self.reached.entries.val.length ≤ W.reached.entries.val.length + 1 := hrl2
      by_cases hrep : firstMet w (ins w T ((Place.path π).take len.val))
          ((Place.path π).take len.val) = (Place.path π).take len.val
      · have hvr : val = root := usize_ext (hw2.2.2.1 _ _ _ hval (by rw [hrep]; exact hroot2))
        subst hvr
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step with Encode.path_segments_spec heap2 hw2 val _ hval as ⟨v7, hv7, hv7l⟩
        have hv7len : (alloc.vec.Vec.len v7).val =
            (firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val)).length
            := by simpa using hv7.length_eq
        rw [hrep, hRlen] at hv7len
        rw [next_self hrep, hrep, hRlen] at hloop
        have hloop' : Loop w (ins w T ((Place.path π).take len.val)) 0 ρ
            (alloc.vec.Vec.len v7).val π := by rw [hv7len]; exact hloop
        refine ⟨⟨self, heap2, cur, swaps, alloc.vec.Vec.len v7, true, rfl, hhe2, hw2, hcs2,
          hctx2.trans hctx, keepsR_trans hkp hkp2, ps', ins w T ((Place.path π).take len.val), π, ks,
          hps.trans hps', hG',
          h2, hcur2, hsw2, hcan, hok, hloop', fun h => absurd h (by simp), by omega, by omega,
          ?_, by omega, by omega, by omega⟩, ?_⟩
        · rw [hv7len]
          exact le_trans (show load self heap2 ps' ≤ _ by omega) hFk'
        · rw [hmeas]
          simp only [cmeasure, ↓reduceIte, pathLen_eq hcur2, hv7len]
          omega
      · have hvr : val ≠ root := by
          intro e
          subst e
          exact hrep (Lists.pathFun hval _ hroot2)
        simp only [bne_iff_ne, ne_eq, hvr, not_false_eq_true, ↓reduceIte]
        obtain ⟨⟨dd, hOne⟩, hWL, hBel⟩ := hswapF hrep
        have hc2 : heap2.cells.val.length ≤ load self heap2 ps' := by unfold load; omega
        have hkd2 : kidsSum heap2 heap2.cells.val.length ≤ load self heap2 ps' := by
          unfold load; omega
        have hme2 : self.renamer.memo.entries.val.length ≤ load self heap2 ps' := by
          unfold load; omega
        have hsg2 := stepF_ge g (load self heap2 ps')
        have hS2m : stepF g (load self heap2 ps') ≤ turnF g (load W heap ps) := by
          rw [hT5]; exact hS.1 hL2l
        have hs2 : Stands nodes heap2 cur.frame.val :=
          Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hcur2.1⟩)))
        have hkA : kidsSum heap2 heap2.cells.val.length + 1 ≤ Usize.max := by omega
        have hkF : kidsSum heap2 (cur.frame.val + 1) ≤ kidsSum heap2 heap2.cells.val.length :=
          kidsSum_mono heap2 (show cur.frame.val + 1 ≤ heap2.cells.val.length from stands_lt hs2)
        step with all_below_spec hw2 cur.frame root hs2 hroot2
          (kidsFit_mono (kidsFit_of_small h64 hcs2 _) le_rfl (Nat.zero_le 2)) as ⟨b, belowRun, hb⟩
        have hbt : b = true := hb.mpr (allBelow_of_oP hw2 hcur2 hbR)
        subst hbt
        simp only [massert, ↓reduceIte, bind_ok]
        have hksl := hsw.length_eq
        step with alloc.vec.Vec.push_spec swaps ({ a := root, b := val } : eval.query.canon.Swap)
          (by omega) as ⟨swaps2, hsws2⟩
        have hfl : cur.frame.val < heap2.cells.val.length := hcur2.1.lt
        have hRa := pathRep_length_le hw2 hroot2
        have hRal := hroot2.lt
        have hRb := pathRep_length_le hw2 hval
        have hRbl := hval.lt
        have hprod : ∀ a b : Nat, a ≤ root.val → b ≤ val.val →
            (cur.frame.val + 1) * (cur.frame.val + a + b + 1) ≤
              3 * load self heap2 ps' * load self heap2 ps' := by
          intro a b ha hb'
          have e1 := Nat.mul_le_mul (show cur.frame.val + 1 ≤ load self heap2 ps' by omega)
            (show cur.frame.val + a + b + 1 ≤ 3 * load self heap2 ps' by omega)
          calc _ ≤ load self heap2 ps' * (3 * load self heap2 ps') := e1
            _ = 3 * load self heap2 ps' * load self heap2 ps' := by ring
        have hprod' := hprod _ _ hRa hRb
        have hsF2 : stepF g (load self heap2 ps') = 2 * load self heap2 ps' + 1 +
            3 * load self heap2 ps' * load self heap2 ps' + g (load self heap2 ps') := rfl
        have hkf := kidsSum_mono heap2 (show cur.frame.val + 1 ≤ heap2.cells.val.length by omega)
        have hrS : 2 * kidsSum heap2 (cur.frame.val + 1) + 2 ≤ Usize.max := by omega
        have hrC : heap2.cells.val.length + (cur.frame.val + 1) * (cur.frame.val +
            ((Place.path π).take len.val).length +
            (firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val)).length
              + 1) + 1 ≤ Usize.max := by omega
        have hrM : self.renamer.memo.entries.val.length + cur.frame.val + 2 ≤ Usize.max := by omega
        have hinc := Ren.incomparable hOne
        refine spec_bind (spec_and (place_spec (s := { a := root, b := val }) hw2 hn h2.renamer
          hroot2 hval hinc hcur2 (kidsFit_of_small h64 hcs2 _) hrC hrM) (kids_place hK (s := { a := root, b := val }) hw2 hn
          h2.renamer hroot2 hval hinc hcur2 hrS hrC hrM)) ?_
        rintro ⟨cur2, r3, heap4⟩ ⟨⟨hext4, hw4, hr4, -, hcur4, hlen4, hmem4, hcs4⟩, hk4⟩
        have hval4 := heapExtends_path hext4 hval
        step with Encode.path_segments_spec heap4 hw4 val _ hval4 as ⟨v7, hv7, hv7l⟩
        have hv7len : (alloc.vec.Vec.len v7).val =
            (firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val)).length
            := by simpa using hv7.length_eq
        rw [next_swap hrep] at hloop
        have hloop' : Loop w (ins w T ((Place.path π).take len.val)) 0 ρ
            (alloc.vec.Vec.len v7).val (rP (swapK ((Place.path π).take len.val)
              (firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val))) π)
            := by rw [hv7len]; exact hloop
        have hpath' : (Place.path (rP (swapK ((Place.path π).take len.val)
            (firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val)))
              π)).length = (alloc.vec.Vec.len v7).val + ((Place.path π).length - len.val) := by
          rw [path_rP, swap_one (List.take_prefix _ _), List.length_append, List.length_drop,
            hv7len, hRlen]
        have hsw4 : SwapsRep heap4 swaps2.val (ks ++ [((Place.path π).take len.val,
            firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val))]) := by
          rw [hsws2]
          exact List.rel_append (hsw2.imp fun _ _ hp => ⟨heapExtends_path hext4 hp.1,
            heapExtends_path hext4 hp.2⟩) (.cons ⟨heapExtends_path hext4 hroot2, hval4⟩ .nil)
        have hm' : (Place.path (rP (swapK ((Place.path π).take len.val)
            (firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val)))
              π)).length - (alloc.vec.Vec.len v7).val = (Place.path π).length - len.val := by
          rw [hpath']; omega
        have hc4 : load { self with renamer := r3 } heap4 ps' ≤ (turnF g)^[(Place.path ρ).length -
            ((Place.path π).length - len.val)] (load W0 heap0 ps0) := by
          refine le_trans ?_ hFk'
          have hkid : g (heap2.cells.val.length + kidsSum heap2 heap2.cells.val.length) ≤
              g (load self heap2 ps') := hg.1 (by unfold load; omega)
          have e1 : load { self with renamer := r3 } heap4 ps' = heap4.cells.val.length +
              kidsSum heap4 heap4.cells.val.length + r3.memo.entries.val.length + ps'.length := rfl
          have e2 : load self heap2 ps' = heap2.cells.val.length +
              kidsSum heap2 heap2.cells.val.length + self.renamer.memo.entries.val.length +
                ps'.length := rfl
          simp only at hlen4 hmem4 hk4
          omega
        have hR4 : ({ self with renamer := r3 } : eval.query.world.World).reached.entries.val.length ≤
            W0.reached.entries.val.length + ((Place.path ρ).length - ((Place.path π).length - len.val))
            := by
          show self.reached.entries.val.length ≤ _
          omega
        have hks4 : (ks ++ [((Place.path π).take len.val,
            firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val))]).length
            ≤ (Place.path ρ).length - ((Place.path π).length - len.val) := by
          simp only [List.length_append, List.length_singleton]
          omega
        have hT4 : (ins w T ((Place.path π).take len.val)).length ≤
            T0.length + ((Place.path ρ).length - ((Place.path π).length - len.val)) := by omega
        refine ⟨⟨{ self with renamer := r3 }, heap4, cur2, swaps2, alloc.vec.Vec.len v7, true, rfl,
          heapExtends_trans hhe2 hext4, hw4, hcs4 hcs2, hctx2.trans hctx,
          keepsR_trans hkp (keepsR_trans hkp2 (keepsR_same rfl rfl rfl rfl rfl rfl rfl rfl)), ps',
          ins w T ((Place.path π).take len.val), rP (swapK ((Place.path π).take len.val)
            (firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val))) π,
          ks ++ [((Place.path π).take len.val,
            firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val))],
          hps.trans hps', hG',
          worldRep_renamer (worldRep_mono hext4 h2) hr4, hcur4, hsw4,
          by rw [canonOf_snoc, hcan], swapsOk_snoc ks _ ρ hok ⟨⟨dd, hOne⟩, hWL, by rw [hcan]; exact hBel⟩,
          hloop', fun h => absurd h (by simp), by rw [hpath']; omega, by rw [hm']; omega,
          by rw [hm']; exact hc4, by rw [hm']; exact hT4, by rw [hm']; exact hR4,
          by rw [hm']; exact hks4⟩, ?_⟩
        · rw [hmeas]
          simp only [cmeasure, ↓reduceIte, pathLen_eq hcur4, hpath']
          omega

/-! ## The end of the loop -/

theorem index_mut_usize_ok {α : Type} {v : alloc.vec.Vec α} {u : Usize} {x : α}
    (h : v.val[u.val]? = some x) :
    alloc.vec.Vec.index_mut_usize v u = ok (x, alloc.vec.Vec.set v u) := by
  have := vec_index_mut_ok h
  rwa [alloc.vec.Vec.index_mut_slice_index] at this

theorem index_usize_ok {α : Type} {v : alloc.vec.Vec α} {u : Usize} {x : α}
    (h : v.val[u.val]? = some x) : alloc.vec.Vec.index_usize v u = ok x := by
  have := vec_index_ok h
  rwa [alloc.vec.Vec.index_slice_index] at this

theorem index_usize_spec' {α : Type} {v : alloc.vec.Vec α} {u : Usize} {x : α}
    (h : v.val[u.val]? = some x) : alloc.vec.Vec.index_usize v u ⦃ r => r = x ⦄ := by
  rw [index_usize_ok h, spec_ok]

theorem index_mut_usize_spec' {α : Type} {v : alloc.vec.Vec α} {u : Usize} {x : α}
    (h : v.val[u.val]? = some x) :
    alloc.vec.Vec.index_mut_usize v u ⦃ r => r = (x, alloc.vec.Vec.set v u) ⦄ := by
  rw [index_mut_usize_ok h, spec_ok]

theorem getElem?_of_prefix {α : Type} {xs ys : List α} (h : xs <+: ys) {i : Nat} {x : α}
    (hx : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hx
  rw [List.prefix_iff_getElem?.mp h i hi, e]

/-- Two ids of the table with one place are one id. -/
theorem id_eq_of_place {ps : List Place} (hnd : ps.Nodup) {i j : Usize} {π : Place}
    (hi : ps[i.val]? = some π) (hj : ps[j.val]? = some π) : i = j := by
  have hlt : i.val < ps.length := (List.getElem?_eq_some_iff.mp hi).1
  exact usize_ext ((List.Nodup.getElem?_inj hlt hnd).mp (hi.trans hj.symm))

/-- **The decision of `canonicalize`**: the place `ρ` of `id` decided as its canonical place `π`
of `c`, with its swaps, and `c` decided as itself when it was not decided. -/
theorem worldRep_decide {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {w : World} {wid : Bool} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) {id c : Usize} {ρ π : Place}
    (hid : ps[id.val]? = some ρ) (hc : ps[c.val]? = some π) (hd : Done w T ρ π)
    (hcc : Done w T π π) {sw : alloc.vec.Vec eval.query.canon.Swap} {ks : List (Key × Key)}
    (hsw : SwapsRep heap sw.val ks) (hcan : canonOf ks ρ = π) (hok : SwapsOk w ks ρ)
    (hks : ks.length ≤ (Place.path ρ).length) {C : alloc.vec.Vec (Option Usize)} {S : alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap)}
    (hC : C.val = if (W.canon.val.set id.val (some c))[c.val]? = some none then
      (W.canon.val.set id.val (some c)).set c.val (some c) else W.canon.val.set id.val (some c))
    (hS : S.val = W.swaps.val.set id.val sw) :
    WorldRep nodes heap { W with canon := C, swaps := S } w wid ps T := by
  have hnd := h.table.2.1
  have hidl : id.val < W.canon.val.length := by
    rw [h.canonLen]; exact (List.getElem?_eq_some_iff.mp hid).1
  have hcl : c.val < W.canon.val.length := by
    rw [h.canonLen]; exact (List.getElem?_eq_some_iff.mp hc).1
  -- a place decided as itself at `id` is its canonical place
  have F1 : W.canon.val[id.val]? = some (some id) → c = id := by
    intro h0
    obtain ⟨π1, π2, -, -, h1, h2, -, -, -, -, -, hd'⟩ := h.canon id.val id h0
    rw [hid] at h1; cases h1
    rw [hid] at h2; cases h2
    exact id_eq_of_place hnd hc (by rw [done_unique hd hd']; exact hid)
  have F2 : ∀ j : Usize, W.canon.val[c.val]? = some (some j) → j = c := by
    intro j h0
    obtain ⟨π1, π2, -, -, h1, h2, -, -, -, -, -, hd'⟩ := h.canon c.val j h0
    rw [hc] at h1; cases h1
    exact id_eq_of_place hnd h2 (by rw [← done_unique hcc hd']; exact hc)
  have hC1id : (W.canon.val.set id.val (some c))[id.val]? = some (some c) :=
    List.getElem?_set_self hidl
  -- the decisions after the writes
  have hCid : C.val[id.val]? = some (some c) := by
    rw [hC]; split
    · rename_i hn
      have hne : c.val ≠ id.val := fun e => by rw [e, hC1id] at hn; cases hn
      rw [List.getElem?_set_ne hne]; exact hC1id
    · exact hC1id
  have hCc : C.val[c.val]? = some (some c) := by
    rw [hC]; split
    · exact List.getElem?_set_self (by simpa using hcl)
    · rename_i hn
      by_cases e : c.val = id.val
      · rw [e]; exact hC1id
      · rw [List.getElem?_set_ne (Ne.symm e)] at hn ⊢
        obtain ⟨o, ho⟩ : ∃ o, W.canon.val[c.val]? = some o := ⟨_, List.getElem?_eq_getElem hcl⟩
        cases o with
        | none => exact absurd ho hn
        | some j => rw [ho, F2 j ho]
  have hCo : ∀ j : Nat, j ≠ id.val → j ≠ c.val → C.val[j]? = W.canon.val[j]? := by
    intro j h1 h2
    rw [hC]; split
    · rw [List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1)]
    · rw [List.getElem?_set_ne (Ne.symm h1)]
  have hSo : ∀ j : Nat, j ≠ id.val → S.val[j]? = W.swaps.val[j]? := by
    intro j h1
    rw [hS, List.getElem?_set_ne (Ne.symm h1)]
  -- `C` at `c` before: undecided only when `C` decided it
  have hCc0 : ∀ i : Nat, i ≠ id.val → W.canon.val[i]? = some none → C.val[i]? ≠ some none →
      i = c.val := by
    intro i h1 h2 h3
    by_contra h4
    exact h3 (by rw [hCo i h1 h4]; exact h2)
  refine ⟨h.kind, h.table, ?_, ?_, h.finishedLen, h.waitingLen, h.askedLen, ?_, ?_, h.finished,
    h.classes, h.reached, h.renamer, ?_, h.askedDem, h.askedFin, h.depths, h.rowsLimit,
    h.depthLimit, h.askedNodup, h.globals, ?_, ?_⟩
  · show C.val.length = ps.length
    rw [hC]; split <;> simp [h.canonLen]
  · show S.val.length = ps.length
    rw [hS]; simp [h.swapsLen]
  · intro i hi v hv
    change C.val[i]? = some none at hi
    change S.val[i]? = some v at hv
    have h1 : i ≠ id.val := fun e => by rw [e, hCid] at hi; cases hi
    have h2 : i ≠ c.val := fun e => by rw [e, hCc] at hi; cases hi
    rw [hCo i h1 h2] at hi
    rw [hSo i h1] at hv
    exact h.undecided i hi v hv
  · intro i j hij
    change C.val[i]? = some (some j) at hij
    show ∃ (π1 π2 : Place) (v : alloc.vec.Vec eval.query.canon.Swap) (ks : List (Key × Key)),
      ps[i]? = some π1 ∧ ps[j.val]? = some π2 ∧ S.val[i]? = some v ∧ SwapsRep heap v.val ks ∧
      canonOf ks π1 = π2 ∧ SwapsOk w ks π1 ∧ C.val[j.val]? = some (some j) ∧ Done w T π1 π2
    by_cases h1 : i = id.val
    · subst h1
      rw [hCid] at hij
      cases hij
      exact ⟨ρ, π, sw, ks, hid, hc, by rw [hS]; exact List.getElem?_set_self (by
        rw [h.swapsLen, ← h.canonLen]; exact hidl), hsw, hcan, hok, hCc, hd⟩
    · have hil : i < W.canon.val.length := by
        by_contra hge
        have : C.val.length = W.canon.val.length := by rw [hC]; split <;> simp
        rw [List.getElem?_eq_none (by omega)] at hij
        cases hij
      obtain ⟨o, ho⟩ : ∃ o, W.canon.val[i]? = some o := ⟨_, List.getElem?_eq_getElem hil⟩
      cases o with
      | none =>
        have hic := hCc0 i h1 ho (by rw [hij]; simp)
        subst hic
        rw [hCc] at hij
        cases hij
        obtain ⟨v, hv⟩ : ∃ v, W.swaps.val[c.val]? = some v :=
          ⟨_, List.getElem?_eq_getElem (by rw [h.swapsLen, ← h.canonLen]; exact hcl)⟩
        have hv0 := h.undecided _ ho v hv
        refine ⟨π, π, v, [], hc, hc, by rw [hSo _ h1]; exact hv, by rw [hv0]; exact .nil, rfl,
          trivial, hCc, hcc⟩
      | some j0 =>
        have hne : i ≠ c.val ∨ C.val[i]? = W.canon.val[i]? := by
          by_cases e : i = c.val
          · right
            subst e
            rw [hCc, F2 j0 ho] at *
            exact ho.symm
          · exact Or.inl e
        have hCi : C.val[i]? = W.canon.val[i]? := by
          rcases hne with e | e
          · exact hCo i h1 e
          · exact e
        rw [hCi, ho] at hij
        cases hij
        obtain ⟨π1, π2, v, ks', a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.canon i j ho
        refine ⟨π1, π2, v, ks', a1, a2, by rw [hSo i h1]; exact a3, a4, a5, a6, ?_, a8⟩
        by_cases ej : j.val = id.val
        · have ej' : j = id := usize_ext ej
          subst ej'
          rw [hCid, F1 a7]
        · by_cases ec : j.val = c.val
          · have ec' : j = c := usize_ext ec
            subst ec'
            exact hCc
          · rw [hCo _ ej ec]; exact a7
  · intro i π1 v hπ1 hv
    change S.val[i]? = some v at hv
    by_cases h1 : i = id.val
    · subst h1
      rw [hS, List.getElem?_set_self (by rw [h.swapsLen, ← h.canonLen]; exact hidl)] at hv
      cases hv
      rw [hid] at hπ1
      cases hπ1
      rw [hsw.length_eq]
      exact hks
    · rw [hSo i h1] at hv
      exact h.swapsLe i π1 v hπ1 hv
  · intro i hfi
    show ∃ j : Usize, C.val[i]? = some (some j)
    by_cases h1 : i = id.val
    · subst h1; exact ⟨c, hCid⟩
    · by_cases h2 : i = c.val
      · subst h2; exact ⟨c, hCc⟩
      · rw [hCo i h1 h2]; exact h.finCanon i hfi
  · intro i j hfi hcj
    change C.val[i]? = some (some j) at hcj
    show W.finished.val[j.val]? = some true
    by_cases h1 : i = id.val
    · subst h1
      rw [hCid] at hcj
      cases hcj
      obtain ⟨j0, hj0⟩ := h.finCanon id.val hfi
      obtain ⟨π1, π2, -, -, e1, e2, -, -, -, -, -, hd'⟩ := h.canon id.val j0 hj0
      rw [hid] at e1
      cases e1
      have e : c = j0 := id_eq_of_place hnd hc (by rw [done_unique hd hd']; exact e2)
      subst e
      exact h.canonFin id.val c hfi hj0
    · by_cases h2 : i = c.val
      · subst h2
        rw [hCc] at hcj
        cases hcj
        exact hfi
      · rw [hCo i h1 h2] at hcj
        exact h.canonFin i j hfi hcj

/-- The decision of `canonicalize` keeps what `ensure` relies on: a place decided before is
decided as it was (the place `ρ` of `id` as its canonical place, by `done_unique`). -/
theorem keeps_decide {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W W1 : eval.query.world.World} {w : World} {wid : Bool} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W1 w wid ps T) {id c : Usize} {ρ π : Place}
    (hid : ps[id.val]? = some ρ) (hc : ps[c.val]? = some π) (hd : Done w T ρ π)
    (hk : KeepsR W W1) {C : alloc.vec.Vec (Option Usize)}
    (hC : C.val = if (W1.canon.val.set id.val (some c))[c.val]? = some none then
      (W1.canon.val.set id.val (some c)).set c.val (some c) else W1.canon.val.set id.val (some c))
    {W2 : eval.query.world.World} (h1 : W2.finished = W1.finished) (h2 : W2.canon = C)
    (h3 : W2.waiting = W1.waiting) (h4 : W2.wanted = W1.wanted) (h5 : W2.asked = W1.asked)
    (h6 : W2.table.records = W1.table.records) (h7 : W2.globals = W1.globals)
    (h8 : W2.global_sets = W1.global_sets) :
    KeepsR W W2 := by
  have hnd := h.table.2.1
  obtain ⟨⟨⟨k1, k2, ⟨k, k3⟩, k4⟩, k5⟩, k6, k7, k8⟩ := hk
  refine ⟨⟨⟨fun i hi => by rw [h1]; exact k1 i hi, fun i j hi => ?_, ⟨k, by rw [h3]; exact k3⟩,
    by rw [h4]; exact k4⟩, fun i v hi hv => by rw [h5]; exact k5 i v hi hv⟩,
    fun i r hi hr => by rw [h6]; exact k6 i r hi hr, h7.trans k7, h8.trans k8⟩
  have hi1 := k2 i j hi
  rw [h2]
  have hidl : id.val < W1.canon.val.length := by
    rw [h.canonLen]; exact (List.getElem?_eq_some_iff.mp hid).1
  have hC1 : (W1.canon.val.set id.val (some c))[i]? = some (some j) := by
    by_cases e : i = id.val
    · subst e
      obtain ⟨π1, π2, -, -, a1, a2, -, -, -, -, -, a8⟩ := h.canon id.val j hi1
      rw [hid] at a1
      cases a1
      have e2 := done_unique hd a8
      subst e2
      have e3 : j = c := id_eq_of_place hnd a2 hc
      subst e3
      exact List.getElem?_set_self hidl
    · rw [List.getElem?_set_ne (Ne.symm e)]
      exact hi1
  rw [hC]
  split
  · rename_i hn
    by_cases e : i = c.val
    · subst e
      rw [hC1] at hn
      cases hn
    · rw [List.getElem?_set_ne (Ne.symm e)]
      exact hC1
  · exact hC1

/-- **The last turn of the loop of `canonicalize`**: no root is after `start`, so the place is
canonical (`Done`); `id` of it, then `ρ` decided as it, and it decided as itself if it was not. -/
theorem canon_end {nodes : List ir.program.Node} (hn : WfExprs nodes) {w : World} {wid : Bool}
    {g : Nat → Nat} {G : List Key → Prop} {ρ : Place} (hg : Grows g)
    (hM : CanonModel w wid G ρ) {W0 : eval.query.world.World} {heap0 : eval.heap.Heap}
    {ps0 : List Place} {T0 : List Key}
    (hroomF : (turnF g)^[(Place.path ρ).length + 1] (load W0 heap0 ps0) + 2 ≤ Usize.max)
    {id : Usize} (hid : ps0[id.val]? = some ρ) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {cur : eval.outcome.Place}
    {swaps : alloc.vec.Vec eval.query.canon.Swap} {start : Usize}
    (hI : CInv nodes w wid g G ρ W0 heap0 ps0 T0 W heap cur swaps start false) :
    eval.query.world.World.canonicalize_loop.body id W.ctx.program W.ctx.annotations
      W.ctx.tables W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps
      W.finished W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths
      W.globals W.global_sets heap cur swaps start false ⦃ r =>
      match r with
      | .done y => CPost nodes w wid g G ρ id W0 heap0 ps0 T0 y
      | .cont _ => False ⦄ := by
  obtain ⟨hext, hw, hcs, hctx, hkp, ps, T, π, ks, hps, hG, h, hcur, hsw, hcan, hok, hl, hroots, hst,
    hm, hload, hT, hR, hks⟩ := hI
  have hF := grows_turnF hg
  have hd : Done w T ρ π := ⟨start.val, hl, hroots rfl⟩
  have hcc := hM.2 T π hG hd
  have hk1 : (Place.path ρ).length - ((Place.path π).length - start.val) ≤
      (Place.path ρ).length := Nat.sub_le _ _
  have hFk := iterate_le_iterate hF (show (Place.path ρ).length - ((Place.path π).length -
    start.val) + 1 ≤ (Place.path ρ).length + 1 by omega) (load W0 heap0 ps0)
  have hstep : turnF g (load W heap ps) ≤
      (turnF g)^[(Place.path ρ).length - ((Place.path π).length - start.val) + 1]
        (load W0 heap0 ps0) := by
    rw [Function.iterate_succ_apply']
    exact hF.1 hload
  have hlt : load W heap ps + 1 ≤ turnF g (load W heap ps) := by
    have h1 := stepF_ge g (load W heap ps)
    have h2 := iterate_le_iterate (grows_stepF hg) (show 1 ≤ 5 by omega) (load W heap ps)
    unfold turnF
    simp only [Function.iterate_one] at h2
    omega
  have hpl0 : ps.length ≤ load W heap ps := by unfold load; omega
  unfold eval.query.world.World.canonicalize_loop.body
  simp only [Bool.false_eq_true, ↓reduceIte]
  step with world_id_spec hn hw h hcur (by omega) as ⟨c, W1, ps2, hps2, hc2, h1, hpad, hpre⟩
  have hkpad := keepsR_padded hpad
  obtain ⟨t, cc, ss, f, wt, a, rfl, hcc', hss', -⟩ := hpad
  have hid2 : ps2[id.val]? = some ρ :=
    getElem?_of_prefix (hps.trans hpre) hid
  have hd2 : Done w T ρ π := hd
  have hidl : id.val < cc.val.length := by
    rw [show cc.val.length = ps2.length from h1.canonLen]
    exact (List.getElem?_eq_some_iff.mp hid2).1
  have hidl' : id.val < ss.val.length := by
    rw [show ss.val.length = ps2.length from h1.swapsLen]
    exact (List.getElem?_eq_some_iff.mp hid2).1
  have hcl : c.val < cc.val.length := by
    rw [show cc.val.length = ps2.length from h1.canonLen]
    exact (List.getElem?_eq_some_iff.mp hc2).1
  obtain ⟨x0, hx0⟩ : ∃ x, cc.val[id.val]? = some x := ⟨_, List.getElem?_eq_getElem hidl⟩
  obtain ⟨y0, hy0⟩ : ∃ x, ss.val[id.val]? = some x := ⟨_, List.getElem?_eq_getElem hidl'⟩
  obtain ⟨o, ho⟩ : ∃ o, (alloc.vec.Vec.set cc id (some c)).val[c.val]? = some o :=
    ⟨_, List.getElem?_eq_getElem (by simpa [alloc.vec.Vec.set_val_eq] using hcl)⟩
  step with index_mut_usize_spec' hx0 as ⟨q1, hq1⟩
  subst hq1
  step with index_mut_usize_spec' hy0 as ⟨q2, hq2⟩
  subst hq2
  step with index_usize_spec' ho as ⟨o', ho'⟩
  subst ho'
  have hps2l : ps2.length ≤ ps.length + 1 := by
    rcases hps2 with e | ⟨-, e⟩ <;> subst e <;> simp
  have hroom' : heap.cells.val.length + kidsSum heap heap.cells.val.length +
      W.renamer.memo.entries.val.length + ps2.length ≤
      (turnF g)^[(Place.path ρ).length + 1] (load W0 heap0 ps0) := by
    have e : load W heap ps = heap.cells.val.length + kidsSum heap heap.cells.val.length +
        W.renamer.memo.entries.val.length + ps.length := rfl
    omega
  have hT' : T.length ≤ T0.length + (Place.path ρ).length + 1 := by omega
  have hR' : W.reached.entries.val.length ≤
      W0.reached.entries.val.length + (Place.path ρ).length + 1 := by omega
  have hks' : ks.length ≤ (Place.path ρ).length := by omega
  have hS : (alloc.vec.Vec.set ss id swaps).val = ss.val.set id.val swaps :=
    alloc.vec.Vec.set_val_eq _ _ _
  have hC1id : (cc.val.set id.val (some c))[id.val]? = some (some c) :=
    List.getElem?_set_self hidl
  rw [alloc.vec.Vec.set_val_eq] at ho
  cases o' with
  | none =>
    simp only [Option.isNone_none, ↓reduceIte]
    have ho' : (alloc.vec.Vec.set cc id (some c)).val[c.val]? = some none := by
      rw [alloc.vec.Vec.set_val_eq]; exact ho
    step with index_mut_usize_spec' ho' as ⟨q3, hq3⟩
    subst hq3
    have hne : c.val ≠ id.val := fun e => by rw [e, hC1id] at ho; cases ho
    have hC : (alloc.vec.Vec.set (alloc.vec.Vec.set cc id (some c)) c (some c)).val =
        if (cc.val.set id.val (some c))[c.val]? = some none then
          (cc.val.set id.val (some c)).set c.val (some c) else cc.val.set id.val (some c) := by
      rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq]
      simp only [ho, ↓reduceIte]
    refine ⟨hext, hw, hcs, hctx,
      keeps_decide h1 hid2 hc2 hd (keepsR_trans hkp hkpad) hC rfl rfl rfl rfl rfl rfl rfl rfl,
      ps2, T, hps.trans hpre, hG, worldRep_decide h1 hid2 hc2 hd hcc hsw
      hcan hok hks' hC hS, hroom', hT', hR', π, c, hd, ?_, hc2⟩
    show (alloc.vec.Vec.set (alloc.vec.Vec.set cc id (some c)) c (some c)).val[id.val]? = _
    rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne hne, hC1id]
  | some j =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    have hC : (alloc.vec.Vec.set cc id (some c)).val =
        if (cc.val.set id.val (some c))[c.val]? = some none then
          (cc.val.set id.val (some c)).set c.val (some c) else cc.val.set id.val (some c) := by
      rw [alloc.vec.Vec.set_val_eq, ho]
      simp
    rw [spec_ok]
    refine ⟨hext, hw, hcs, hctx,
      keeps_decide h1 hid2 hc2 hd (keepsR_trans hkp hkpad) hC rfl rfl rfl rfl rfl rfl rfl rfl,
      ps2, T, hps.trans hpre, hG, worldRep_decide h1 hid2 hc2 hd hcc hsw
      hcan hok hks' hC hS, hroom', hT', hR', π, c, hd, ?_, hc2⟩
    show (alloc.vec.Vec.set cc id (some c)).val[id.val]? = _
    rw [alloc.vec.Vec.set_val_eq, hC1id]

/-! ## `World::canonicalize` -/

/-- **`World::canonicalize`** of the place `ρ` of `id`: the loop of the model from `ρ`; it decides
`ρ` as the place the loop of the model ends at (`Done`), or gives a place on the walk to the root
met at a state of it, within the room. -/
theorem canonicalize_spec {nodes : List ir.program.Node} (hn : WfExprs nodes) {w : World}
    {wid : Bool} {g : Nat → Nat} {G : List Key → Prop} {ρ : Place} (hg : Grows g)
    (hK : KidsSpec nodes g) (h64 : Usize.max = 2 ^ 64 - 1)
    (hM : CanonModel w wid G ρ) {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} (hwalk : WalkSpec nodes W.ctx w wid g)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hsite : SiteSpec nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WorldRep nodes heap W w wid ps T) (hG : G T) {id : Usize} (hid : ps[id.val]? = some ρ)
    (hroomF : (turnF g)^[(Place.path ρ).length + 1] (load W heap ps) + 2 ≤ Usize.max)
    (hroomT : T.length + (Place.path ρ).length + 3 ≤ Usize.max)
    (hroomR : W.reached.entries.val.length + (Place.path ρ).length + 3 ≤ Usize.max) :
    eval.query.world.World.canonicalize W heap id ⦃ CPost nodes w wid g G ρ id W heap ps T ⦄ := by
  unfold eval.query.world.World.canonicalize
  step with placeTable_place_spec h.table hid as ⟨cur, hcur, hcurt⟩
  unfold eval.query.world.World.canonicalize_loop
  apply loop.spec_decr_nat (measure := cmeasure nodes)
    (inv := fun x => ∃ W' heap' cur' swaps' start' more', x = ctup W' heap' cur' swaps' start' more' ∧
      CInv nodes w wid g G ρ W heap ps T W' heap' cur' swaps' start' more')
  · rintro x ⟨W', heap', cur', swaps', start', more', rfl, hI⟩
    dsimp only [ctup]
    cases more' with
    | true =>
      refine spec_mono (canon_turn hn hg hK h64 hM hwalk hreq hsite hroomF hroomT hroomR id hI) ?_
      rintro (y | x') hr
      · exact hr
      · dsimp only [ctup] at hr
        exact hr
    | false =>
      refine spec_mono (canon_end hn hg hM hroomF hid hI) ?_
      rintro (y | y) hy
      · exact hy.elim
      · exact hy
  · refine ⟨W, heap, cur, alloc.vec.Vec.new eval.query.canon.Swap, 0#usize, true, rfl,
      heapExtends_refl heap, hw, hcs, rfl, keepsR_refl W, ps, T, ρ, [], List.prefix_refl _, hG, h, hcur,
      .nil, rfl,
      trivial, .refl, fun h => absurd h (by simp), by simp, by simp, ?_, by simp, by simp, by simp⟩
    simp

end Lemma.Link.QueryWorld
