module
public import Proofs.Query.RustWorldGlobalWild

/-! Part C9d of goal 5: the walk of `world.rs` (`position_after`, `walk_step`, `walk_steps`, `walk`)
from the root along a key, one application or one row at a time, and the instances at its end
(`AInstanceAt`, at the keys that match it when `wild`) with what the ways to them read, the lists of
rows read on the way (`UnitReads.list`), or a place on the way that is not finished (`WalkDem`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## States at a key -/

theorem covers_iff {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    {P Q : Instance → Prop} (hPQ : ∀ J, P J ↔ Q J) {L : List eval.query.world.Reached}
    (h : Covers nodes heap ps P L) : Covers nodes heap ps Q L := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun x hx => ?_, fun J hJ => h3 J ((hPQ J).mpr hJ)⟩
  obtain ⟨J, hJ, hP⟩ := h2 x hx
  exact ⟨J, hJ, (hPQ J).mp hP⟩

/-! ## `position_after` and `walk_step` -/

/-- The segment of a key at `i` and its part of the key. -/
theorem seg_at {segs : Slice eval.heap.Seg} {R : Key} (hR : List.Forall₂ SegRep segs.val R)
    {i : Nat} {s : eval.heap.Seg} (hs : segs.val[i]? = some s) :
    ∃ g, R[i]? = some g ∧ SegRep s g := by
  obtain ⟨a, b, ha, hb, hab⟩ := forall₂_getElem?_both hR (List.getElem?_eq_some_iff.mp hs).1
  rw [hs] at ha
  cases ha
  exact ⟨b, hb, hab⟩

/-- **`position_after`**: the position after the label at `i`, if one follows it. -/
theorem position_after_spec {segs : Slice eval.heap.Seg} {R : Key}
    (hR : List.Forall₂ SegRep segs.val R) {i : Usize} (hi : i.val < segs.val.length) :
    eval.query.world.position_after segs i ⦃ o =>
      (∀ j, o = some j → R[i.val + 1]? = some (.position j.val)) ∧
      (o = none → ∀ j', R[i.val + 1]? ≠ some (.position j')) ⦄ := by
  have hmax : segs.val.length ≤ Usize.max := segs.property
  have hRl := hR.length_eq
  unfold eval.query.world.position_after
  obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
  have hi1' : i1.val = i.val + 1 := by simpa using hi1v
  rw [hi1, bind_ok]
  by_cases hlt : i1 < Slice.len segs
  · simp only [hlt, ↓reduceIte]
    have hlt' : i1.val < segs.val.length := by simpa using hlt
    obtain ⟨x, hx⟩ : ∃ x, segs.val[i1.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
    rw [slice_index_ok hx, bind_ok]
    obtain ⟨g, hg, hxg⟩ := seg_at hR hx
    rw [hi1'] at hg
    cases x with
    | Label u =>
      simp only [spec_ok]
      refine ⟨fun j hj => (by cases hj), fun _ j' h => ?_⟩
      rw [hg] at h
      cases h
      exact hxg
    | Application u =>
      simp only [spec_ok]
      refine ⟨fun j hj => (by cases hj), fun _ j' h => ?_⟩
      rw [hg] at h
      cases h
      exact hxg
    | Position u =>
      simp only [spec_ok]
      refine ⟨fun j hj => ?_, fun h => by cases h⟩
      cases hj
      cases g with
      | position j' =>
        have : u.val = j' := hxg.1
        rw [hg, this]
      | label _ => exact absurd hxg id
      | application _ => exact absurd hxg id
  · simp only [hlt, ↓reduceIte, spec_ok]
    have : ¬ i1.val < segs.val.length := by simpa using hlt
    refine ⟨fun j hj => (by cases hj), fun _ j' h => ?_⟩
    have := (List.getElem?_eq_some_iff.mp h).1
    omega

/-- The load after one step of a walk, an application or a row. -/
def stepW (g : Nat → Nat) (n : Nat) : Nat := 4 * (loopF (appF g) n + loopF (rowStF g) n) + 8

theorem grows_stepW {g : Nat → Nat} (hg : Grows g) : Grows (stepW g) := by
  have hA := grows_loopF (grows_appF hg)
  have hR := grows_loopF (grows_rowStF hg)
  refine ⟨fun a b h => ?_, fun n => ?_⟩
  · have := hA.1 h; have := hR.1 h; unfold stepW; omega
  · have := hA.2 n; unfold stepW; omega


/-- What a step of a walk gives. -/
def WalkStepPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (wild : Bool) (R : Key) (i : Nat)
    (q : core.result.Result (alloc.vec.Vec eval.query.world.Reached × Usize) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet) : Prop :=
  ∃ ps', Stp nodes w wid T W heap ps q.2.1 q.2.2.1 ps' ∧
    load q.2.1 q.2.2.1 ps' ≤ stepW g (load W heap ps) ∧ ReadsOk ps' q.2.2.2 ∧
    (∀ next i', q.1 = .Ok (next, i') → i < i'.val ∧ i'.val ≤ R.length ∧
      (i'.val < R.length → walkable (R.take i'.val) = true) ∧
      AtKeyW nodes w q.2.2.1 ps' wild (R.take i'.val) next.val ∧
      next.val.length ≤ q.2.2.1.cells.val.length ∧
      ∀ ρ, Holds ps' q.2.2.2 ρ ↔ LRd w wild R i'.val ρ) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ WalkDem w (WTo wild R) σ ∧
      Unfin q.2.1 ps' σ) ∧
    (CellsSmall heap → CellsSmall q.2.2.1)

/-- **`World::walk_step`**: from the states at the keys that the walkable prefix `R.take i` stands
for (those that match it when `wild`), each reading what a way to its instance reads, the states after
the next application or row of `R`, the part of `R` after it, and the lists of rows read before it;
at a label alone or a position, no states and the end of `R`. A key walked `wild` has no position
`0`. -/
theorem walk_step_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {segs : Slice eval.heap.Seg} {R : Key} (hR : List.Forall₂ SegRep segs.val R)
    {wild : Bool} (hz : wild = true → Segment.position 0 ∉ R)
    {i : Usize} (hi : i.val < R.length) (hwk : walkable (R.take i.val) = true)
    {states : Slice eval.query.world.Reached}
    (hat : AtKeyW nodes w heap ps wild (R.take i.val) states.val)
    (hsl : states.val.length ≤ heap.cells.val.length)
    {lists : eval.query.table.IdSet} (hls : ReadsOk ps lists)
    (hlr : ∀ ρ, Holds ps lists ρ ↔ LRd w wild R i.val ρ)
    (hroom : stepW g (load W heap ps) ≤ Usize.max) :
    eval.query.world.World.walk_step W heap segs i states wild lists ⦃
      WalkStepPost nodes w wid T g W heap ps wild R i.val ⦄ := by
  have hRl := hR.length_eq
  have hmax : segs.val.length ≤ Usize.max := segs.property
  have hA := grows_loopF (grows_appF hg)
  have hRS := grows_loopF (grows_rowStF hg)
  have hL : heap.cells.val.length ≤ load W heap ps := by unfold load; omega
  have hst : ∀ x ∈ states.val, ∃ I, InstanceRep nodes heap x.«instance».val I := fun x hx => by
    obtain ⟨J, hJ, -⟩ := hat.1.2.1 x hx
    exact ⟨J, hJ⟩
  unfold eval.query.world.World.walk_step
  obtain ⟨s, hs⟩ : ∃ s, segs.val[i.val]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [slice_index_ok hs, bind_ok]
  obtain ⟨gs, hg', hsg⟩ := seg_at hR hs
  have hlenv : (Slice.len segs).val = R.length := by rw [Slice.len_val]; exact hRl
  have hEmpty : ∀ (hns : NoStep R i.val),
      WalkStepPost nodes w wid T g W heap ps wild R i.val
        (core.result.Result.Ok (alloc.vec.Vec.new eval.query.world.Reached, Slice.len segs),
          W, heap, lists) := by
    intro hns
    refine ⟨ps, Stp.refl hw h, show load W heap ps ≤ stepW g (load W heap ps) by
      have := hA.2 (load W heap ps); unfold stepW; omega, hls, fun next i' hr => ?_,
      fun e he => (by cases he), id⟩
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [hlenv]
    refine ⟨by omega, by omega, fun h' => by omega, ?_, by simp,
      fun ρ => (hlr ρ).trans (lRd_le (Nat.le_of_lt hi) (no_after_bad hwk hns) ρ).symm⟩
    rw [List.take_length]
    exact atKeyW_nil (no_wat_bad hi hwk hns)
  cases s with
  | Position u =>
    simp only [spec_ok]
    apply hEmpty
    cases gs with
    | position _ => exact noStep_pos hg'
    | label _ => exact absurd hsg id
    | application _ => exact absurd hsg id
  | Label u =>
    cases gs with
    | position _ => exact absurd hsg id
    | application _ => exact absurd hsg id
    | label l' =>
    obtain ⟨hul, hl⟩ := hsg
    dsimp only
    refine spec_bind (position_after_spec hR (by omega)) ?_
    intro o ⟨ho1, ho2⟩
    cases o with
    | none =>
      simp only [spec_ok]
      exact hEmpty (noStep_label hg' (fun j' hj' => ho2 rfl j' hj'))
    | some j =>
      have hj := ho1 j rfl
      have hjz : wild = true → j.val ≠ 0 := fun hwd h0 =>
        hz hwd (by rw [← h0]; exact List.mem_of_getElem? hj)
      dsimp only
      have hRB : 4 * loopF (rowStF g) (load W heap ps) + 8 ≤ Usize.max := by
        unfold stepW at hroom; omega
      have hi2 : i.val + 2 ≤ R.length := (List.getElem?_eq_some_iff.mp hj).1
      have hkey : R.take (i.val + 2) = R.take i.val ++ [.label l', .position j.val] := by
        rw [show i.val + 2 = (i.val + 1) + 1 by omega, List.take_add_one, List.take_add_one, hg', hj]
        simp
      step with row_step_spec E hg hK hwe hc hreq hw h hst hat.1.1 (by omega)
        (l := u) (by omega) j wild hls hRB as ⟨r, W1, heap1, lists1, hpost⟩
      obtain ⟨ps1, hS1, hl1, hls1, hok, herr, hsm1⟩ := hpost
      dsimp only at hS1 hl1 hls1 hok herr hsm1
      have hl1' : load W1 heap1 ps1 ≤ stepW g (load W heap ps) := by unfold stepW; omega
      cases r with
      | Ok next =>
        obtain ⟨i2, hi2e, hi2v⟩ := usize_add_ok (x := i) (y := 2#usize) (by simp; omega)
        have hi2' : i2.val = i.val + 2 := by simpa using hi2v
        dsimp only
        rw [hi2e, bind_ok, spec_ok]
        obtain ⟨hcov, hnl, hlists, hsnd, hcmp⟩ := hok next rfl
        refine ⟨ps1, hS1, hl1', hls1, fun next' i' hr => ?_, fun e he => (by cases he), hsm1⟩
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        rw [hi2']
        have h1 : R[i.val]? = some (.label u.val) := by rw [hul]; exact hg'
        refine ⟨by omega, hi2, fun _ => ?_, ?_, hnl, fun ρ => ?_⟩
        · rw [hkey, walkable_append _ hwk]; rfl
        · rw [hkey, ← hul]
          exact ⟨covers_iff (row_wat hat u.val j hjz) hcov,
            rdSound_imp (fun J ρ hq => (row_wrd hat u.val j hjz J ρ).mp hq) hsnd,
            rdComplete_imp (fun J ρ hq => (row_wrd hat u.val j hjz J ρ).mpr hq) hcmp⟩
        · rw [hlists, hlr, list_wrd hat, lRd_row h1 hj]
      | Err q =>
        dsimp only
        rw [spec_ok]
        refine ⟨ps1, hS1, hl1', hls1, fun next' i' hr => (by cases hr), fun e he => ?_, hsm1⟩
        injection he with he
        subst he
        obtain ⟨σ, hpσ, ⟨I, ⟨x, hx, hxI⟩, D, m, hD', hm, hr, hσ⟩, hu⟩ := herr q rfl
        obtain ⟨κ, rs, hκ, hA'⟩ := stateOf_wat hat hx hxI
        have hK' : WTo wild R (κ ++ [.label u.val, .position j.val]) :=
          wto_of ((wmatch_row hjz).mpr ⟨κ, j.val, rfl, hκ, Or.inl rfl⟩)
            (by rw [hul, ← hkey]; exact List.take_prefix _ _)
        refine ⟨σ, hpσ, ?_, hu⟩
        rcases hσ with rfl | ⟨e, Ψ, ht, rfl⟩
        · exact WalkDem.list hA' hK' hD' hm hr
        · exact WalkDem.elem hA' hK' hD' hm hr ht
  | Application u =>
    cases gs with
    | position _ => exact absurd hsg id
    | label _ => exact absurd hsg id
    | application n' =>
    obtain ⟨hun, hn⟩ := hsg
    dsimp only
    have hRA : 4 * loopF (appF g) (load W heap ps) + 3 ≤ Usize.max := by
      unfold stepW at hroom; omega
    have hkey : R.take (i.val + 1) = R.take i.val ++ [.application n'] := by
      rw [List.take_add_one, hg']; simp
    step with app_step_spec E hg hK hwe hc hw h hst hat.1.1 (by omega) (n := u) (by omega) hRA as
      ⟨r, W1, heap1, hpost⟩
    obtain ⟨ps1, hS1, hl1, hok, herr, hsm1⟩ := hpost
    dsimp only at hS1 hl1 hok herr hsm1
    have hl1' : load W1 heap1 ps1 ≤ stepW g (load W heap ps) := by unfold stepW; omega
    cases r with
    | Ok next =>
      obtain ⟨i2, hi2e, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      dsimp only
      rw [hi2e, bind_ok, spec_ok]
      obtain ⟨hcov, hnl, hsnd, hcmp⟩ := hok next rfl
      refine ⟨ps1, hS1, hl1', readsOk_mono hS1.pre hls, fun next' i' hr => ?_,
        fun e he => (by cases he), hsm1⟩
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hi2']
      have h1 : R[i.val]? = some (.application u.val) := by rw [hun]; exact hg'
      refine ⟨by omega, by omega, fun _ => ?_, ?_, hnl, fun ρ => ?_⟩
      · rw [hkey, walkable_append _ hwk]; rfl
      · rw [hkey, ← hun]
        exact ⟨covers_iff (app_wat hat u.val) hcov,
          rdSound_imp (fun J ρ hq => (app_wrd hat u.val J ρ).mp hq) hsnd,
          rdComplete_imp (fun J ρ hq => (app_wrd hat u.val J ρ).mpr hq) hcmp⟩
      · rw [holds_iff hS1.pre hls, hlr, lRd_app h1]
    | Err q =>
      dsimp only
      rw [spec_ok]
      refine ⟨ps1, hS1, hl1', readsOk_mono hS1.pre hls, fun next' i' hr => (by cases hr),
        fun e he => ?_, hsm1⟩
      injection he with he
      subst he
      obtain ⟨σ, hpσ, ⟨I, ⟨x, hx, hxI⟩, l, e, he, rfl⟩, hu⟩ := herr q rfl
      obtain ⟨κ, rs, hκ, hA'⟩ := stateOf_wat hat hx hxI
      exact ⟨_, hpσ, WalkDem.app hA' (wto_of (wmatch_app.mpr ⟨κ, rfl, hκ⟩)
        (by rw [hun, ← hkey]; exact List.take_prefix _ _)) he, hu⟩

/-! ## `walk_steps` -/

/-- The invariant of the loop of `walk_steps`. -/
abbrev WalkStepsInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (g : Nat → Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (wild : Bool) (R : Key)
    (q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet ×
      alloc.vec.Vec eval.query.world.Reached × Usize) : Prop :=
  ∃ ps', q.2.2.2.2.val ≤ R.length ∧
    (q.2.2.2.2.val < R.length → walkable (R.take q.2.2.2.2.val) = true) ∧
    Stp nodes w wid T W0 heap0 ps0 q.1 q.2.1 ps' ∧
    load q.1 q.2.1 ps' ≤ (stepW g)^[q.2.2.2.2.val] (load W0 heap0 ps0) ∧ ReadsOk ps' q.2.2.1 ∧
    AtKeyW nodes w q.2.1 ps' wild (R.take q.2.2.2.2.val) q.2.2.2.1.val ∧
    q.2.2.2.1.val.length ≤ q.2.1.cells.val.length ∧
    (∀ ρ, Holds ps' q.2.2.1 ρ ↔ LRd w wild R q.2.2.2.2.val ρ) ∧
    (CellsSmall heap0 → CellsSmall q.2.1)

/-- What `walk_steps` gives. -/
def WalkStepsPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (wild : Bool)
    (R : Key) (B : Nat)
    (q : core.result.Result (alloc.vec.Vec eval.query.world.Reached × Usize) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet) : Prop :=
  ∃ ps', Stp nodes w wid T W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ B ∧
    ReadsOk ps' q.2.2.2 ∧
    (∀ st i', q.1 = .Ok (st, i') → i'.val ≤ R.length ∧ AtKeyW nodes w q.2.2.1 ps' wild R st.val ∧
      (∀ ρ, Holds ps' q.2.2.2 ρ ↔ LRd w wild R R.length ρ) ∧
      st.val.length ≤ q.2.2.1.cells.val.length) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ WalkDem w (WTo wild R) σ ∧
      Unfin q.2.1 ps' σ) ∧
    (CellsSmall heap0 → CellsSmall q.2.2.1)

/-- **`World::walk_steps`**: from the states at the root, the states at the keys that `R` stands
for (those that match it when `wild`) with what the ways to them read, and the lists of rows read on
the way; or a place on the way that is not finished. A key walked `wild` has no position `0`. -/
theorem walk_steps_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T)
    {segs : Slice eval.heap.Seg} {R : Key} (hR : List.Forall₂ SegRep segs.val R)
    {wild : Bool} (hz : wild = true → Segment.position 0 ∉ R)
    (hRl : R.length ≤ load W heap ps)
    {start : alloc.vec.Vec eval.query.world.Reached}
    (hat : AtKeyW nodes w heap ps wild [] start.val)
    (hsl : start.val.length ≤ heap.cells.val.length)
    {lists : eval.query.table.IdSet} (hls : ReadsOk ps lists)
    (hlr : ∀ ρ, Holds ps lists ρ ↔ LRd w wild R 0 ρ)
    (hroom : loopF (stepW g) (load W heap ps) ≤ Usize.max) :
    eval.query.world.World.walk_steps W heap segs start wild lists ⦃
      WalkStepsPost nodes w wid T W heap ps wild R (loopF (stepW g) (load W heap ps)) ⦄ := by
  have hF := grows_stepW hg
  have hsR := hR.length_eq
  unfold eval.query.world.World.walk_steps eval.query.world.World.walk_steps_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet ×
      alloc.vec.Vec eval.query.world.Reached × Usize => R.length + 1 - q.2.2.2.2.val)
    (inv := WalkStepsInv nodes w wid T g W heap ps wild R)
  · rintro ⟨W1, heap1, lists1, st, i⟩ ⟨ps1, hi, hwk, hS1, hl1, hls1, hat1, hsl1, hlr1, hsm1⟩
    dsimp only at hi hwk hS1 hl1 hls1 hat1 hsl1 hlr1 hsm1 ⊢
    unfold eval.query.world.World.walk_steps_loop.body
    have hlB : load W1 heap1 ps1 ≤ loopF (stepW g) (load W heap ps) :=
      hl1.trans (loop_le hF (hi.trans hRl))
    have hdone : ∀ (hend : i.val = R.length ∨ st.val = []),
        WalkStepsPost nodes w wid T W heap ps wild R (loopF (stepW g) (load W heap ps))
          (core.result.Result.Ok (st, i), W1, heap1, lists1) := by
      intro hend
      refine ⟨ps1, hS1, hlB, hls1, fun st' i' hr => ?_, fun e he => (by cases he), hsm1⟩
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨hi, ?_⟩
      suffices hs : AtKeyW nodes w heap1 ps1 wild R st.val ∧
          ∀ ρ, Holds ps1 lists1 ρ ↔ LRd w wild R R.length ρ from ⟨hs.1, hs.2, hsl1⟩
      have hlt : i.val < R.length ∨ i.val = R.length := by omega
      rcases hlt with hlt | he'
      · rcases hend with he | he
        · omega
        have hat0 : AtKeyW nodes w heap1 ps1 wild (R.take i.val) [] := by rw [← he]; exact hat1
        refine ⟨?_, fun ρ => (hlr1 ρ).trans
          (lRd_le (Nat.le_of_lt hlt) (no_after_empty (hwk hlt) hat0) ρ).symm⟩
        rw [he]
        refine atKeyW_nil (fun J hJ => ?_)
        obtain ⟨κ, rs, hκ, hA⟩ := hJ
        rw [← List.take_append_drop i.val R] at hκ
        obtain ⟨a, b, rfl, ha, -⟩ := wmatch_append hκ
        obtain ⟨I, rs', hI⟩ := ainst_prefix hA a b rfl (by rw [wmatch_walkable ha]; exact hwk hlt)
        obtain ⟨x, hx, -⟩ := hat0.1.2.2 I ⟨a, rs', ha, hI⟩
        cases hx
      · rw [he', List.take_length] at hat1
        rw [he'] at hlr1
        exact ⟨hat1, hlr1⟩
    by_cases hlt : i < Slice.len segs
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < R.length := by rw [← hsR]; simpa using hlt
      rw [show alloc.vec.Vec.is_empty st = ok (decide (st.length = 0)) from rfl, bind_ok]
      by_cases hemp : st.val.length = 0
      · have : decide (st.length = 0) = true := by simpa using hemp
        rw [this]
        simp only [↓reduceIte, spec_ok]
        exact hdone (Or.inr (List.eq_nil_of_length_eq_zero hemp))
      · have : decide (st.length = 0) = false := by simpa using hemp
        rw [this]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hroom1 : stepW g (load W1 heap1 ps1) ≤ Usize.max :=
          (iterate_succ_le hF hl1 (show i.val + 1 ≤ load W heap ps by omega)).trans hroom
        have hc1 : WCtx nodes W1.ctx w := hS1.ctx ▸ hc
        have hreq1 : RequestRep heap1 W1.ctx.request w.ctx.req := by
          rw [hS1.ctx]; exact gv_requestRep_ext hS1.ext hreq
        have hdv : (alloc.vec.Vec.deref st).val = st.val := by simp [alloc.vec.Vec.deref]
        step with walk_step_spec E hg hK hwe hc1 hreq1 hS1.wf hS1.rep hR hz hlt' (hwk hlt')
          (states := alloc.vec.Vec.deref st) (by rw [hdv]; exact hat1) (by rw [hdv]; exact hsl1)
          hls1 hlr1 hroom1 as ⟨r, W2, heap2, lists2, hpost⟩
        obtain ⟨ps2, hS2, hl2, hls2, hok, herr, hsm2⟩ := hpost
        dsimp only at hS2 hl2 hls2 hok herr hsm2
        have hl2k : ∀ i' : Nat, i.val < i' → load W2 heap2 ps2 ≤ (stepW g)^[i'] (load W heap ps) :=
          fun i' hi' => hl2.trans (iterate_succ_le hF hl1 hi')
        cases r with
        | Ok val =>
          obtain ⟨next, after⟩ := val
          rw [branch_ok', bind_ok]
          show (ok (cont (W2, heap2, lists2, next, after)) : Result _) ⦃ _ ⦄
          rw [spec_ok]
          obtain ⟨hia, hal, hwa, hata, hnl, hlra⟩ := hok next after rfl
          exact ⟨⟨ps2, hal, hwa, hS1.trans hS2, hl2k _ hia, hls2, hata, hnl, hlra,
            fun h => hsm2 (hsm1 h)⟩,
            show R.length + 1 - after.val < R.length + 1 - i.val by omega⟩
        | Err q =>
          rw [branch_err', bind_ok]
          simp only [from_residual_err', bind_ok, spec_ok]
          obtain ⟨σ, hpσ, hD, hu⟩ := herr q rfl
          refine ⟨ps2, hS1.trans hS2, hl2.trans ?_, hls2, fun st' i' hr => (by cases hr),
            fun e he => ?_, fun h => hsm2 (hsm1 h)⟩
          · exact (iterate_succ_le hF hl1 (show i.val + 1 ≤ load W heap ps by omega))
          · injection he with he
            subst he
            exact ⟨σ, hpσ, hD, hu⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : ¬ i.val < R.length := by rw [← hsR]; simpa using hlt
      exact hdone (Or.inl (by omega))
  · exact ⟨ps, by simp, fun _ => by simp [walkable], Stp.refl hw h, by simp, hls,
      by simpa using hat, hsl, fun ρ => (by simpa using hlr ρ), id⟩

/-! ## `walk` -/

/-- The only instance at the empty key is the root, reached without reading. -/
theorem ainst_nil {w : World} {J : Instance} {rs : List Place} (h : AInstanceAt w [] J rs) :
    J = .mk w.ctx.prog.root [] [] ∧ rs = [] := by
  generalize hK : ([] : Key) = K at h
  cases h with
  | root => exact ⟨rfl, rfl⟩
  | app _ _ _ _ => simp at hK
  | row _ _ _ _ _ _ _ => simp at hK

/-- The load after a walk: the root, then a step for each part of the key. -/
def walkG (g : Nat → Nat) (n : Nat) : Nat := loopF (stepW g) (n + 2)

theorem grows_walkG {g : Nat → Nat} (hg : Grows g) : Grows (walkG g) := by
  have hL := grows_loopF (grows_stepW hg)
  exact ⟨fun a b h => hL.1 (by omega), fun n => by have := hL.2 (n + 2); unfold walkG; omega⟩

/-- What `World::walk` gives. -/
def WalkOut (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (wild : Bool)
    (R : Key) (B : Nat)
    (r : core.result.Result (alloc.vec.Vec eval.query.world.Reached × eval.query.table.IdSet)
      eval.outcome.Place × eval.query.world.World × eval.heap.Heap) : Prop :=
  ∃ ps', Stp nodes w wid T W heap ps r.2.1 r.2.2 ps' ∧ load r.2.1 r.2.2 ps' ≤ B ∧
    (CellsSmall heap → CellsSmall r.2.2) ∧
    match r.1 with
    | .Ok x => AtKeyW nodes w r.2.2 ps' wild R x.1.val ∧ ReadsOk ps' x.2 ∧
        (∀ ρ, Holds ps' x.2 ρ ↔ LRd w wild R R.length ρ) ∧ x.1.val.length ≤ r.2.2.cells.val.length
    | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ WalkDem w (WTo wild R) σ ∧ Unfin r.2.1 ps' σ

/-- **`World::walk`**: the states at the keys that the key `R` of the root stands for (those that
match it when `wild`, `Key.Matches`), each reading what a way to its instance reads
(`AInstanceAt`), and the lists of rows read on the way (`UnitReads.list`); or a place on the way
that is not finished (`WalkDem`); with the load grown to at most `walkG g`. A key walked `wild` has
no position `0`. -/
theorem walk_spec {nodes : List ir.program.Node} {w : World} {A : Annotations} {L : Limits}
    (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) {root : Usize} {R : Key}
    (hp : PathRep heap root.val R) {wild : Bool} (hz : wild = true → Segment.position 0 ∉ R)
    (hroom : walkG g (load W heap ps) + 2 ≤ Usize.max) :
    eval.query.world.World.walk W heap root wild ⦃
      WalkOut nodes w wid T W heap ps wild R (walkG g (load W heap ps)) ⦄ := by
  have hGL := grows_loopF (grows_stepW hg)
  have hL : heap.cells.val.length + ps.length ≤ load W heap ps := by unfold load; omega
  have hLG : load W heap ps + 2 ≤ walkG g (load W heap ps) := hGL.2 _
  unfold eval.query.world.World.walk
  refine spec_bind (Encode.path_segments_spec heap hw root R hp) ?_
  rintro segs ⟨hR, hsl⟩
  have hrl : root.val < heap.cells.val.length := hp.lt
  obtain ⟨rid, heap1, hmk, hst1, hrid⟩ := make_instance_step hwe hw (by omega)
    hc.agree.prog.2.2.1 (p := 0#usize) (PathRep.nil (by simpa using hw.1))
  have hsm1 := make_instance_small hwe hw (by omega) hc.agree.prog.2.2.1 (p := 0#usize)
    (PathRep.nil (by simpa using hw.1)) hmk
  rw [hmk, bind_ok]
  obtain ⟨hS1, hl1⟩ := Stp.heap h hst1
  step with idSet_new_spec as ⟨is, his⟩
  obtain ⟨st, hst, hstv⟩ := vpush_ok (alloc.vec.Vec.new eval.query.world.Reached)
    ({ «instance» := rid, reads := is } : eval.query.world.Reached)
    (by simp [alloc.vec.Vec.new]; scalar_tac)
  rw [hst, bind_ok]
  have hdv : (alloc.vec.Vec.deref segs).val = segs.val := by simp [alloc.vec.Vec.deref]
  have hR' : List.Forall₂ SegRep (alloc.vec.Vec.deref segs).val R := by rw [hdv]; exact hR
  have hrok : ReadsOk ps is := ⟨[], his, by simp⟩
  have hx1 : ∀ x ∈ st.val, x = { «instance» := rid, reads := is } := fun x hx => by
    rw [hstv] at hx
    simpa [alloc.vec.Vec.new] using hx
  have hat : AtKeyW nodes w heap1 ps wild [] st.val := by
    refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun J hJ => ?_⟩, fun x hx => ?_, fun J ρ hJ => ?_⟩
    · rw [hx1 x hx]
      exact hrok
    · rw [hx1 x hx]
      exact ⟨_, hrid, [], [], wmatch_nil.mpr rfl, AInstanceAt.root⟩
    · obtain ⟨κ, rs, hκ, hJ⟩ := hJ
      rw [wmatch_nil.mp hκ] at hJ
      rw [(ainst_nil hJ).1]
      exact ⟨{ «instance» := rid, reads := is }, by rw [hstv]; simp [alloc.vec.Vec.new], hrid⟩
    · rw [hx1 x hx]
      exact ⟨_, hrid, fun ρ hρ => absurd hρ (holds_empty his ρ)⟩
    · obtain ⟨κ, rs, hκ, hA, hρ⟩ := hJ
      rw [wmatch_nil.mp hκ] at hA
      rw [(ainst_nil hA).2] at hρ
      cases hρ
  have hRl : R.length ≤ load W heap1 ps := by
    have := hR.length_eq
    have : heap.cells.val.length ≤ heap1.cells.val.length := hst1.1.1.length_le
    have : heap1.cells.val.length + ps.length ≤ load W heap1 ps := by unfold load; omega
    omega
  have hroom1 : loopF (stepW g) (load W heap1 ps) ≤ Usize.max :=
    (hGL.1 hl1).trans (by unfold walkG at hroom; omega)
  have hstl : st.val.length ≤ heap1.cells.val.length := by
    rw [hstv]; have := instanceRep_lt hrid; simp [alloc.vec.Vec.new]; omega
  step with walk_steps_spec E hg hK hwe hc (gv_requestRep_ext hst1.1 hreq) hst1.2.1 hS1.rep hR'
    hz hRl hat hstl hrok (fun ρ => ⟨fun h' => absurd h' (holds_empty his ρ),
      fun h' => absurd h' lRd_zero⟩) hroom1 as ⟨r, W2, heap2, lists, hpost⟩
  obtain ⟨ps2, hS2, hl2, hls, hok, herr, hsm2⟩ := hpost
  dsimp only at hS2 hl2 hls hok herr hsm2
  have hsm : CellsSmall heap → CellsSmall heap2 := fun h => hsm2 (hsm1 h)
  have hS := hS1.trans hS2
  have hl2' : load W2 heap2 ps2 ≤ walkG g (load W heap ps) := hl2.trans (hGL.1 hl1)
  cases r with
  | Ok val =>
    obtain ⟨st1, i⟩ := val
    rw [branch_ok', bind_ok]
    obtain ⟨hil, hat2, hlr2, hsl2⟩ := hok st1 i rfl
    show (do
      massert (¬ (i > alloc.vec.Vec.len segs))
      ok (core.result.Result.Ok (st1, lists), W2, heap2)) ⦃ _ ⦄
    rw [(massert_ok _).mpr (by have := hR.length_eq; simp; omega), bind_ok, spec_ok]
    exact ⟨ps2, hS, hl2', hsm, hat2, hls, hlr2, hsl2⟩
  | Err q =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    exact ⟨ps2, hS, hl2', hsm, herr q rfl⟩

/-- **`walkSpec_holds`**: `World::walk` (not `wild`) gives the instances at the key `R` of the root
(`AInstanceAt`), or a place on the way to it that is not finished (`WalkDem`), with the load grown
to at most `walkG g`. -/
theorem walkSpec_holds {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World}
    {A : Annotations} {L : Limits} (E : Demand.Env w A L) {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) (hc : WCtx nodes ctx w) (wid : Bool) :
    WalkSpec nodes ctx w wid (walkG g) := by
  intro W heap ps T root R hctx hreq hw h hp hroom
  subst hctx
  refine spec_mono (walk_spec E hg hK hwe hc hreq hw h hp (wild := false) (fun h' => by cases h')
    hroom) ?_
  rintro ⟨r, W', heap'⟩ ⟨ps', hS, hl, hsm, hm⟩
  refine ⟨hS.ext, hS.wf, hsm, hS.ctx, hS.keeps, hS.classes, hS.reached, ps', hS.pre, hl, hS.rep, ?_⟩
  cases r with
  | Ok x =>
    intro I
    constructor
    · rintro ⟨s, hs, hsI⟩
      obtain ⟨J, hJ, κ, rs, hκ, hA⟩ := hm.1.1.2.1 s hs
      rw [Lists.instanceFun hsI _ hJ, ← show κ = R from hκ]
      exact ⟨rs, hA⟩
    · rintro ⟨rs, hA⟩
      exact hm.1.1.2.2 I ⟨R, rs, rfl, hA⟩
  | Err q => exact hm

/-- `walkSpec_holds` at the cells held of `kidsSpec_holds`: the `WalkSpec` the callers of `ensure`
can take, at `walkG kidsG`. -/
theorem walkSpec_kidsG {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World}
    {A : Annotations} {L : Limits} (E : Demand.Env w A L) (hwe : WfExprs nodes)
    (hc : WCtx nodes ctx w) (wid : Bool) : WalkSpec nodes ctx w wid (walkG kidsG) :=
  walkSpec_holds E grows_kidsG (kidsSpec_holds nodes) hwe hc wid

end Lemma.Link.QueryWorld
