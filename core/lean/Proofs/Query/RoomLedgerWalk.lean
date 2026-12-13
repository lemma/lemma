module
public import Proofs.Query.RoomLedgerCanon
public import Proofs.Query.KeyWalk
public import Proofs.Query.RoomLedgerWalkStep

/-! The room of the walks, route B, layer 5 (rd-run-18): `World::walk` (`walk_step`, `walk_steps`,
`walk`) in the ledger. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld


open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.Lists

section Ledger

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : WalkBudget}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {T : List Key} {rs : Runs}

/-- What a step of a walk gives. -/
def WalkStepPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : WalkBudget) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (wild : Bool) (R : Key) (i : Nat)
    (q : core.result.Result (alloc.vec.Vec eval.query.world.Reached × Usize) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet) : Prop :=
  ∃ ps', WS nodes P A N U heapB w wid T rs W heap ps q.2.1 q.2.2.1 ps' ∧ ReadsOk ps' q.2.2.2 ∧
    (∀ next i', q.1 = .Ok (next, i') → i < i'.val ∧ i'.val ≤ R.length ∧
      (i'.val < R.length → walkable (R.take i'.val) = true) ∧
      AtKeyW nodes w q.2.2.1 ps' wild (R.take i'.val) next.val ∧
      next.val.length ≤ q.2.2.1.cells.val.length ∧
      ∀ ρ, Holds ps' q.2.2.2 ρ ↔ LRd w wild R i'.val ρ) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ WalkDem w (WTo wild R) σ ∧
      Unfin q.2.1 ps' σ)

/-- **`World::walk_step`**: from the states at the keys that the walkable prefix `R.take i` stands
for (those that match it when `wild`), each reading what a way to its instance reads, the states after
the next application or row of `R`, the part of `R` after it, and the lists of rows read before it;
at a label alone or a position, no states and the end of `R`. A key walked `wild` has no position
`0`. -/
theorem walk_step_W {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    {segs : Slice eval.heap.Seg} {R : Key} (hR : List.Forall₂ SegRep segs.val R)
    {wild : Bool} (hz : wild = true → Segment.position 0 ∉ R)
    {i : Usize} (hi : i.val < R.length) (hwk : walkable (R.take i.val) = true)
    {states : Slice eval.query.world.Reached}
    (hat : AtKeyW nodes w heap ps wild (R.take i.val) states.val)
    {lists : eval.query.table.IdSet} (hls : ReadsOk ps lists)
    (hlr : ∀ ρ, Holds ps lists ρ ↔ LRd w wild R i.val ρ)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) (hU : WalkCover U w wild R) :
    eval.query.world.World.walk_step W heap segs i states wild lists ⦃ q =>
      (P.queryRoom A N ≤ roomCap →
        StepRun AppRun RowRun MergeRun ListRun W heap segs i states wild lists q) ∧
      WalkStepPostL nodes P A N U heapB w wid T rs W heap ps wild R i.val q ⦄ := by
  have hRl := hR.length_eq
  have hmax : segs.val.length ≤ Usize.max := segs.property
  have hCW := wl_cells_places hf h hw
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
      WalkStepPostL nodes P A N U heapB w wid T rs W heap ps wild R i.val
        (core.result.Result.Ok (alloc.vec.Vec.new eval.query.world.Reached, Slice.len segs),
          W, heap, lists) := by
    intro hns
    refine ⟨ps, WS.refl hw h hcs, hls, fun next i' hr => ?_,
      fun e he => (by cases he)⟩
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
    refine ⟨fun _ => .inl ⟨.inl ⟨u,hs⟩,rfl⟩,hEmpty ?_⟩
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
    refine spec_bind (with_call (position_after_spec hR (by omega))) ?_
    intro o ⟨pos,ho1, ho2⟩
    cases o with
    | none =>
      simp only [spec_ok]
      refine ⟨fun _ => .inl ⟨.inr ⟨u,hs,pos⟩,rfl⟩,?_⟩
      exact hEmpty (noStep_label hg' (fun j' hj' => ho2 rfl j' hj'))
    | some j =>
      have hj := ho1 j rfl
      have hjz : wild = true → j.val ≠ 0 := fun hwd h0 =>
        hz hwd (by rw [← h0]; exact List.mem_of_getElem? hj)
      dsimp only
      have hUR : ∀ x ∈ states.val, ∀ I, InstanceRep nodes heap x.«instance».val I →
          RowsCover U w T I u.val := fun x hx I hI => by
        obtain ⟨J, hJ, hWJ⟩ := hat.1.2.1 x hx
        rw [Lists.instanceFun hI _ hJ]
        exact (hU.2 i.val J hi hWJ).2 u.val (by rw [hul]; exact hg') T
      have hAI : ∀ x ∈ states.val, ∀ I, InstanceRep nodes heap x.«instance».val I →
          ∃ κ rs, AInstanceAt w κ I rs := fun x hx I hI => by
        obtain ⟨J, hJ, κ, rs, -, hA⟩ := hat.1.2.1 x hx
        rw [Lists.instanceFun hI _ hJ]
        exact ⟨κ, rs, hA⟩
      have hi2 : i.val + 2 ≤ R.length := (List.getElem?_eq_some_iff.mp hj).1
      have hkey : R.take (i.val + 2) = R.take i.val ++ [.label l', .position j.val] := by
        rw [show i.val + 2 = (i.val + 1) + 1 by omega, List.take_add_one, List.take_add_one, hg', hj]
        simp
      step with (with_call (row_step_W E h64 hf hwe hc hreq hw hcs h hst hat.1.1
        (l := u) (by omega) j wild hls hroom hUR hAI)) as ⟨r, W1, heap1, lists1, rowCall, path, hpost⟩
      obtain ⟨ps1, hS1, hls1, hok, herr⟩ := hpost
      dsimp only at hS1 hls1 hok herr
      cases r with
      | Ok next =>
        obtain ⟨i2, hi2e, hi2v⟩ := usize_add_ok (x := i) (y := 2#usize) (by simp; omega)
        have hi2' : i2.val = i.val + 2 := by simpa using hi2v
        dsimp only
        rw [hi2e, bind_ok, spec_ok]
        obtain ⟨hcov, hnl, hlists, hsnd, hcmp⟩ := hok next rfl
        refine ⟨fun plan => .inr (.inr ⟨u,j,.Ok next,hs,pos,rowCall,path plan,i2,rfl⟩),?_⟩
        refine ⟨ps1, hS1, hls1, fun next' i' hr => ?_, fun e he => (by cases he)⟩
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
        refine ⟨fun plan => .inr (.inr ⟨u,j,.Err q,hs,pos,rowCall,path plan,rfl⟩),?_⟩
        refine ⟨ps1, hS1, hls1, fun next' i' hr => (by cases hr), fun e he => ?_⟩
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
    have hUA : ∀ x ∈ states.val, ∀ I, InstanceRep nodes heap x.«instance».val I →
        AppCover U w T I u.val := fun x hx I hI => by
      obtain ⟨J, hJ, hWJ⟩ := hat.1.2.1 x hx
      rw [Lists.instanceFun hI _ hJ]
      exact (hU.2 i.val J hi hWJ).1 u.val (by rw [hun]; exact hg') T
    have hkey : R.take (i.val + 1) = R.take i.val ++ [.application n'] := by
      rw [List.take_add_one, hg']; simp
    step with (with_call (app_step_W E h64 hf hwe hc hw hcs h hst hat.1.1 (n := u) (by omega) hroom hUA)) as
      ⟨r, W1, heap1, appCall, path, hpost⟩
    obtain ⟨ps1, hS1, hok, herr⟩ := hpost
    dsimp only at hS1 hok herr
    cases r with
    | Ok next =>
      obtain ⟨i2, hi2e, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      dsimp only
      rw [hi2e, bind_ok, spec_ok]
      obtain ⟨hcov, hnl, hsnd, hcmp⟩ := hok next rfl
      refine ⟨fun plan => .inr (.inl ⟨u,.Ok next,hs,appCall,path plan,rfl,i2,rfl⟩),?_⟩
      refine ⟨ps1, hS1, readsOk_mono hS1.stp.pre hls, fun next' i' hr => ?_,
        fun e he => (by cases he)⟩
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
      · rw [holds_iff hS1.stp.pre hls, hlr, lRd_app h1]
    | Err q =>
      dsimp only
      rw [spec_ok]
      refine ⟨fun plan => .inr (.inl ⟨u,.Err q,hs,appCall,path plan,rfl,rfl⟩),?_⟩
      refine ⟨ps1, hS1, readsOk_mono hS1.stp.pre hls, fun next' i' hr => (by cases hr),
        fun e he => ?_⟩
      injection he with he
      subst he
      obtain ⟨σ, hpσ, ⟨I, ⟨x, hx, hxI⟩, l, e, he, rfl⟩, hu⟩ := herr q rfl
      obtain ⟨κ, rs, hκ, hA'⟩ := stateOf_wat hat hx hxI
      exact ⟨_, hpσ, WalkDem.app hA' (wto_of (wmatch_app.mpr ⟨κ, rfl, hκ⟩)
        (by rw [hun, ← hkey]; exact List.take_prefix _ _)) he, hu⟩

/-! ## `walk_steps` -/

/-- The invariant of the loop of `walk_steps`. -/
abbrev WalkStepsInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : WalkBudget) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (wild : Bool) (R : Key)
    (q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet ×
      alloc.vec.Vec eval.query.world.Reached × Usize) : Prop :=
  ∃ ps', q.2.2.2.2.val ≤ R.length ∧
    (q.2.2.2.2.val < R.length → walkable (R.take q.2.2.2.2.val) = true) ∧
    WS nodes P A N U heapB w wid T rs W0 heap0 ps0 q.1 q.2.1 ps' ∧ ReadsOk ps' q.2.2.1 ∧
    AtKeyW nodes w q.2.1 ps' wild (R.take q.2.2.2.2.val) q.2.2.2.1.val ∧
    q.2.2.2.1.val.length ≤ q.2.1.cells.val.length ∧
    (∀ ρ, Holds ps' q.2.2.1 ρ ↔ LRd w wild R q.2.2.2.2.val ρ)

/-- What `walk_steps` gives. -/
def WalkStepsPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : WalkBudget) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (wild : Bool)
    (R : Key)
    (q : core.result.Result (alloc.vec.Vec eval.query.world.Reached × Usize) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet) : Prop :=
  ∃ ps', WS nodes P A N U heapB w wid T rs W0 heap0 ps0 q.2.1 q.2.2.1 ps' ∧
    ReadsOk ps' q.2.2.2 ∧
    (∀ st i', q.1 = .Ok (st, i') → i'.val ≤ R.length ∧ AtKeyW nodes w q.2.2.1 ps' wild R st.val ∧
      (∀ ρ, Holds ps' q.2.2.2 ρ ↔ LRd w wild R R.length ρ) ∧
      st.val.length ≤ q.2.2.1.cells.val.length) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ WalkDem w (WTo wild R) σ ∧
      Unfin q.2.1 ps' σ)

/-- **`World::walk_steps`**: from the states at the root, the states at the keys that `R` stands
for (those that match it when `wild`) with what the ways to them read, and the lists of rows read on
the way; or a place on the way that is not finished. A key walked `wild` has no position `0`. -/
theorem walk_steps_W {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    {segs : Slice eval.heap.Seg} {R : Key} (hR : List.Forall₂ SegRep segs.val R)
    {wild : Bool} (hz : wild = true → Segment.position 0 ∉ R)
    {start : alloc.vec.Vec eval.query.world.Reached}
    (hat : AtKeyW nodes w heap ps wild [] start.val)
    (hsl : start.val.length ≤ heap.cells.val.length)
    {lists : eval.query.table.IdSet} (hls : ReadsOk ps lists)
    (hlr : ∀ ρ, Holds ps lists ρ ↔ LRd w wild R 0 ρ)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) (hU : WalkCover U w wild R) :
    eval.query.world.World.walk_steps W heap segs start wild lists ⦃ q =>
      (P.queryRoom A N ≤ roomCap →
        KeyPath AppRun RowRun MergeRun ListRun segs wild (W,heap,lists,start,0#usize) q) ∧
      WalkStepsPostL nodes P A N U heapB w wid T rs W heap ps wild R q ⦄ := by
  have hsR := hR.length_eq
  unfold eval.query.world.World.walk_steps eval.query.world.World.walk_steps_loop
  apply plannedHistory
    (measure := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet ×
      alloc.vec.Vec eval.query.world.Reached × Usize => R.length + 1 - q.2.2.2.2.val)
    (inv := WalkStepsInvL nodes P A N U heapB w wid T rs W heap ps wild R)
  · rintro ⟨W1, heap1, lists1, st, i⟩ ⟨ps1, hi, hwk, hS1, hls1, hat1, hsl1, hlr1⟩
    dsimp only at hi hwk hS1 hls1 hat1 hsl1 hlr1 ⊢
    unfold eval.query.world.World.walk_steps_loop.body
    have hdone : ∀ (hend : i.val = R.length ∨ st.val = []),
        WalkStepsPostL nodes P A N U heapB w wid T rs W heap ps wild R
          (core.result.Result.Ok (st, i), W1, heap1, lists1) := by
      intro hend
      refine ⟨ps1, hS1, hls1, fun st' i' hr => ?_, fun e he => (by cases he)⟩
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
        refine ⟨fun _ => .inl ⟨.inr hemp,rfl⟩,?_⟩
        exact hdone (Or.inr (List.eq_nil_of_length_eq_zero hemp))
      · have : decide (st.length = 0) = false := by simpa using hemp
        rw [this]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hc1 : WCtx nodes W1.ctx w := hS1.stp.ctx ▸ hc
        have hreq1 : RequestRep heap1 W1.ctx.request w.ctx.req := by
          rw [hS1.stp.ctx]; exact gv_requestRep_ext hS1.stp.ext hreq
        have hdv : (alloc.vec.Vec.deref st).val = st.val := by simp [alloc.vec.Vec.deref]
        step with (with_call (walk_step_W E h64 hf hwe hc1 hreq1 hS1.stp.wf hS1.small hS1.wl hR hz hlt'
          (hwk hlt') (states := alloc.vec.Vec.deref st) (by rw [hdv]; exact hat1) hls1 hlr1 hroom hU)) as ⟨r, W2, heap2, lists2, call, path, hpost⟩
        obtain ⟨ps2, hS2, hls2, hok, herr⟩ := hpost
        dsimp only at hS2 hls2 hok herr
        cases r with
        | Ok val =>
          obtain ⟨next, after⟩ := val
          rw [branch_ok', bind_ok]
          show (ok (cont (W2, heap2, lists2, next, after)) : Result _) ⦃ _ ⦄
          rw [spec_ok]
          obtain ⟨hia, hal, hwa, hata, hnl, hlra⟩ := hok next after rfl
          refine ⟨fun plan => .inr ⟨.Ok (next,after),W2,heap2,lists2,call,path plan,rfl⟩,?_⟩
          exact ⟨⟨ps2, hal, hwa, hS1.trans hS2, hls2, hata, hnl, hlra⟩,
            show R.length + 1 - after.val < R.length + 1 - i.val by omega⟩
        | Err q =>
          rw [branch_err', bind_ok]
          simp only [from_residual_err', bind_ok, spec_ok]
          obtain ⟨σ, hpσ, hD, hu⟩ := herr q rfl
          refine ⟨fun plan => .inr ⟨.Err q,W2,heap2,lists2,call,path plan,rfl⟩,?_⟩
          refine ⟨ps2, hS1.trans hS2, hls2, fun st' i' hr => (by cases hr),
            fun e he => ?_⟩
          · injection he with he
            subst he
            exact ⟨σ, hpσ, hD, hu⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : ¬ i.val < R.length := by rw [← hsR]; simpa using hlt
      refine ⟨fun _ => .inl ⟨.inl hlt,rfl⟩,?_⟩
      exact hdone (Or.inl (by omega))
  · exact ⟨ps, by simp, fun _ => by simp [walkable], WS.refl hw h hcs, hls,
      by simpa using hat, hsl, fun ρ => (by simpa using hlr ρ)⟩

/-! ## `walk` -/

/-- What `World::walk` gives in the ledger. -/
def WalkOutL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : WalkBudget) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (wild : Bool)
    (R : Key)
    (r : core.result.Result (alloc.vec.Vec eval.query.world.Reached × eval.query.table.IdSet)
      eval.outcome.Place × eval.query.world.World × eval.heap.Heap) : Prop :=
  ∃ ps', WS nodes P A N U heapB w wid T rs W heap ps r.2.1 r.2.2 ps' ∧
    match r.1 with
    | .Ok x => AtKeyW nodes w r.2.2 ps' wild R x.1.val ∧ ReadsOk ps' x.2 ∧
        (∀ ρ, Holds ps' x.2 ρ ↔ LRd w wild R R.length ρ) ∧ x.1.val.length ≤ r.2.2.cells.val.length
    | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ WalkDem w (WTo wild R) σ ∧ Unfin r.2.1 ps' σ

/-- **`World::walk` in the ledger** (`walk_spec` in the ledger): the states at the keys that the
key `R` of the root stands for (those that match it when `wild`), each reading what a way to its
instance reads, and the lists of rows read on the way; or a place on the way that is not finished.
The objects the walk adds are the root instance and the frames and keys of `WalkCover`, the places it
gives ids are places of the universe, and the places it finishes it materializes (`recall`). -/
theorem walk_W {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps) {root : Usize} {R : Key}
    (hp : PathRep heap root.val R) {wild : Bool} (hz : wild = true → Segment.position 0 ∉ R)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) (hU : WalkCover U w wild R) :
    eval.query.world.World.walk W heap root wild ⦃ q =>
      (P.queryRoom A N ≤ roomCap → KeyWalkRun AppRun RowRun MergeRun ListRun W heap root wild q) ∧
      WalkOutL nodes P A N U heapB w wid T rs W heap ps wild R q ⦄ := by
  unfold eval.query.world.World.walk
  refine spec_bind (with_call (Encode.path_segments_spec heap hw root R hp)) ?_
  rintro segs ⟨segments, hR, hsl⟩
  obtain ⟨rid, heap1, hmk, hrid, hS1⟩ := ws_make_instance (p := 0#usize) hf hwe hw hcs h hroom
    hc.agree.prog.2.2.1 (PathRep.nil (by simpa using hw.1)) (hU.1 T)
  have placed (plan : P.queryRoom A N ≤ roomCap) := Machine.GlobalBytes.emptyInstance hmk
    (ledgerBytes hf hS1.wl.1 hS1.stp.wf hS1.small plan)
  rw [hmk, bind_ok]
  step with (with_call idSet_new_spec) as ⟨is, fresh, his⟩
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
  have hstl : st.val.length ≤ heap1.cells.val.length := by
    rw [hstv]; have := instanceRep_lt hrid; simp [alloc.vec.Vec.new]; omega
  step with (with_call (walk_steps_W E h64 hf hwe hc (gv_requestRep_ext hS1.stp.ext hreq) hS1.stp.wf hS1.small
    hS1.wl hR' hz hat hstl hrok (fun ρ => ⟨fun h' => absurd h' (holds_empty his ρ),
      fun h' => absurd h' lRd_zero⟩) hroom hU)) as ⟨r, W2, heap2, lists, call, path, hpost⟩
  obtain ⟨ps2, hS2, hls, hok, herr⟩ := hpost
  dsimp only at hS2 hls hok herr
  have hS := hS1.trans hS2
  cases r with
  | Ok val =>
    obtain ⟨st1, i⟩ := val
    rw [branch_ok', bind_ok]
    obtain ⟨hil, hat2, hlr2, hsl2⟩ := hok st1 i rfl
    show (do
      massert (¬ (i > alloc.vec.Vec.len segs))
      ok (core.result.Result.Ok (st1, lists), W2, heap2)) ⦃ _ ⦄
    rw [(massert_ok _).mpr (by have := hR.length_eq; simp; omega), bind_ok, spec_ok]
    refine ⟨fun plan => ⟨segs,rid,heap1,is,st,.Ok (st1,i),lists,segments,placed plan,fresh,hst,call,path plan,rfl⟩,?_⟩
    exact ⟨ps2, hS, hat2, hls, hlr2, hsl2⟩
  | Err q =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    refine ⟨fun plan => ⟨segs,rid,heap1,is,st,.Err q,lists,segments,placed plan,fresh,hst,call,path plan,rfl⟩,?_⟩
    exact ⟨ps2, hS, herr q rfl⟩

/-! ## The premises of layer 5 -/

/-- **`WalkLedger` holds** (layer 5, rd-run-18): the walk to a root in the ledger, from the Rust
walk (`walk_W`), with `KeepsF` (`WS.keepsF`: the walk decides no place and finishes only the places
`recall` materializes). Premises: the universe fits (`UnivFits`), the room `4 * S + 2`, a 64-bit
`usize`, and every root the walks start at covered (`WalkCover`). The elements of the lists a walk
reads are ready by the demand (`readReady_of`). -/
theorem walkLedger_transfer {B : WalkBudget} {A' : Annotations} {L : Limits} {Dr : Place → Nat}
    {heap1 : eval.heap.Heap} {ctx : eval.context.Ctx} {Wk : Key → Prop}
    (E : Demand.Env w A' L) (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N B.toUniv Dr heap1)
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (hcov : ∀ R, Wk R → WalkCover B w false R)
    {slots : List Key → Key → List Place → List Place → Prop}
    (transfer : ∀ T R ps out, Wk R → ps <+: out → WalkGrowth B w T ps out → slots T R ps out) :
    WalkLedger nodes P A N B.toUniv heap1 ctx w wid Wk slots (fun t _ => WalkFunds B w t) B.images := by
  intro W heap ps T rs ob root R hctx hreq hw hcs hwl hp hWk fund
  subst hctx
  refine spec_mono (walk_W (U := B) E h64 hf hwe hc hreq hw hcs ⟨⟨ob, hwl⟩,fund⟩ hp (wild := false)
    (fun h' => by cases h') hroom (hcov R hWk)) ?_
  rintro ⟨r, W', heap'⟩ ⟨walkRun, ps', hS, hm⟩
  obtain ⟨ob', hwl'⟩ := hS.wl.1
  refine ⟨walkRun,hS.reads,hS.stp.ext, hS.stp.wf, hS.small, hS.stp.ctx, hS.keepsF, hS.stp.classes, hS.stp.reached,
    ps', ob', transfer T R ps ps' hWk hS.stp.pre hS.growth, hwl', ?_⟩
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

theorem walkLedger_holds {U : Univ} {A' : Annotations} {L : Limits} {Dr : Place → Nat}
    {heap1 : eval.heap.Heap} {ctx : eval.context.Ctx} {Wk : Key → Prop}
    (E : Demand.Env w A' L) (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heap1)
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (hcov : ∀ R, Wk R → WalkCover U w false R) :
    WalkLedger nodes P A N U heap1 ctx w wid Wk :=
  walkLedger_transfer (B := (U : WalkBudget)) E h64 hf hwe hc hroom hcov
    (fun _ _ _ _ _ pre _ => pre)

/-- **`WalkWildL` holds** (layer 5, rd-run-18): the walk of a unit in the ledger, from the Rust walk
(`walk_W`, `wild`). Premises as `walkLedger_holds`, every key of a unit walked covered. -/
theorem walkWildL_holds {U : Univ} {A' : Annotations} {L : Limits} {Dr : Place → Nat}
    {ctx : eval.context.Ctx} {Wu : Key → Prop}
    (E : Demand.Env w A' L) (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (hcov : ∀ R, Wu R → WalkCover U w true R) :
    WalkWildL nodes P A N U heapB ctx w wid T Wu := by
  intro W heap ps rs root R hctx hreq hw hcs hwl hp hz hWu
  subst hctx
  refine spec_mono (walk_W (U := (U : WalkBudget)) E h64 hf hwe hc hreq hw hcs ⟨hwl,trivial⟩ hp (wild := true)
    (fun _ => hz) hroom (hcov R hWu)) ?_
  rintro ⟨r, W', heap'⟩ ⟨-, ps', hS, hm⟩
  refine ⟨hS.small, ps', hS.stp, hS.wl.1, ?_⟩
  cases r with
  | Ok x => exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
  | Err q => exact hm

end Ledger

end Lemma.Link.QueryWorld
