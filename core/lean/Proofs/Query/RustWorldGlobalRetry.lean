module
public import Proofs.Query.RustWorldGlobalUnit
public import Proofs.Query.RustWorldEnsure8

/-! Part C9d of goal 5: the loops that retry a walk of the world after `ensure` (`unit_reads`,
`global_reads`, `instance_at`): a walk that gives `Err` names a place it demands that is not
finished; `ensure` finishes it, so the places of a finite set of demands that are not finished
(`unfinCount`) drop at every turn, and the walk gives `Ok` after at most as many turns as the set
has places. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## What the turns keep -/

/-- `KeepsW` when the places wanted are the same: `Keeps`. -/
theorem keeps_of_keepsW {W W' : eval.query.world.World} (h : KeepsW W W')
    (hw : W'.wanted = W.wanted) : Keeps W W' := by
  have e : ({ W' with wanted := W.wanted } : eval.query.world.World) = W' := by rw [← hw]
  unfold KeepsW at h
  rwa [e] at h

/-- The places waiting are those at the start, kept below the places of the start. -/
theorem waiting_start {W0 W : eval.query.world.World} {ps0 ps : List Place} (hk : Keeps W0 W)
    (hp : ps0 <+: ps) (hl : W0.waiting.val.length = ps0.length) {i : Nat} {ρ : Place}
    (hi : W.waiting.val[i]? = some true) (hρ : ps[i]? = some ρ) :
    W0.waiting.val[i]? = some true ∧ ps0[i]? = some ρ := by
  obtain ⟨k, hkw⟩ := hk.2.2.1
  rw [hkw] at hi
  by_cases hlt : i < W0.waiting.val.length
  · rw [List.getElem?_append_left hlt] at hi
    refine ⟨hi, ?_⟩
    obtain ⟨t, rfl⟩ := hp
    rw [List.getElem?_append_left (hl ▸ hlt)] at hρ
    exact hρ
  · rw [List.getElem?_append_right (by omega)] at hi
    simp only [List.getElem?_replicate] at hi
    split at hi <;> simp at hi

/-! ## The generic retry loop -/

/-- The body of a loop that retries the walk `f` after `ensure` until it gives `Ok`
(`World::unit_reads`, `World::global_reads`, `World::instance_at`). -/
def retryBody {α : Type}
    (f : eval.query.world.World → eval.heap.Heap →
      Result (core.result.Result α eval.outcome.Place × eval.query.world.World × eval.heap.Heap))
    (x : eval.query.world.World × eval.heap.Heap × Option α) :
    Result (ControlFlow (eval.query.world.World × eval.heap.Heap × Option α)
      (WTup (eval.heap.Heap × Option α))) := do
  let b := core.option.Option.is_none x.2.2
  if b
  then
    let (r, self1, heap1) ← f x.1 x.2.1
    match r with
    | core.result.Result.Ok a => ok (cont (self1, heap1, some a))
    | core.result.Result.Err q =>
      let (_, self2, heap2) ← eval.query.world.World.ensure self1 heap1 q
      ok (cont (self2, heap2, x.2.2))
  else ok (done (tup x.1 (x.2.1, x.2.2)))

/-- The bound of the load of one turn: the walk (`F`), then `ensure`. -/
def retryH (F gc : Nat → Nat) (DE : Finset Place) (n : Nat) : Nat :=
  (ensH gc)^[ensN DE.card] (F n + n + 2) + 3

theorem grows_retryH {F gc : Nat → Nat} (hF : Grows F) (hgc : Monotone gc) (DE : Finset Place) :
    Grows (retryH F gc DE) := by
  have hE := grows_iterate (grows_ensH hgc) (ensN DE.card)
  refine ⟨fun a b h => ?_, fun n => ?_⟩
  · unfold retryH
    have := hE.1 (show F a + a + 2 ≤ F b + b + 2 by have := hF.1 h; omega)
    omega
  · unfold retryH
    have := hE.2 (F n + n + 2)
    omega

/-- What a retry loop keeps from its start and gives at its end. -/
def RetryKeeps (nodes : List ir.program.Node) (w : World) (wid : Bool) (G : List Key → Prop)
    (Hq : eval.heap.Heap → Prop) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (T0 : List Key) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (T : List Key) : Prop :=
  HeapExtends heap0 heap ∧ WfHeap nodes heap ∧ CellsSmall heap ∧ W.ctx = W0.ctx ∧ Keeps W0 W ∧
    RecKeep W0 W ∧
    W.wanted.val = [] ∧ Hq heap ∧ ps0 <+: ps ∧ T0 <+: T ∧ G T ∧ WorldRep nodes heap W w wid ps T

/-- The invariant of a retry loop, with the ghost count of turns left. -/
def RetryInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (G : List Key → Prop)
    (Hq : eval.heap.Heap → Prop) {α : Type}
    (P : eval.heap.Heap → List Place → List Key → α → Prop)
    (D : Finset Place) (U : Nat → Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (T0 : List Key) (x : eval.query.world.World × eval.heap.Heap × Option α)
    (d : Nat) : Prop :=
  ∃ ps T, RetryKeeps nodes w wid G Hq W0 heap0 ps0 T0 x.1 x.2.1 ps T ∧
    match x.2.2 with
    | none => d = unfinCount D x.1 ps + 1 ∧
        wq x.1 x.2.1 ps T ≤ U^[D.card - unfinCount D x.1 ps] (wq W0 heap0 ps0 T0)
    | some a => d = 0 ∧ wq x.1 x.2.1 ps T ≤ U^[D.card + 1] (wq W0 heap0 ps0 T0) ∧ P x.2.1 ps T a

/-- **A loop that retries a walk after `ensure`.** The walk `f` is right from every world of the
model (`GrowPost`: its roots met may grow within `G`, with the bound `F` of the size `wq`; a walk
that meets no root gives it by `growPost_of_walkPost`), and an `Err` names a place `Dem` says of; those
places are in the finite set `D`, `ensure` is right for each (`EnsureAt`), asked for at every table
of `G`, and lower than every place waiting at the start. The loop gives an `Ok` of the walk, in a
world of the model that keeps what `ensure` keeps, within `retryH^[|D| + 1]` of the start. -/
theorem retry_loop_spec {nodes : List ir.program.Node} {w : World} {A : Annotations} {wid : Bool}
    {gc : Nat → Nat} (hgc : Monotone gc) {G : List Key → Prop} {Ask : List Key → Place → Prop}
    {DE : Finset Place} {ctx : eval.context.Ctx} {Hq : eval.heap.Heap → Prop}
    (hHq : ∀ heap heap', HeapExtends heap heap' → Hq heap → Hq heap')
    (hHr : ∀ heap, Hq heap → RequestRep heap ctx.request w.ctx.req)
    {α : Type} {P : eval.heap.Heap → List Place → List Key → α → Prop} {Dem : Place → Prop}
    {F : Nat → Nat} (hF : Grows F)
    {f : eval.query.world.World → eval.heap.Heap →
      Result (core.result.Result α eval.outcome.Place × eval.query.world.World × eval.heap.Heap)}
    (hf : ∀ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key),
      W.ctx = ctx → Hq heap → WfHeap nodes heap → CellsSmall heap →
      WorldRep nodes heap W w wid ps T → G T →
      F (wq W heap ps T) + 2 ≤ Usize.max →
      f W heap ⦃ GrowPost nodes w wid G T F W heap ps P Dem ⦄)
    (D : Finset Place) (hD : ∀ σ, Dem σ → σ ∈ D)
    (hens : ∀ σ, Dem σ → EnsureAt nodes ctx w A wid gc G Ask DE σ)
    (hask : ∀ T σ, G T → Dem σ → Ask T σ)
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key}
    (hctx : W0.ctx = ctx)
    (hwait : ∀ σ, Dem σ → ∀ (i : Nat) (ρ : Place), W0.waiting.val[i]? = some true →
      ps0[i]? = some ρ → ν w A σ < ν w A ρ)
    (hstart : RetryKeeps nodes w wid G Hq W0 heap0 ps0 T0 W0 heap0 ps0 T0)
    (hroom : (retryH F gc DE)^[D.card + 1] (wq W0 heap0 ps0 T0) ≤ Usize.max) :
    loop (retryBody f) (W0, heap0, none) ⦃ r => ∃ W' heap' a ps T,
      r = tup W' (heap', some a) ∧ RetryKeeps nodes w wid G Hq W0 heap0 ps0 T0 W' heap' ps T ∧
      wq W' heap' ps T ≤ (retryH F gc DE)^[D.card + 1] (wq W0 heap0 ps0 T0) ∧ P heap' ps T a ⦄ := by
  set U := retryH F gc DE with hU
  have hUg : Grows U := grows_retryH hF hgc DE
  set Q0 := wq W0 heap0 ps0 T0 with hQ0
  have hwl : W0.waiting.val.length = ps0.length := hstart.2.2.2.2.2.2.2.2.2.2.2.waitingLen
  refine loop_ghost (r := (· < ·)) wellFounded_lt
    (RetryInv nodes w wid G Hq P D U W0 heap0 ps0 T0) _ _ (fun x d hx => ?_)
    (unfinCount D W0 ps0 + 1) _ ⟨ps0, T0, hstart, rfl, le_iterate hUg _ _⟩
  obtain ⟨W, heap, out⟩ := x
  obtain ⟨ps, T, hK, hx⟩ := hx
  obtain ⟨hext, hw, hsm, hcx, hk, hrk, hwant, hq, hp, hT, hG, h⟩ := hK
  unfold retryBody
  dsimp only at hx ⊢
  cases out with
  | some a =>
    obtain ⟨-, hQ, hP⟩ := hx
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      spec_ok]
    exact ⟨W, heap, a, ps, T, rfl, ⟨hext, hw, hsm, hcx, hk, hrk, hwant, hq, hp, hT, hG, h⟩, hQ, hP⟩
  | none =>
    obtain ⟨hd, hQ⟩ := hx
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    have huc : unfinCount D W ps ≤ D.card := unfinCount_le D W ps
    have hQU : U (wq W heap ps T) ≤ U^[D.card + 1] Q0 := by
      have h1 := hUg.1 hQ
      rw [← Function.iterate_succ_apply' U] at h1
      exact h1.trans (iterate_le_iterate hUg (by omega) Q0)
    have hwq : wq W heap ps T = load W heap ps + T.length + W.reached.entries.val.length := rfl
    have hUe : U (wq W heap ps T) = (ensH gc)^[ensN DE.card] (F (wq W heap ps T) +
        wq W heap ps T + 2) + 3 := rfl
    have hEi := (grows_iterate (grows_ensH hgc) (ensN DE.card)).2 (F (wq W heap ps T) +
        wq W heap ps T + 2)
    step with hf W heap ps T (hcx.trans hctx) hq hw hsm h hG (by omega) as ⟨r, W1, heap1, hpost⟩
    obtain ⟨ps1, T1, hext1, hw1, hctx1, hkr1, hpre1, hT1, hG1, hrep1, hQ1, hok, herr, hsm1⟩ := hpost
    dsimp only at hext1 hw1 hctx1 hkr1 hrep1 hQ1 hok herr hsm1
    have hk1 : Keeps W0 W1 := keeps_trans hk hkr1.1.1
    have hrk1 : RecKeep W0 W1 := recKeep_trans hrk hk.1 hkr1.2
    have hwant1 : W1.wanted.val = [] := by rw [hkr1.1.1.2.2.2]; exact hwant
    have hwq1 : wq W1 heap1 ps1 T1 = load W1 heap1 ps1 + T1.length +
      W1.reached.entries.val.length := rfl
    cases r with
    | Ok a =>
      dsimp only
      rw [spec_ok]
      refine ⟨0, ⟨ps1, T1, ⟨heapExtends_trans hext hext1, hw1, hsm1 hsm, hctx1.trans hcx, hk1, hrk1,
        hwant1, hHq _ _ hext1 hq, hp.trans hpre1, hT.trans hT1, hG1, hrep1⟩, rfl, ?_, hok a rfl⟩,
        by omega⟩
      have hFU : F (wq W heap ps T) + wq W heap ps T ≤ U (wq W heap ps T) := by omega
      exact (hQ1.trans hFU).trans hQU
    | Err e =>
      dsimp only
      obtain ⟨σ, hσ, hDem, hun⟩ := herr e rfl
      have hq1 : Hq heap1 := hHq _ _ hext1 hq
      have hwait1 : ∀ (i : Nat) (ρ : Place), W1.waiting.val[i]? = some true → ps1[i]? = some ρ →
          ν w A σ < ν w A ρ := fun i ρ hi hρ => by
        obtain ⟨h1, h2⟩ := waiting_start hk1 (hp.trans hpre1) hwl hi hρ
        exact hwait σ hDem i ρ h1 h2
      have hW1e : W1.wanted.val = [] := hwant1
      have hin : load W1 heap1 ps1 + 2 + T1.length + W1.reached.entries.val.length ≤
          F (wq W heap ps T) + wq W heap ps T + 2 := by omega
      have hEin := (grows_iterate (grows_ensH hgc) (ensN DE.card)).1 hin
      have hroomE : (ensH gc)^[ensN DE.card] (load W1 heap1 ps1 + 2 + T1.length +
          W1.reached.entries.val.length) + 3 ≤ Usize.max := by omega
      step with hens σ hDem W1 heap1 ps1 T1 e (hctx1.trans (hcx.trans hctx))
        (hHr _ hq1) hw1 (hsm1 hsm) hrep1 hG1 hσ (hask T1 σ hG1 hDem) hwait1 hW1e hroomE as
        ⟨i, W2, heap2, hext2, hw2, hsm2, hc2, hkw2, hrk2, hwant2, ps2, T2, hp2, hT2, hG2, h2, hi2, hf2,
          hQ2⟩
      have hwant2' : W2.wanted.val = [] := hwant2
      have hk12 : Keeps W1 W2 := keeps_of_keepsW hkw2 (alloc.vec.Vec.ext _ _ (hwant2'.trans hW1e.symm))
      have hfin : IsFin W2 ps2 σ := ⟨i.val, hi2, hf2⟩
      have hnf : ¬ IsFin W1 ps1 σ := by
        rintro ⟨j, hj, hjf⟩
        rw [hun j hj] at hjf
        cases hjf
      have hlt2 : unfinCount D W2 ps2 < unfinCount D W1 ps1 :=
        unfinCount_lt D hk12.1 hp2 (hD σ hDem) hnf hfin
      have hle1 : unfinCount D W1 ps1 ≤ unfinCount D W ps :=
        unfinCount_mono D hkr1.1.1.1 hpre1
      refine ⟨unfinCount D W2 ps2 + 1, ⟨ps2, T2, ⟨heapExtends_trans (heapExtends_trans hext hext1)
        hext2, hw2, hsm2, hc2.trans (hctx1.trans hcx), keeps_trans hk1 hk12, recKeep_trans hrk1 hk1.1 hrk2,
        hwant2, hHq _ _ hext2 hq1, (hp.trans hpre1).trans hp2, (hT.trans hT1).trans hT2, hG2, h2⟩,
        rfl, ?_⟩, by omega⟩
      -- the bound: one more turn
      show wq W2 heap2 ps2 T2 ≤ U^[D.card - unfinCount D W2 ps2] Q0
      have hwq2 : wq W2 heap2 ps2 T2 = load W2 heap2 ps2 + T2.length +
        W2.reached.entries.val.length := rfl
      have hQ2' : wq W2 heap2 ps2 T2 ≤ U (wq W heap ps T) := by omega
      have h3 : U (wq W heap ps T) ≤ U^[D.card - unfinCount D W ps + 1] Q0 := by
        rw [Function.iterate_succ_apply']
        exact hUg.1 hQ
      exact hQ2'.trans (h3.trans (iterate_le_iterate hUg (by omega) Q0))

/-! ## `World::unit_reads` -/

/-- The bound of the load of `unit_reads_of` as `retry_loop_spec` takes it. -/
def unitF (g : Nat → Nat) (n : Nat) : Nat := 12 * walkG g n + 6

theorem grows_unitF {g : Nat → Nat} (hg : Grows g) : Grows (unitF g) := by
  have hW := grows_walkG hg
  exact ⟨fun a b h => by unfold unitF; have := hW.1 h; omega,
    fun n => by unfold unitF; have := hW.2 n; omega⟩

/-- **`World::unit_reads`**: the places that reading the unit `(ml, ul)` along the key `R` reads
(`UnitReads`, at every `z`), after `ensure` has finished every place on the way that the walk
demanded (`WalkDem` to `ToUnit R`, in the finite set `D`, `ensure` right for each, lower than the
places waiting). The world stays a world of the model and keeps what `ensure` keeps. The key has
no position `0` (`shape_names_no_zero`), and the program has the node of the size
(`shape_names_sizeNode`). -/
theorem unit_reads_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {gc : Nat → Nat} (hgc : Monotone gc)
    {G : List Key → Prop} {Ask : List Key → Place → Prop} {DE : Finset Place}
    {W : eval.query.world.World} (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (hsm : CellsSmall heap) (h : WorldRep nodes heap W w wid ps T)
    (hG : G T) (hwant : W.wanted.val = []) {key : Usize} {R : Key}
    (hp : PathRep heap key.val R) (hz : Segment.position 0 ∉ R) {m u : Usize} {ml ul : Nat}
    (hm : NatRep m ml) (hu : NatRep u ul) (hex : ∃ i, ExprRep nodes i (.sizeOf ml ul))
    (D : Finset Place) (hD : ∀ σ, WalkDem w (ToUnit R) σ → σ ∈ D)
    (hens : ∀ σ, WalkDem w (ToUnit R) σ → EnsureAt nodes W.ctx w A wid gc G Ask DE σ)
    (hask : ∀ T' σ, G T' → WalkDem w (ToUnit R) σ → Ask T' σ)
    (hwait : ∀ σ, WalkDem w (ToUnit R) σ → ∀ (i : Nat) (ρ : Place),
      W.waiting.val[i]? = some true → ps[i]? = some ρ → ν w A σ < ν w A ρ)
    (hroom : (retryH (unitF g) gc DE)^[D.card + 1] (wq W heap ps T) ≤ Usize.max) :
    eval.query.world.World.unit_reads W heap key m u ⦃ r => ∃ ps' T',
      RetryKeeps nodes w wid G (fun heap' => RequestRep heap' W.ctx.request w.ctx.req ∧
        PathRep heap' key.val R) W heap ps T r.2.1 r.2.2 ps' T' ∧
      wq r.2.1 r.2.2 ps' T' ≤ (retryH (unitF g) gc DE)^[D.card + 1] (wq W heap ps T) ∧
      ReadsOk ps' r.1 ∧ ∀ z ρ, Holds ps' r.1 ρ ↔ ∃ rs, UnitReads w (R, ml, ul, z) rs ∧ ρ ∈ rs ⦄ := by
  have hloop : eval.query.world.World.unit_reads_loop W heap key m u none =
      loop (retryBody (fun W' heap' => eval.query.world.World.unit_reads_of W' heap' key m u))
        (W, heap, none) := by
    unfold eval.query.world.World.unit_reads_loop
    congr 1
    funext x
    obtain ⟨a, b, c⟩ := x
    unfold eval.query.world.World.unit_reads_loop.body retryBody
    cases c
    · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      congr 1
      funext y
      obtain ⟨r, s1, h1⟩ := y
      cases r <;> rfl
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rfl
  unfold eval.query.world.World.unit_reads
  rw [hloop]
  have hstart : RetryKeeps nodes w wid G (fun heap' => RequestRep heap' W.ctx.request w.ctx.req ∧
      PathRep heap' key.val R) W heap ps T W heap ps T :=
    ⟨heapExtends_refl _, hw, hsm, rfl, keeps_refl W, recKeep_same rfl, hwant, ⟨hreq, hp⟩,
      List.prefix_refl _, List.prefix_refl _, hG, h⟩
  refine spec_bind (retry_loop_spec hgc
    (Hq := fun heap' => RequestRep heap' W.ctx.request w.ctx.req ∧ PathRep heap' key.val R)
    (fun _ _ he hq => ⟨gv_requestRep_ext he hq.1, pathRep_mono he hq.2⟩) (fun _ hq => hq.1)
    (P := fun _ ps' _ (out : eval.query.table.IdSet) => ReadsOk ps' out ∧
      ∀ z ρ, Holds ps' out ρ ↔ ∃ rs, UnitReads w (R, ml, ul, z) rs ∧ ρ ∈ rs)
    (Dem := WalkDem w (ToUnit R)) (grows_unitF hg) ?_ D hD hens hask rfl hwait hstart hroom) ?_
  · rintro W' heap' ps' T' hctx hq hw' - h' hGT hr
    have hc' : WCtx nodes W'.ctx w := hctx ▸ hc
    have hreq' : RequestRep heap' W'.ctx.request w.ctx.req := hctx ▸ hq.1
    have hlw : load W' heap' ps' ≤ wq W' heap' ps' T' := by unfold wq; omega
    have hFl := (grows_unitF hg).1 hlw
    refine spec_mono (unit_reads_of_spec E hg hK hwe hc' hreq' hw' h' hq.2 hz hm hu hex
      (by unfold unitF at hr hFl; omega)) ?_
    rintro ⟨r, W2, heap2⟩ ⟨ps2, hS, hl, hsm, hres⟩
    refine growPost_of_walkPost (grows_unitF hg).1 hGT ⟨ps2, hS, by unfold unitF; omega,
      fun a ha => ?_, fun e he => ?_, hsm⟩
    · dsimp only at ha
      subst ha
      exact hres
    · dsimp only at he
      subst he
      exact hres
  · rintro _ ⟨W', heap', a, ps', T', rfl, hK', hQ', hP'⟩
    show (ok (a, _, heap') : Result _) ⦃ _ ⦄
    rw [spec_ok]
    exact ⟨ps', T', hK', hQ', hP'⟩

end Lemma.Link.QueryWorld
