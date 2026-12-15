module
public import Proofs.Query.RustCloseNodeOf
public import Proofs.Query.RustMustGet
public import Proofs.Query.RustWorldModel
public import Proofs.Query.RustWorldRuns

/-! Part C10a of goal 5, run 2: **the world of the run of `close`** and `canonical_of`.

`CWorld` is the world between two calls of the machine: what C10b's `MWorld` is for the run of
`must`, over a world that widens or accepts (`wid`): the world of the Rust stands for the world of
the model over the places `ps` and the roots met `T` (a table of the run `G`), in a well formed heap,
with no place waiting and none wanted. `CStep` is a step of it (`MStep` over `wid`).
`canonical_of_specC` is C10b's `canonical_of_spec` over `wid` (same proof, the run of `query`
needs `wid = true`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {wid : Bool} {G : List Key → Prop}

/-- **The world in the run of `close`**: C10b's `MWorld` (one definition). -/
abbrev CWorld (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (wid : Bool)
    (G : List Key → Prop) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (T : List Key) : Prop :=
  MWorld nodes ctx w wid G W heap ps T

/-- **A step of the world in the run of `close`**: C10b's `MStep` (one definition). -/
abbrev CStep (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (wid : Bool)
    (G : List Key → Prop) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (T : List Key) (W' : eval.query.world.World) (heap' : eval.heap.Heap) (ps' : List Place)
    (T' : List Key) : Prop :=
  MStep nodes ctx w wid G W heap ps T W' heap' ps' T'

theorem CStep.refl {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (h : CWorld nodes ctx w wid G W heap ps T) :
    CStep nodes ctx w wid G W heap ps T W heap ps T :=
  MStep.refl h

theorem CStep.trans {W W1 W2 : eval.query.world.World} {heap heap1 heap2 : eval.heap.Heap}
    {ps ps1 ps2 : List Place} {T T1 T2 : List Key}
    (a : CStep nodes ctx w wid G W heap ps T W1 heap1 ps1 T1)
    (b : CStep nodes ctx w wid G W1 heap1 ps1 T1 W2 heap2 ps2 T2) :
    CStep nodes ctx w wid G W heap ps T W2 heap2 ps2 T2 :=
  MStep.trans a b

/-- **`canonical_of`** of a place asked for, with a post `Q` of its `ensure` carried: the id of
its canonical place, decided as its own, in a step of the world, and `Q` of the result of `ensure`
(an id whose canonical place is the result). -/
theorem canonical_of_specQ {gE : Nat → Nat} {Ask : List Key → Place → Prop}
    {D : Finset Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {p : eval.outcome.Place} {π : Place} (hwe : WfExprs nodes)
    (hens : EnsureAt nodes ctx w A wid gE G Ask D π) (hM : CWorld nodes ctx w wid G W heap ps T)
    (hp : PlaceRep nodes heap p π) (hA : Ask T π)
    (hroom : canF gE D (wl W heap ps T) + 2 ≤ Usize.max)
    {Q : Usize × eval.query.world.World × eval.heap.Heap → Prop}
    (hQ : eval.query.world.World.ensure W heap p ⦃ Q ⦄) :
    eval.query.machine.canonical_of W heap p ⦃ r => ∃ ps' T' π',
      CStep nodes ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧ ps'[r.1.val]? = some π' ∧
      Done w T' π π' ∧ r.2.1.canon.val[r.1.val]? = some (some r.1) ∧
      wl r.2.1 r.2.2 ps' T' ≤ canF gE D (wl W heap ps T) ∧
      ∃ id : Usize, Q (id, r.2.1, r.2.2) ∧ r.2.1.canon.val[id.val]? = some (some r.1) ⦄ := by
  unfold eval.query.machine.canonical_of
  have hroomE : (ensH gE)^[ensN D.card] (load W heap ps + 2 + T.length +
      W.reached.entries.val.length) + 3 ≤ Usize.max := by
    unfold canF wl at hroom
    omega
  have hE := hens W heap ps T p hM.hctx hM.req hM.wf hM.small hM.rep hM.run hp hA
    (fun i σ hi _ => absurd hi (hM.idle i)) hM.wanted hroomE
  refine spec_bind (Lemma.Link.QueryWorld.spec_and hE hQ) ?_
  rintro ⟨id, W1, heap1⟩ ⟨hpost, hq⟩
  obtain ⟨hext, hwf1, hsm1, hctx1, hkw, hrk, hwant1, ps1, T1, hpre, htpre, hG1, hrep1, hid,
    hfin, hbound⟩ := hpost
  dsimp only at hext hwf1 hsm1 hctx1 hkw hrk hwant1 hrep1 hid hfin hbound
  have hp1 : PlaceRep nodes heap1 p π := placeRep_mono (nodesMono_refl nodes) hext hp
  have hπ1 : π ∈ ps1 := List.mem_of_getElem? hid
  have hl1 : ps1.length + 2 ≤ Usize.max := by
    have := cells_le_wl W1 heap1 ps1 T1
    unfold canF wl at hroom
    unfold wl at this
    omega
  refine spec_bind (world_id_spec hwe hwf1 hrep1 hp1 hl1) ?_
  rintro ⟨id2, W2⟩ ⟨ps2, hps2, hid2, hrep2, hpad, -⟩
  have hps2e : ps2 = ps1 := by
    rcases hps2 with e | ⟨hn, -⟩
    · exact e
    · exact absurd hπ1 hn
  subst hps2e
  have hW2 : W2 = W1 := by
    have := QueryMust.padded_zero (by simpa using hpad)
    exact this
  subst hW2
  have hnd := hrep1.table.2.1
  have hide : id2 = id := by
    have h1 : id2.val < ps2.length := (List.getElem?_eq_some_iff.mp hid2).1
    exact usize_ext ((List.Nodup.getElem?_inj h1 hnd).mp (hid2.trans hid.symm))
  subst hide
  obtain ⟨j, hj⟩ := hrep1.finCanon id2.val hfin
  have hcan : eval.query.world.World.canonical W2 id2 = ok (some j) := by
    unfold eval.query.world.World.canonical
    exact vec_index_ok hj
  show (do
    let o ← eval.query.world.World.canonical W2 id2
    match o with
    | none => fail Error.panic
    | some c => ok (c, W2, heap1)) ⦃ _ ⦄
  rw [hcan, bind_ok]
  simp only [spec_ok]
  obtain ⟨π0, π', v, ks, h0, h1, -, -, -, -, hjj, hdone⟩ := hrep1.canon id2.val j hj
  rw [hid] at h0
  cases h0
  refine ⟨ps2, T1, π', ⟨hext, hpre, htpre, hkw, hrk, ?_⟩, h1, hdone, hjj, ?_, ⟨_, hq, hj⟩⟩
  · refine ⟨hctx1.trans hM.hctx, Lemma.Machine.requestRep_mono hext hM.wf.2.1 hM.req hM.wfReq,
      Lemma.Machine.wfRequest_mono hext hM.wfReq, hwf1, hsm1, hrep1, hG1, ?_, hwant1⟩
    exact idle_of_keeps hM.idle hkw.2.2.1
  · unfold canF wl
    omega

/-- The room of `ensure` from that of `canonical_of`. -/
theorem ensRoom_of_canF {gE : Nat → Nat} {D : Finset Place} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hroom : canF gE D (wl W heap ps T) + 2 ≤ Usize.max) :
    (ensH gE)^[ensN D.card] (load W heap ps + 2 + T.length +
      W.reached.entries.val.length) + 3 ≤ Usize.max := by
  unfold canF wl at hroom
  omega

/-- **`canonical_of`** of a place asked for: C10b's `canonical_of_spec` (one proof). -/
theorem canonical_of_specC {gE : Nat → Nat} {Ask : List Key → Place → Prop}
    {D : Finset Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {p : eval.outcome.Place} {π : Place} (hwe : WfExprs nodes)
    (hens : EnsureAt nodes ctx w A wid gE G Ask D π) (hM : CWorld nodes ctx w wid G W heap ps T)
    (hp : PlaceRep nodes heap p π) (hA : Ask T π)
    (hroom : canF gE D (wl W heap ps T) + 2 ≤ Usize.max) :
    eval.query.machine.canonical_of W heap p ⦃ r => ∃ ps' T' π',
      CStep nodes ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧ ps'[r.1.val]? = some π' ∧
      Done w T' π π' ∧ r.2.1.canon.val[r.1.val]? = some (some r.1) ∧
      wl r.2.1 r.2.2 ps' T' ≤ canF gE D (wl W heap ps T) ⦄ :=
  canonical_of_spec hwe hens hM hp hA hroom

/-- **The canonical place of a place that `ensure` finished is finished** (the conjunct of the post
of `ensure` that `EnsureAt` lacks; named premise, requested of C9a). The Rust: `advance` sets
`finished[id]` only after `compute` of the place, when `canon[id] = Some(id)`, or by `materialize`,
when `finished[c]` for `canon[id] = Some(c)`; no write resets `finished` or changes a decided
`canon`. The premises are those of `EnsureAt`. -/
def EnsureFinCanon (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (wid : Bool) (gc : Nat → Nat) (G : List Key → Prop)
    (Ask : List Key → Place → Prop) (D : Finset Place) (π : Place) : Prop :=
  ∀ (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (p : eval.outcome.Place), W0.ctx = ctx → RequestRep heap0 ctx.request w.ctx.req →
    WfHeap nodes heap0 → CellsSmall heap0 → WorldRep nodes heap0 W0 w wid ps0 T0 → G T0 →
    PlaceRep nodes heap0 p π → Ask T0 π →
    (∀ (i : Nat) (σ : Place), W0.waiting.val[i]? = some true → ps0[i]? = some σ →
      ν w A π < ν w A σ) →
    W0.wanted.val = [] →
    (ensH gc)^[ensN D.card] (load W0 heap0 ps0 + 2 + T0.length +
      W0.reached.entries.val.length) + 3 ≤ Usize.max →
    eval.query.world.World.ensure W0 heap0 p ⦃ r => ∀ j : Usize,
      r.2.1.canon.val[r.1.val]? = some (some j) → r.2.1.finished.val[j.val]? = some true ⦄

/-- **`canonical_of`** of a place asked for, its canonical place finished (`EnsureFinCanon`). -/
theorem canonical_of_specF {gE : Nat → Nat} {Ask : List Key → Place → Prop}
    {D : Finset Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {p : eval.outcome.Place} {π : Place} (hwe : WfExprs nodes)
    (hens : EnsureAt nodes ctx w A wid gE G Ask D π)
    (hEF : EnsureFinCanon nodes ctx w A wid gE G Ask D π)
    (hM : CWorld nodes ctx w wid G W heap ps T)
    (hp : PlaceRep nodes heap p π) (hA : Ask T π)
    (hroom : canF gE D (wl W heap ps T) + 2 ≤ Usize.max) :
    eval.query.machine.canonical_of W heap p ⦃ r => ∃ ps' T' π',
      CStep nodes ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧ ps'[r.1.val]? = some π' ∧
      Done w T' π π' ∧ r.2.1.canon.val[r.1.val]? = some (some r.1) ∧
      wl r.2.1 r.2.2 ps' T' ≤ canF gE D (wl W heap ps T) ∧
      r.2.1.finished.val[r.1.val]? = some true ⦄ := by
  have hF := hEF W heap ps T p hM.hctx hM.req hM.wf hM.small hM.rep hM.run hp hA
    (fun i σ hi _ => absurd hi (hM.idle i)) hM.wanted (ensRoom_of_canF hroom)
  refine spec_mono (canonical_of_specQ hwe hens hM hp hA hroom hF) ?_
  rintro r ⟨ps', T', π', h1, h2, h3, h4, h5, id, hq, hid⟩
  exact ⟨ps', T', π', h1, h2, h3, h4, h5, hq r.1 hid⟩

end Lemma.Link.QueryClose
