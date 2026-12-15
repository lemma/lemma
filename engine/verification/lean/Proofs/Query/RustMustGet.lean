module
public import Proofs.Query.RustMustSet
public import Proofs.Query.RustWorldEnsure9
public import Proofs.QueryMustSet

/-! Part C10b of goal 5, run 1: **the world in the run of `must`, `canonical_of` and
`Musts::get`** (`machine.rs`).

The world of the run of `must` (`MWorld .. false`) is a world of the model (`WorldRep`, accepting;
`MWorld .. true` is the widening world of the run of `query`, C10a) under a
table of the run `G`, of the context `ctx` and its request, in a well formed heap, with no place
waiting and none wanted: `must` calls `World::ensure` (through `canonical_of` and `World::record`)
only between its own steps, and `ensure` leaves the world so (`EnsureAt`). A step of the world
(`MStep`) extends the heap, the places and the table, and keeps the finished places, the decided
canonical places and the records of the finished places.

`canonical_of` of a place asked for gives the id of its canonical place (`Done`), decided as its
own (`canonical_of_spec`). The sets of `must` (`MustsRep`) are kept by canonical place id: each
entry of the index is an id of the table whose set in `sets` stands for `mustSet` of its place.
`Musts::get` gives the set of the canonical place of a place, or that canonical place when it has
none yet (`get_spec`). The room: `EnsureAt`'s bound, iterated over the run in the machine; here
each function takes the room of its own call on the measure `wl` of the world. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {wid : Bool} {G : List Key → Prop}

/-! ## The world of the run -/

/-- **The world in the run of `must`** (`wid = false`; `true`: of `query`). -/
structure MWorld (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (G : List Key → Prop) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (T : List Key) : Prop where
  hctx : W.ctx = ctx
  req : RequestRep heap ctx.request w.ctx.req
  wfReq : WfRequest heap ctx.request
  wf : WfHeap nodes heap
  small : CellsSmall heap
  rep : WorldRep nodes heap W w wid ps T
  run : G T
  idle : ∀ i : Nat, W.waiting.val[i]? ≠ some true
  wanted : W.wanted.val = []

/-- The measure of a world that `ensure` bounds: its load, the roots met and the table
`reached`. -/
def wl (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key) :
    Nat :=
  load W heap ps + 2 + T.length + W.reached.entries.val.length

/-- **A step of the world in the run of `must`.** -/
structure MStep (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (G : List Key → Prop) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (T : List Key) (W' : eval.query.world.World) (heap' : eval.heap.Heap)
    (ps' : List Place) (T' : List Key) : Prop where
  ext : HeapExtends heap heap'
  pre : ps <+: ps'
  tpre : T <+: T'
  keeps : KeepsW W W'
  recs : RecKeep W W'
  state : MWorld nodes ctx w wid G W' heap' ps' T'

theorem MStep.refl {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (h : MWorld nodes ctx w wid G W heap ps T) :
    MStep nodes ctx w wid G W heap ps T W heap ps T :=
  ⟨heapExtends_refl _, List.prefix_refl _, List.prefix_refl _, keepsW_of_keeps (keeps_refl W),
    recKeep_same rfl, h⟩

theorem MStep.trans {W W1 W2 : eval.query.world.World} {heap heap1 heap2 : eval.heap.Heap}
    {ps ps1 ps2 : List Place} {T T1 T2 : List Key}
    (a : MStep nodes ctx w wid G W heap ps T W1 heap1 ps1 T1)
    (b : MStep nodes ctx w wid G W1 heap1 ps1 T1 W2 heap2 ps2 T2) :
    MStep nodes ctx w wid G W heap ps T W2 heap2 ps2 T2 := by
  refine ⟨heapExtends_trans a.ext b.ext, a.pre.trans b.pre, a.tpre.trans b.tpre, ?_,
    fun i r hf hr => b.recs i r (a.keeps.1 i hf) (a.recs i r hf hr), b.state⟩
  obtain ⟨a1, a2, ⟨k, a3⟩, -⟩ := a.keeps
  obtain ⟨b1, b2, ⟨k', b3⟩, -⟩ := b.keeps
  refine ⟨fun i h => b1 i (a1 i h), fun i j h => b2 i j (a2 i j h), ⟨k + k', ?_⟩, rfl⟩
  have a3' : W1.waiting.val = W.waiting.val ++ List.replicate k false := a3
  have b3' : W2.waiting.val = W1.waiting.val ++ List.replicate k' false := b3
  show W2.waiting.val = _
  rw [b3', a3', List.append_assoc, List.replicate_add]

/-- The world in the run keeps no place waiting under the padding of `Keeps`. -/
theorem idle_of_keeps {W W' : eval.query.world.World} (h : ∀ i : Nat, W.waiting.val[i]? ≠ some true)
    (hk : ∃ k, W'.waiting.val = W.waiting.val ++ List.replicate k false) :
    ∀ i : Nat, W'.waiting.val[i]? ≠ some true := by
  obtain ⟨k, hk⟩ := hk
  intro i hi
  rw [hk] at hi
  by_cases hl : i < W.waiting.val.length
  · rw [List.getElem?_append_left hl] at hi
    exact h i hi
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate] at hi
    split_ifs at hi
    cases hi

/-- The ids of a world padded by nothing: the same world. -/
theorem padded_zero {W W' : eval.query.world.World} (h : Padded W W' 0) : W' = W := by
  obtain ⟨t, c, s, f, wt, a, rfl, hc, hs, hf, hw, ha, ht, -, -⟩ := h
  rw [ht rfl]
  have e1 : c = W.canon := by apply alloc.vec.Vec.ext; simpa using hc
  have e2 : s = W.swaps := by apply alloc.vec.Vec.ext; simpa using hs
  have e3 : f = W.finished := by apply alloc.vec.Vec.ext; simpa using hf
  have e4 : wt = W.waiting := by apply alloc.vec.Vec.ext; simpa using hw
  have e5 : a = W.asked := by apply alloc.vec.Vec.ext; simpa using ha
  subst e1 e2 e3 e4 e5
  rfl

/-! ## `canonical_of` -/

/-- The bound of `canonical_of` on the measure of the world: that of `ensure`. -/
noncomputable def canF (gE : Nat → Nat) (D : Finset Place) (x : Nat) : Nat :=
  (ensH gE)^[ensN D.card] x + 2

theorem cells_le_wl (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (T : List Key) : heap.cells.val.length + ps.length + 2 ≤ wl W heap ps T := by
  unfold wl load
  omega

/-- **`canonical_of`** of a place asked for: the id of its canonical place, decided as its own,
in a step of the world. -/
theorem canonical_of_spec {A : Annotations} {gE : Nat → Nat} {Ask : List Key → Place → Prop}
    {D : Finset Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {p : eval.outcome.Place} {π : Place} (hwe : WfExprs nodes)
    (hens : EnsureAt nodes ctx w A wid gE G Ask D π) (hM : MWorld nodes ctx w wid G W heap ps T)
    (hp : PlaceRep nodes heap p π) (hA : Ask T π)
    (hroom : canF gE D (wl W heap ps T) + 2 ≤ Usize.max) :
    eval.query.machine.canonical_of W heap p ⦃ r => ∃ ps' T' π',
      MStep nodes ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧ ps'[r.1.val]? = some π' ∧
      Done w T' π π' ∧ r.2.1.canon.val[r.1.val]? = some (some r.1) ∧
      wl r.2.1 r.2.2 ps' T' ≤ canF gE D (wl W heap ps T) ⦄ := by
  unfold eval.query.machine.canonical_of
  have hroomE : (ensH gE)^[ensN D.card] (load W heap ps + 2 + T.length +
      W.reached.entries.val.length) + 3 ≤ Usize.max := by
    unfold canF wl at hroom
    omega
  have hE := hens W heap ps T p hM.hctx hM.req hM.wf hM.small hM.rep hM.run hp hA
    (fun i σ hi _ => absurd hi (hM.idle i)) hM.wanted hroomE
  refine spec_bind hE ?_
  rintro ⟨id, W1, heap1⟩ hpost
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
    have := padded_zero (by simpa using hpad)
    exact this
  subst hW2
  have hnd := hrep1.table.2.1
  have hide : id2 = id := by
    have h1 : id2.val < ps2.length := (List.getElem?_eq_some_iff.mp hid2).1
    exact usize_ext ((List.Nodup.getElem?_inj h1 hnd).mp (hid2.trans hid.symm))
  subst hide
  obtain ⟨j, hj⟩ := hrep1.finCanon id2.val hfin
  have hcl : id2.val < W2.canon.val.length := (List.getElem?_eq_some_iff.mp hj).1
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
  refine ⟨ps2, T1, π', ⟨hext, hpre, htpre, ?_, hrk, ?_⟩, h1, hdone, hjj, ?_⟩
  · exact hkw
  · refine ⟨hctx1.trans hM.hctx, Lemma.Machine.requestRep_mono hext hM.wf.2.1 hM.req hM.wfReq,
      Lemma.Machine.wfRequest_mono hext hM.wfReq, hwf1, hsm1, hrep1, hG1, ?_, hwant1⟩
    exact idle_of_keeps hM.idle hkw.2.2.1
  · unfold canF wl
    omega

/-! ## The sets computed and `Musts::get` -/

/-- **The sets of `must` computed so far**: every entry of the index is at the key `(a, 0, 0)` of an
id `a` of the table, and its set stands for `mustSet` of the place of `a`. -/
def MustsRep (heap : eval.heap.Heap) (w : World) (A : Annotations) (ps : List Place)
    (ms : eval.query.machine.Musts) : Prop :=
  WfKeyTable ms.index ∧ ∀ a b c k, keyGet ms.index a b c = some k →
    b = 0 ∧ c = 0 ∧ ∃ π s, ps[a]? = some π ∧ ms.sets.val[k]? = some s ∧
      KSet heap s (mustSet w A π)

theorem mustsRep_mono {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    {ms : eval.query.machine.Musts} (he : HeapExtends heap heap') (hp : ps <+: ps')
    (h : MustsRep heap w A ps ms) : MustsRep heap' w A ps' ms := by
  refine ⟨h.1, fun a b c k hk => ?_⟩
  obtain ⟨hb, hc, π, s, hπ, hs, hS⟩ := h.2 a b c k hk
  obtain ⟨t, rfl⟩ := hp
  exact ⟨hb, hc, π, s, getElem?_append_of hπ, hs, kSet_mono he hS⟩

/-- **`Musts::get`** of a place asked for: in a step of the world, its canonical place `π'`, and the
set of `π'` when it is computed, else the place `π'`, with no entry in the index. -/
theorem musts_get_spec {A : Annotations} {gE : Nat → Nat} {Ask : List Key → Place → Prop}
    {D : Finset Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {ms : eval.query.machine.Musts} {q : eval.outcome.Place} {π : Place}
    (hwe : WfExprs nodes) (hens : EnsureAt nodes ctx w A false gE G Ask D π)
    (hM : MWorld nodes ctx w false G W heap ps T) (hms : MustsRep heap w A ps ms)
    (hp : PlaceRep nodes heap q π) (hA : Ask T π)
    (hroom : canF gE D (wl W heap ps T) + 2 ≤ Usize.max) :
    eval.query.machine.Musts.get ms W heap q ⦃ r => ∃ ps' T' π',
      MStep nodes ctx w false G W heap ps T r.2.1 r.2.2 ps' T' ∧ Done w T' π π' ∧
      MustsRep r.2.2 w A ps' ms ∧ wl r.2.1 r.2.2 ps' T' ≤ canF gE D (wl W heap ps T) ∧
      (∀ s, r.1 = .Ok s → KSet r.2.2 s (mustSet w A π')) ∧
      (∀ x, r.1 = .Err x → ∃ c : Usize, PlaceRep nodes r.2.2 x π' ∧ ps'[c.val]? = some π' ∧
        keyGet ms.index c.val 0 0 = none ∧ r.2.1.canon.val[c.val]? = some (some c)) ⦄ := by
  unfold eval.query.machine.Musts.get
  refine spec_bind (canonical_of_spec hwe hens hM hp hA hroom) ?_
  rintro ⟨c, W1, heap1⟩ ⟨ps1, T1, π', hst, hc, hdone, hcc, hwl⟩
  dsimp only at hst hc hdone hcc hwl
  have hms1 := mustsRep_mono hst.ext hst.pre hms
  have hcells : heap1.cells.val.length + 2 ≤ Usize.max := by
    have := cells_le_wl W1 heap1 ps1 T1
    omega
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (get_spec ms.index (c, 0#usize, 0#usize) hms.1)
  show (do
    let o ← eval.table.KeyTable.get ms.index (c, 0#usize, 0#usize)
    match o with
    | none => do
      let p ← eval.query.table.PlaceTable.place W1.table c
      ok (core.result.Result.Err p, W1, heap1)
    | some k => do
      let ks ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        eval.query.machine.KeySet) ms.sets k
      let ks1 ← eval.query.machine.KeySet.copy ks
      ok (core.result.Result.Ok ks1, W1, heap1)) ⦃ _ ⦄
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp only []
    obtain ⟨p, hp1, hpr, -⟩ := spec_imp_exists (placeTable_place_spec hst.state.rep.table hc)
    rw [hp1, bind_ok, spec_ok]
    refine ⟨ps1, T1, π', hst, hdone, hms1, hwl, ?_, ?_⟩
    · intro s h
      simp at h
    · intro x hx
      have hx' : p = x := by simpa using hx
      subst hx'
      refine ⟨c, hpr, hc, ?_, hcc⟩
      simpa using hov.symm
  | some k =>
    simp only []
    have hk : keyGet ms.index c.val 0 0 = some k.val := by simpa using hov.symm
    obtain ⟨-, -, π2, s, hπ2, hs, hS⟩ := hms1.2 c.val 0 0 k.val hk
    rw [hc] at hπ2
    cases hπ2
    rw [vec_index_ok hs, bind_ok]
    obtain ⟨s1, hs1, hs1r⟩ := spec_imp_exists (ks_copy_spec hS hcells)
    rw [hs1, bind_ok, spec_ok]
    refine ⟨ps1, T1, π', hst, hdone, hms1, hwl, ?_, ?_⟩
    · intro s' h
      have h' : s1 = s' := by simpa using h
      subst h'
      exact hs1r
    · intro x hx
      simp at hx

end Lemma.Link.QueryMust
