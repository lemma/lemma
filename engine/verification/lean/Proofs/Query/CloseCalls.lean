module
public import Proofs.Query.ClosureFollow

public import Proofs.Query.WorldRep
public import Proofs.Query.WorldId
public import Proofs.Query.WorldWide
public import Proofs.Query.WorldSupplies
public import Proofs.Query.GlobalReads
public import Proofs.Query.RustWays
public import Proofs.Query.RustPlaceTable
public import Proofs.Query.RustIdSet
public import Proofs.Query.RustRecord
public import Proofs.Heap.Mono

/-! The calls of `close` (`machine.rs`) on the world (`world.rs`), in the world of the requests that
widen the request, each on the state of the Rust as the Lean (`WorldRep`): `World::id` gives the id
of a place, `World::record` its exact record, `World::supplies` whether a request of the world may
yet supply a member, and `World::global_reads` the global reads of a `given`. Each either does what
it says or stops for the indices. `World::changes` follows from `record`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.CloseCalls

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.TableSpec Lemma.Link.QueryTable

/-- **A call on the world** from the world `W` of the places `ps` on `heap` to the world `W'` of the
places `ps'` on `heap'`: the heap is extended and well formed, the context and the kind are kept,
the places and the ways only grow, and the world stands for the same Lean world. -/
structure WStep (nodes : List ir.program.Node) (c : Ctx) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (W' : eval.query.world.World)
    (heap' : eval.heap.Heap) (ps' : List Place) : Prop where
  heap : HeapExtends heap heap'
  wf : WfHeap nodes heap'
  ctx : W'.ctx = W.ctx
  kind : W'.kind = W.kind
  places : ps <+: ps'
  ways : W.ways.ways.val <+: W'.ways.ways.val
  rep : WorldRep nodes c (wide c) W' heap' ps'

theorem WStep.refl {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hw : WfHeap nodes heap)
    (hW : WorldRep nodes c (wide c) W heap ps) : WStep nodes c W heap ps W heap ps :=
  ⟨heapExtends_refl heap, hw, rfl, rfl, List.prefix_refl _, List.prefix_refl _, hW⟩

theorem WStep.trans {nodes : List ir.program.Node} {c : Ctx} {W W' W'' : eval.query.world.World}
    {heap heap' heap'' : eval.heap.Heap} {ps ps' ps'' : List Place}
    (a : WStep nodes c W heap ps W' heap' ps') (b : WStep nodes c W' heap' ps' W'' heap'' ps'') :
    WStep nodes c W heap ps W'' heap'' ps'' :=
  ⟨heapExtends_trans a.heap b.heap, b.wf, b.ctx.trans a.ctx, b.kind.trans a.kind,
    a.places.trans b.places, a.ways.trans b.ways, b.rep⟩

/-- **`World::id`**: the id of a place, added at the end of the table when the table lacks it, or a
stop when the table has no room for one more. Only the table and the flags per place change. -/
theorem id_spec {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c (wide c) W heap ps)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ) :
    eval.query.world.World.id W p ⦃ r => r.2.ctx = W.ctx ∧ r.2.kind = W.kind ∧
      r.2.ways = W.ways ∧ ∃ ps', ps <+: ps' ∧ WorldRep nodes c (wide c) r.2 heap ps' ∧
      match r.1 with
      | .Ok i => ps'[i.val]? = some ρ
      | .Err s => s = .Index ⦄ :=
  WorldId.world_id_proof hW hp

/-- **`World::record`** of a place that the answer for the place of an entry of `total` may read:
its exact record, whose ways are ways of the world, in a world with more places, or a stop for the
indices. -/
theorem record_spec {nodes : List ir.program.Node} {c : Ctx} {es : List Entry} {e : Entry}
    (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits)
    (hδ : c.δ = δRust) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hwf : WfHeap nodes heap)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    (hρ : Reaches (c.widening c.ann) e.place ρ) :
    eval.query.world.World.record W heap p ⦃ r => match r.1 with
      | .Ok rc => ∃ ps' a, WStep nodes c W heap ps r.2.1 r.2.2 ps' ∧
          WorldEnsure.Done r.2.1 ps' ρ ∧
          RecordRep nodes r.2.2 ps' r.2.1.ways rc a ∧
          ARec.Rep (c.widening c.ann) ρ a ∧
          ∀ j ∈ rc.ways.items.val.map (·.val), j < r.2.1.ways.ways.val.length
      | .Err s => s = .Index ⦄ := by
  have hg : GoodP (c.widening c.ann) c.ann ρ :=
    QueryDepthW.Rank.fin_reaches_good (QueryDepthW.Rank.ranked_widening hS _)
      (QueryDepthW.Rank.answer_good_widening hS _ hT e he) hρ
  refine spec_mono (WorldEnsure.record_wide_spec hS hrep hδ hW hwf hp hg) ?_
  rintro ⟨r, W1, heap1⟩ hr
  cases r with
  | Err s => exact hr
  | Ok rc =>
    obtain ⟨ps1, a, h1, h2, h3⟩ := hr
    exact ⟨ps1, a, ⟨h2.heap, h2.wf, h2.ctx, h2.kind, h2.places, h2.ways, h1⟩, h3⟩

/-- **`World::supplies`**: whether a request of the world may yet supply the member `l` of the
instance of a frame (`World.Supplies`). Only the facts of the paths change. -/
theorem supplies_spec {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hS : Setup c c.ann) (hW : WorldRep nodes c (wide c) W heap ps)
    (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap) {frame : Usize} {Φ : Frame}
    (hf : FrameRep nodes heap frame.val Φ) {l : Usize} (hl : NatRep l l.val)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.supplies W heap frame l ⦃ r =>
      (r.1 = true ↔ (c.widening c.ann).Supplies Φ l.val) ∧
      WStep nodes c W heap ps r.2.1 r.2.2 ps ∧ ∃ p1, r.2.1 = { W with paths := p1 } ⦄ := by
  have hctx := QueryGraph.worldRep_ctx hW
  have E := QueryGraph.pEnv_of hwf hctx hW.wfCtx hS
  obtain ⟨pps, I⟩ := QueryGraph.worldRep_pathsInv hW
  have hwe : WfExprs nodes := by rw [← hW.nodesEq]; exact hW.wfCtx.1.1
  have hfin := Lemma.Link.Encode.req_finite E.req
  unfold eval.query.world.World.supplies eval.query.world.World.try_supplies
  simp only [Std.bind_assoc]
  refine spec_bind (gv_frame_instance hf) ?_
  intro inst hinst
  split
  · refine spec_bind (WorldSupplies.key_open_spec E hwe I hinst hl hroom) ?_
    rintro ⟨r, W', heap', ⟨⟩⟩ ⟨⟨b,eq,hb⟩, ⟨hext, hwf', -, hsm⟩, p1, pps', hW', I'⟩
    dsimp only at eq hb hext hwf' hW' ⊢
    subst hW'
    subst r
    simp only [uncurry,plan.types.copied,bind_ok,spec_ok]
    refine ⟨hb.trans (WorldSupplies.supplies_iff hfin Φ l.val).symm, ?_, p1, rfl⟩
    exact ⟨hext, hwf', rfl, rfl, List.prefix_refl _, List.prefix_refl _,
      WorldMono.worldRep_mono (QueryGraph.worldRep_paths hW ⟨pps', I'⟩) hext hwf'
        (hsm hW.small)⟩
  · rename_i h
    rw [hkind] at h
    cases h

/-- **`World::global_reads`** of the `given` of the member `l` of the definition `d`, at a `given`
of the table that the answer for the place of an entry of `total` may read and that reads them: the places of
`GlobalRead`, by their ids, or a stop for the indices. -/
theorem global_reads_spec {nodes : List ir.program.Node} {c : Ctx} {es : List Entry} {e : Entry}
    (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits)
    (hδ : c.δ = δRust) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap)
    {d l : Usize} {Φ : Frame} {fb : Option Expr} {i : Nat}
    (hi : ps[i]? = some ⟨Φ, .given l.val fb⟩)
    (hρ : Reaches (c.widening c.ann) e.place ⟨Φ, .given l.val fb⟩)
    (hd : Φ.instance.definition = d.val) (hg : OpenGiven (c.widening c.ann) ⟨Φ, .given l.val fb⟩) :
    eval.query.world.World.global_reads W heap d l ⦃ r => match r.1 with
      | .Ok s => ∃ ps', WStep nodes c W heap ps r.2.1 r.2.2 ps' ∧
          ∃ xs, IdSetRep s xs ∧ (∀ i ∈ xs, i < ps'.length) ∧
          ∀ ρ, (∃ i ∈ xs, ps'[i]? = some ρ) ↔ GlobalRead (c.widening c.ann) d.val l.val ρ
      | .Err s => s = .Index ⦄ := by
  have hgood : GoodP (c.widening c.ann) c.ann ⟨Φ, .given l.val fb⟩ :=
    QueryDepthW.Rank.fin_reaches_good (QueryDepthW.Rank.ranked_widening hS _)
      (QueryDepthW.Rank.answer_good_widening hS _ hT e he) hρ
  obtain ⟨Φ', l', fb', D, m, he', -, hD, hm, -⟩ := hg
  cases he'
  refine spec_mono (Globals.global_reads_at_spec hS hrep hδ hW hkind hwf hi hgood hd
    ⟨D, m, by rw [← hd]; exact hD, hm⟩) ?_
  rintro ⟨r, W1, heap1⟩ hr
  cases r with
  | Err s => exact hr
  | Ok s =>
    obtain ⟨ps1, h1, h2, xs, h3, h4, h5⟩ := hr
    exact ⟨ps1, ⟨h2.heap, h2.wf, h2.ctx, h2.kind, h2.places, h2.ways, h1⟩, xs, h3, h4,
      fun ρ => (h5 ρ).symm⟩

/-- **`World::changes`** of a place that the answer for the place of an entry of `total` may read:
whether it may have a `present` source (`MayBePresent`), or a stop for the indices. -/
theorem changes_spec {nodes : List ir.program.Node} {c : Ctx} {es : List Entry} {e : Entry}
    (hS : Setup c c.ann) (hT : TotalLaw c es) (he : e ∈ es) (hrep : c.Fits)
    (hδ : c.δ = δRust) {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c (wide c) W heap ps) (hwf : WfHeap nodes heap)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ)
    (hρ : Reaches (c.widening c.ann) e.place ρ) :
    Lemma.Link.WorldStorage.directChanges W heap p ⦃ r => match r.1 with
      | .Ok b => ∃ ps', WStep nodes c W heap ps r.2.1 r.2.2 ps' ∧ WorldEnsure.Done r.2.1 ps' ρ ∧
          (b = true ↔ MayBePresent (c.widening c.ann) ρ)
      | .Err s => s = .Index ⦄ := by
  obtain ⟨_,complete,_⟩ := spec_imp_exists (record_spec hS hT he hrep hδ hW hwf hp hρ)
  rw [Lemma.Link.WorldStorage.changes_eq complete]
  refine spec_bind (record_spec hS hT he hrep hδ hW hwf hp hρ) ?_
  rintro ⟨r, W1, heap1⟩ hr
  simp only [uncurry]
  cases r with
  | Err s =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact hr
  | Ok rc =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨ps1, a, hst, hd, ha, har, -⟩ := hr
    refine spec_bind (rep_is_top_spec ha.1) ?_
    intro b hb
    rw [spec_ok]
    exact ⟨ps1, hst, hd, hb.trans har.top⟩

/-- At a `given` that reads its global reads, the reads of `AStep.openReads` are the global reads
of its member. -/
theorem openRead_iff {w : World} {Φ : Frame} {l : Nat} {fb : Option Expr}
    (hg : OpenGiven w ⟨Φ, .given l fb⟩) (ρ : Place) :
    OpenRead w ⟨Φ, .given l fb⟩ ρ ↔ GlobalRead w Φ.instance.definition l ρ := by
  obtain ⟨Φ', l', fb', D, m, he, hb, hD, hm, hsup⟩ := hg
  simp only [Place.mk.injEq, Expr.given.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  constructor
  · rintro ⟨Φ1, l1, fb1, D1, m1, rv, f, rs, he1, -, hD1, hm1, -, hsh, hn, hu, hρ⟩
    simp only [Place.mk.injEq, Expr.given.injEq] at he1
    obtain ⟨rfl, rfl, rfl⟩ := he1
    exact ⟨D1, m1, rv, f, rs, hD1, hm1, hsh, hn, hu, hρ⟩
  · rintro ⟨D1, m1, rv, f, rs, hD1, hm1, hsh, hn, hu, hρ⟩
    exact ⟨Φ, l, fb, D1, m1, rv, f, rs, rfl, hb, hD1, hm1, hsup, hsh, hn, hu, hρ⟩

end Lemma.Link.CloseCalls
