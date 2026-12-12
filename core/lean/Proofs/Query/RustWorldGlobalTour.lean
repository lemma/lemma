module
public import Proofs.Query.RustWorldGlobalInsts
public import Proofs.Query.RustWorldGlobalFacts

/-! Part C9d of goal 5: `World::global_walk`, the walk over the canonical instances of the global
reads of a member: for each instance `k` of `insts` in turn, its children (`global_children`) and
the steps to them (`global_steps`), which add the new canonical instances at the end. The invariant
(`TourInv`) keeps every instance an instance of the walks (`WalkInst`) whose roots are the first
met, and records per walked instance its own places and its steps (`Walked`); the walk ends since
the instances are distinct cells of instances of the walks, at most `instBound w` of them. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomUnit Lemma.Ir.Hnf

/-! ## Bounds -/

theorem grows_gcF {g : Nat → Nat} (hg : Grows g) (NE NU MM : Nat) : Grows (gcF g NE NU MM) := by
  have hA := grows_iterate (grows_appF hg) NE
  have hM := grows_iterate (grows_memB hg) MM
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold gcF
    exact hM.1 (hA.1 (by omega))
  · unfold gcF
    exact (show n ≤ 2 * n + 3 * NU by omega).trans ((hA.2 _).trans (hM.2 _))

theorem gcF_le_M {g : Nat → Nat} (hg : Grows g) {M M' : Nat} (h : M ≤ M') (NE NU n : Nat) :
    gcF g NE NU M n ≤ gcF g NE NU M' n :=
  iterate_le_iterate (grows_memB hg) h _

/-- The children of one instance of the walk at most, from the size `n` of the walk. -/
def walkC (g : Nat → Nat) (NE NU MM n : Nat) : Nat := (NE + MM) * gcF g NE NU MM n

/-- The growth of the size of the walk (`walkQ`) by one instance: its children (`gcF`), the steps
to them (`childF` per child), and as many more roots met, entries of `reached`, steps and edges. -/
def walkF (g : Nat → Nat) (NE NU MM n : Nat) : Nat :=
  (childF g)^[walkC g NE NU MM n] (gcF g NE NU MM n) + n + 4 * walkC g NE NU MM n +
    5 * gcF g NE NU MM n

theorem grows_walkF {g : Nat → Nat} (hg : Grows g) (NE NU MM : Nat) :
    Grows (walkF g NE NU MM) := by
  have hX := grows_gcF hg NE NU MM
  have hC : Grows (childF g) := grows_iterate (grows_stepF hg) 7
  refine ⟨fun a b hab => ?_, fun n => by unfold walkF; omega⟩
  have h1 := hX.1 hab
  have h2 : walkC g NE NU MM a ≤ walkC g NE NU MM b := Nat.mul_le_mul_left _ h1
  have h3 : (childF g)^[walkC g NE NU MM a] (gcF g NE NU MM a) ≤
      (childF g)^[walkC g NE NU MM b] (gcF g NE NU MM b) :=
    ((grows_iterate hC _).1 h1).trans (iterate_le_iterate hC h2 _)
  unfold walkF
  omega

/-- The size of a walk: the world (`wq`), the steps and the edges. -/
def walkQ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (gw : eval.query.world.GlobalWalk) (out : eval.query.world.Globals) : Nat :=
  wq W heap ps T + gw.steps.val.length + out.edges.val.length

/-! ## What the walk records -/

/-- What `global_children` gives for the instance `I` of the definition `D`: its children
`chs`, read in `W1`, the heap `heap1` and the table `ps1` (the `Ok` part of
`global_children_spec`). -/
def GCOk (nodes : List ir.program.Node) (w : World) (leads : List Bool) (D : Definition)
    (I : Instance) (W1 : eval.query.world.World) (heap1 : eval.heap.Heap) (ps1 : List Place)
    (chs : List eval.query.world.Reached) : Prop :=
  ReadsAll ps1 chs ∧ (∀ y ∈ chs, ReadsFin W1 y.reads) ∧
    (∀ y ∈ chs, GChild nodes w leads (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D I
      heap1 ps1 y) ∧
    (∀ k e, k < W1.ctx.tables.application_of.entries.val.length →
      W1.ctx.tables.application_of.entries.val[k]? = some e → e.key.1.val = I.definition →
      AppliesLead w leads I.definition e.key.2.1.val → ∀ J, AppOf w I e.key.2.1.val J →
        ∃ y ∈ chs, InstanceRep nodes heap1 y.«instance».val J) ∧
    (∀ mm J ρ, GMemAt leads (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D
      D.members.length mm → RowRd w I mm.label none (fun _ => False) J ρ →
      ∃ y ∈ chs, InstanceRep nodes heap1 y.«instance».val J ∧ Holds ps1 y.reads ρ) ∧
    (∀ mm J, GMemAt leads (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D
      D.members.length mm → RowOf w I mm.label none J →
      ∃ y ∈ chs, InstanceRep nodes heap1 y.«instance».val J)

/-- The own places of the instance `I` of the definition `D`: the sizes of the units at its site,
and the lists of its members walked (`global_children`'s `mine`). -/
def OwnAt (w : World) (leads : List Bool) (units : List (Usize × Usize × Usize)) (D : Definition)
    (I : Instance) (ρ : Place) : Prop :=
  (∃ sd : Usize, w.ctx.evidence.site (Demand.zeroToOne I.path) = some sd.val ∧
    SiteSize I sd units ρ) ∨
  ∃ mm, GMemAt leads (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D D.members.length mm ∧
    ∃ m, D.member mm.label = some m ∧ w.RowsRead I mm.label m ∧ ρ = ⟨I.frame mm.label, m.expr⟩

/-- The canonical places of a world over the table `ps` and the roots met `T`: a decided id has a
canonical place, the place swapped along swaps of roots of one class, where `canonicalize` ends
under `T` (`Done`), and a finished id is decided. -/
def CanonFacts (w : World) (W : eval.query.world.World) (ps : List Place) (T : List Key) : Prop :=
  (∀ (i : Nat) (j : Usize), W.canon.val[i]? = some (some j) →
    ∃ π ks, ps[i]? = some π ∧ SwapsOk w ks π ∧ ps[j.val]? = some (canonOf ks π) ∧
      Done w T π (canonOf ks π)) ∧
  ∀ i : Nat, W.finished.val[i]? = some true → ∃ j : Usize, W.canon.val[i]? = some (some j)

theorem canonFacts_of_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {w : World} {wid : Bool} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) : CanonFacts w W ps T := by
  refine ⟨fun i j hj => ?_, h.finCanon⟩
  obtain ⟨π, π', v, ks, h1, h2, -, -, h5, h6, -, h8⟩ := h.canon i j hj
  subst h5
  exact ⟨π, ks, h1, h6, h2, h8⟩

/-- What the walk recorded for its instance `k`: the instance `I` at `insts[k]`, its own places
`mine` (`OwnAt`, over the table `ps1` of its children), its children (`GCOk`), the canonical
places of the world `W1` of its children (`CanonFacts`, under roots met that `T` extends), and its steps
`news`, one per child, in order (`StepOut`, in the world `W1` of its children). -/
def Walked (nodes : List ir.program.Node) (w : World) (leads : List Bool)
    (units : List (Usize × Usize × Usize)) (T : List Key) (heap : eval.heap.Heap)
    (ps : List Place) (insts : List Usize) (edges : List (Usize × Usize × Usize)) (k : Usize)
    (mine : eval.query.table.IdSet) (news : List (Usize × Usize × eval.query.table.IdSet)) :
    Prop :=
  ∃ ci I D W1 heap1 ps1 chs, insts[k.val]? = some ci ∧ InstanceRep nodes heap ci.val I ∧
    WalkInst w I ∧ w.ctx.prog.definitions[I.definition]? = some D ∧ HeapExtends heap1 heap ∧
    ps1 <+: ps ∧ ReadsOk ps1 mine ∧ (∀ ρ, Holds ps1 mine ρ ↔ OwnAt w leads units D I ρ) ∧
    GCOk nodes w leads D I W1 heap1 ps1 chs ∧
    (∃ T1, T1 <+: T ∧ CanonFacts w W1 ps1 T1 ∧ WCtx nodes W1.ctx w) ∧
    news.length = chs.length ∧
    ∀ (c : Nat) st, news[c]? = some st → ∃ ch, chs[c]? = some ch ∧
      StepOut nodes w T I.path heap W1 insts edges k ch st

theorem walked_mono {nodes : List ir.program.Node} {w : World} {leads : List Bool}
    {units : List (Usize × Usize × Usize)} {T T' : List Key} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {insts insts' : List Usize} {edges edges' : List (Usize × Usize × Usize)}
    {k : Usize} {mine : eval.query.table.IdSet}
    {news : List (Usize × Usize × eval.query.table.IdSet)} (he : HeapExtends heap heap')
    (hp : ps <+: ps') (hT : T <+: T') (hi : insts <+: insts') (hE : edges <+: edges')
    (h : Walked nodes w leads units T heap ps insts edges k mine news) :
    Walked nodes w leads units T' heap' ps' insts' edges' k mine news := by
  obtain ⟨ci, I, D, W1, heap1, ps1, chs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h9c, h10, h11⟩ := h
  refine ⟨ci, I, D, W1, heap1, ps1, chs, getElem?_of_prefix hi h1, gv_instanceRep_ext he h2, h3,
    h4, heapExtends_trans h5 he, h6.trans hp, h7, h8, h9,
    (let ⟨T1, hT1, hc1⟩ := h9c; ⟨T1, hT1.trans hT, hc1⟩), h10, fun c st hc => ?_⟩
  obtain ⟨ch, a, b⟩ := h11 c st hc
  exact ⟨ch, a, stepOut_mono he hT hi hE b⟩

/-- The state of a world along the walk, from the world `W0`: the heap extends, the world is one of
the model, the roots met grow within `G`. -/
def TourState (nodes : List ir.program.Node) (w : World) (wid : Bool) (G : List Key → Prop)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key) : Prop :=
  HeapExtends heap0 heap ∧ WfHeap nodes heap ∧ CellsSmall heap ∧ W.ctx = W0.ctx ∧ KeepsR W0 W ∧
    ps0 <+: ps ∧ T0 <+: T ∧ G T ∧ WorldRep nodes heap W w wid ps T

/-- **The invariant of `global_walk` after `k` instances**: the state (`TourState`); the index of
the instances and the table of the edges; the instances and edges only grow and the places stay;
every new edge has the keys `EdgesOk` asks; every instance is one of the walks with its roots first,
and the edges spell its innermost root; every instance added is the target of a
step; one own set per instance walked; the steps are those of the first `k` instances in order
(`Walked`). -/
def TourInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (G : List Key → Prop)
    (leads : List Bool) (units : List (Usize × Usize × Usize))
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (gw0 : eval.query.world.GlobalWalk) (out0 : eval.query.world.Globals)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (gw : eval.query.world.GlobalWalk) (out : eval.query.world.Globals) (k : Nat) : Prop :=
  k ≤ gw.insts.val.length ∧ TourState nodes w wid G W0 heap0 ps0 T0 W heap ps T ∧
    InstIndex gw.insts.val gw.index ∧ Lemma.Machine.TableHolds gw.made out.edges.val ∧
    gw0.insts.val <+: gw.insts.val ∧ out0.edges.val <+: out.edges.val ∧
    out.places = out0.places ∧
    (∀ e ∈ out.edges.val, e ∈ out0.edges.val ∨ (EdgeKeyOk w T heap e ∧ EdgeRoot T heap e)) ∧
    (∀ i ∈ gw.insts.val, ∃ J, InstanceRep nodes heap i.val J ∧ WalkInst w J ∧
      RootsFirst w T J.path) ∧
    (∀ i ∈ gw.insts.val, ∃ J F C, InstanceRep nodes heap i.val J ∧ Innermost J.path F.length ∧
      F <+: J.path ∧ SpellsH heap out.edges.val F C) ∧
    (∀ j, gw0.insts.val.length ≤ j → j < gw.insts.val.length → ∃ st ∈ gw.steps.val,
      st.2.1.val = j) ∧
    gw.own.val.length = k ∧
    ∃ Ls : List (List (Usize × Usize × eval.query.table.IdSet)), Ls.length = k ∧
      gw.steps.val = gw0.steps.val ++ Ls.flatten ∧
      ∀ (j : Usize) mine news, gw.own.val[j.val]? = some mine → Ls[j.val]? = some news →
        Walked nodes w leads units T heap ps gw.insts.val out.edges.val j mine news

/-- What `global_walk` gives: on `Ok` the invariant with every instance walked; on `Err` a place
of `GlobalDem`, not finished; the size of the walk (`walkQ`, `wq`) within `walkF` iterated
`instBound w` times. -/
def TourPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (G : List Key → Prop)
    (d l : Nat) (leads : List Bool) (units : List (Usize × Usize × Usize)) (B : Nat)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (gw0 : eval.query.world.GlobalWalk) (out0 : eval.query.world.Globals)
    (r : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.GlobalWalk × eval.query.world.Globals) : Prop :=
  match r.1 with
  | .Ok _ => ∃ ps T, TourInv nodes w wid G leads units W0 heap0 ps0 T0 gw0 out0 r.2.1 r.2.2.1 ps
      T r.2.2.2.1 r.2.2.2.2 r.2.2.2.1.insts.val.length ∧
      walkQ r.2.1 r.2.2.1 ps T r.2.2.2.1 r.2.2.2.2 ≤ B
  | .Err q => ∃ ps T, TourState nodes w wid G W0 heap0 ps0 T0 r.2.1 r.2.2.1 ps T ∧
      wq r.2.1 r.2.2.1 ps T ≤ B ∧
      ∃ σ, PlaceRep nodes r.2.2.1 q σ ∧ GlobalDem w d l σ ∧ Unfin r.2.1 ps σ

/-! ## Facts used by the loop -/

theorem not_holds_nil {ps : List Place} {s : eval.query.table.IdSet} (hs : IdSetRep s [])
    (ρ : Place) : ¬ Holds ps s ρ := by
  rintro ⟨i, hi, -⟩
  rw [idsOf_eq hs] at hi
  cases hi

/-- **A walked instance is of a definition** (its sites are, `hdefs`). -/
theorem walkInst_def {A : Annotations} {L : Limits} {w : World} (E : Demand.Env w A L)
    (hdefs : ∀ q dd, w.ctx.evidence.site q = some dd → ∃ D, w.ctx.prog.definitions[dd]? = some D)
    {I : Instance} (hI : WalkInst w I) : ∃ D, w.ctx.prog.definitions[I.definition]? = some D := by
  obtain ⟨⟨rs0, hpar⟩, q0, dd, hm0, hs0⟩ := hI
  have hMS := (region_inst (aInst_region E hpar ⟨q0, dd, hm0, hs0⟩).1).1
  have hdd : dd = I.definition := hMS q0 hm0 dd hs0
  subst hdd
  exact hdefs q0 _ hs0

/-- Distinct cells are at most the cells of the heap. -/
theorem insts_le_cells {nodes : List ir.program.Node} {heap : eval.heap.Heap} {insts : List Usize}
    {index : eval.table.KeyTable} (hix : InstIndex insts index)
    (h : ∀ i ∈ insts, ∃ J, InstanceRep nodes heap i.val J) :
    insts.length ≤ heap.cells.val.length := by
  have hnd := instIndex_nodup hix
  have h2 : (insts.map (·.val)).Nodup :=
    hnd.map_on fun a _ b _ hab => UScalar.eq_of_val_eq hab
  have := nodup_length_le_of_lt h2 (fun j hj => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    obtain ⟨J, hJ⟩ := h i hi
    exact hJ.lt)
  simpa using this

/-! ## The loop of `global_walk` -/

/-- **The loop of `global_walk`**: from a state of the invariant after `k` instances whose size is
within `walkF` iterated `k` times, the walk ends (`TourPost`). -/
theorem global_walk_loop_spec {nodes : List ir.program.Node} (hn : WfExprs nodes) {w : World}
    {A : Annotations} {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat}
    (hg : Grows g) (hK : KidsSpec nodes g) {G : List Key → Prop}
    {d l : Nat} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place}
    {T0 : List Key} (hc : WCtx nodes W0.ctx w) (hwalk : WalkSpec nodes W0.ctx w wid g)
    (hreq : RequestRep heap0 W0.ctx.request w.ctx.req) (hsite : SiteSpec nodes W0.ctx w)
    (hGM : ∀ T', G T' → GoodMet w T')
    (hGc : ∀ T' R, G T' → GlobalRootAt w d l T' R → G (ins w T' R))
    (hReach : wid = true → WorldCheck w A (Reach w))
    {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    (units : Slice (Usize × Usize × Usize))
    (hu : units.val.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (hne : units.val ≠ []) (huo : ∀ sd, UnitsOk nodes sd units.val) (leads : Slice Bool)
    (hleads : ∀ x b, leads.val[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units.val) x))
    (hll : ∀ d' n l' f args, w.ctx.evidence.application d' n = some (l', .apply f n args) →
      f < leads.val.length)
    (hal : ∀ d' n, AppliesLead w leads.val d' n → n < nameLimit)
    (hdefs : ∀ q dd, w.ctx.evidence.site q = some dd → ∃ D, w.ctx.prog.definitions[dd]? = some D)
    (hnl : ∀ (dd : Nat) (D : Definition), w.ctx.prog.definitions[dd]? = some D →
      ∀ mm ∈ D.members, mm.label < nameLimit)
    {MM : Nat} (hMM : ∀ (dd : Nat) (D : Definition), w.ctx.prog.definitions[dd]? = some D →
      D.members.length ≤ MM)
    (gw0 : eval.query.world.GlobalWalk) (out0 : eval.query.world.Globals)
    (hroom : (walkF g W0.ctx.tables.application_of.entries.val.length units.val.length MM)^[instBound w]
      (walkQ W0 heap0 ps0 T0 gw0 out0) + 5 ≤ Usize.max)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (gw : eval.query.world.GlobalWalk) (out : eval.query.world.Globals) (k : Usize)
    (hinv : TourInv nodes w wid G leads.val units.val W0 heap0 ps0 T0 gw0 out0 W heap ps T gw out
      k.val)
    (hQ : walkQ W heap ps T gw out ≤
      (walkF g W0.ctx.tables.application_of.entries.val.length units.val.length MM)^[k.val]
        (walkQ W0 heap0 ps0 T0 gw0 out0)) :
    eval.query.world.World.global_walk_loop W heap units leads gw out k ⦃ r =>
      TourPost nodes w wid G d l leads.val units.val
        ((walkF g W0.ctx.tables.application_of.entries.val.length units.val.length MM)^[instBound w]
          (walkQ W0 heap0 ps0 T0 gw0 out0)) W0 heap0 ps0 T0 gw0 out0 r ⦄ := by
  set NE := W0.ctx.tables.application_of.entries.val.length with hNE
  set NU := units.val.length with hNU
  set F := walkF g NE NU MM with hFdef
  set Q0 := walkQ W0 heap0 ps0 T0 gw0 out0 with hQ0
  set N := instBound w with hNdef
  have hF : Grows F := grows_walkF hg NE NU MM
  have hXg := grows_gcF hg NE NU MM
  have hC : Grows (childF g) := grows_iterate (grows_stepF hg) 7
  unfold eval.query.world.World.global_walk_loop
  apply loop.spec_decr_nat (measure := fun s => N - s.2.2.2.2.val)
    (inv := fun s => ∃ W heap gw out k ps T, s = (W, heap, gw, out, k) ∧
      TourInv nodes w wid G leads.val units.val W0 heap0 ps0 T0 gw0 out0 W heap ps T gw out k.val ∧
      walkQ W heap ps T gw out ≤ F^[k.val] Q0)
  · rintro s ⟨W, heap, gw, out, k, ps, T, rfl, hinv, hQ⟩
    obtain ⟨hkl, ⟨he, hw, hcs, hctx, hKR, hps, hT, hG, hrep⟩, hix, hmd, hip, hep, hpl, hek, hins,
      hspl, hnew, hown, Ls, hLs, hst, hwk⟩ := hinv
    have hNl : gw.insts.val.length ≤ N := insts_length_le E hw (instIndex_nodup hix)
      (fun i hi => by obtain ⟨J, a, b, -⟩ := hins i hi; exact ⟨J, a, b⟩)
    have hcl : gw.insts.val.length ≤ heap.cells.val.length := insts_le_cells hix
      (fun i hi => by obtain ⟨J, a, -⟩ := hins i hi; exact ⟨J, a⟩)
    have hBF : F^[N] Q0 + 5 ≤ Usize.max := hroom
    unfold eval.query.world.World.global_walk_loop.body
    by_cases hlt : k < alloc.vec.Vec.len gw.insts
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < gw.insts.val.length := by simpa using hlt
      have hFQ : F (walkQ W heap ps T gw out) ≤ F^[N] Q0 := by
        refine (hF.1 hQ).trans ?_
        rw [← Function.iterate_succ_apply' F]
        exact iterate_le_iterate hF (by omega) _
      have hQle : walkQ W heap ps T gw out ≤ F (walkQ W heap ps T gw out) := hF.2 _
      have hloadQ : load W heap ps ≤ walkQ W heap ps T gw out := by unfold walkQ wq; omega
      have hcellQ : heap.cells.val.length ≤ walkQ W heap ps T gw out := by
        unfold walkQ wq load; omega
      step with alloc.vec.Vec.index_usize_spec gw.insts k hlt' as ⟨i1, hi1⟩
      have hi1m : i1 ∈ gw.insts.val := by rw [hi1]; exact List.getElem_mem _
      have hi1g : gw.insts.val[k.val]? = some i1 := by rw [hi1]; exact List.getElem?_eq_getElem hlt'
      obtain ⟨I, hIr, hWI, hRF⟩ := hins i1 hi1m
      obtain ⟨D, hD⟩ := walkInst_def E hdefs hWI
      have hNM : D.members.length ≤ MM := hMM _ _ hD
      step with gv_instance_path hIr as ⟨path, hpath⟩
      step with idSet_new_spec as ⟨mine, hmine⟩
      have hcW : WCtx nodes W.ctx w := by rw [hctx]; exact hc
      have hsiteW : SiteSpec nodes W.ctx w := by rw [hctx]; exact hsite
      have hreqW : RequestRep heap W.ctx.request w.ctx.req := by
        rw [hctx]; exact gv_requestRep_ext he hreq
      have hNEW : W.ctx.tables.application_of.entries.val.length = NE := by rw [hctx]
      set X := gcF g NE NU MM (walkQ W heap ps T gw out) with hXdef
      have hgX : gcF g NE NU D.members.length (load W heap ps) ≤ X :=
        (gcF_le_M hg hNM NE NU _).trans (hXg.1 hloadQ)
      have hwC : (NE + D.members.length) * gcF g NE NU D.members.length (load W heap ps) ≤
          walkC g NE NU MM (walkQ W heap ps T gw out) :=
        Nat.mul_le_mul (by omega) hgX
      have hFX : (childF g)^[walkC g NE NU MM (walkQ W heap ps T gw out)] X + walkQ W heap ps T gw out +
          4 * walkC g NE NU MM (walkQ W heap ps T gw out) + 5 * X ≤ F (walkQ W heap ps T gw out) :=
        le_refl _
      refine spec_bind (global_children_spec E hg hK hn hcW hsiteW hreqW hw hrep hIr hD
        (hnl _ _ hD) units huo leads (fun n l' f args h => hll _ n l' f args h)
        (fun n h => hal _ n h) ⟨[], hmine, by simp⟩ ?_) ?_
      · rw [hNEW]
        have h1 : (NE + D.members.length + 4) * gcF g NE NU D.members.length (load W heap ps) ≤
            walkC g NE NU MM (walkQ W heap ps T gw out) + 4 * X := by
          have := Nat.mul_le_mul_left 4 hgX
          rw [Nat.add_mul]
          omega
        have h2 : walkC g NE NU MM (walkQ W heap ps T gw out) + 4 * X ≤
            F (walkQ W heap ps T gw out) := by
          rw [hFdef]; unfold walkF; rw [← hXdef]; omega
        exact (Nat.add_le_add_right (h1.trans (h2.trans hFQ)) 5).trans hBF
      rintro ⟨r, W1, heap1, mine1⟩ ⟨ps1, hS1, hl1, hcs1, hok1, herr1⟩
      dsimp only at hS1 hl1 hcs1 hok1 herr1
      rw [hNEW] at hl1
      have hl1X : load W1 heap1 ps1 ≤ X := hl1.trans hgX
      have hst1 : TourState nodes w wid G W0 heap0 ps0 T0 W1 heap1 ps1 T :=
        ⟨heapExtends_trans he hS1.ext, hS1.wf, hcs1 hcs, hS1.ctx.trans hctx,
          keepsR_trans hKR hS1.keeps, hps.trans hS1.pre, hT, hG, hS1.rep⟩
      cases r with
      | Err e =>
        simp only [uncurry_apply_pair]
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨ps1, T, hst1, ?_, ?_⟩
        · have h1 : wq W1 heap1 ps1 T ≤ X + walkQ W heap ps T gw out := by
            have : wq W1 heap1 ps1 T = load W1 heap1 ps1 + T.length + W.reached.entries.val.length := by
              unfold wq; rw [hS1.reached]
            have h2 : T.length + W.reached.entries.val.length ≤ walkQ W heap ps T gw out := by
              unfold walkQ wq; omega
            omega
          have h2 : X + walkQ W heap ps T gw out ≤ F (walkQ W heap ps T gw out) := by
            rw [hFdef]; unfold walkF; rw [← hXdef]; omega
          exact h1.trans (h2.trans hFQ)
        · rcases herr1 e rfl with ⟨σ, hσ, ⟨n, hal', hap⟩, hun⟩ | ⟨σ, hσ, ⟨mm, hmm, hrd⟩, hun⟩
          · exact ⟨σ, hσ, globalDem_of_app E hok hall hu hne hleads hWI hal' hap, hun⟩
          · exact ⟨σ, hσ, globalDem_of_row E hok hall hu hne hleads hWI hD hmm hrd, hun⟩
      | Ok chs =>
        simp only [uncurry_apply_pair]
        rw [branch_ok', bind_ok]
        obtain ⟨hlen, hra, hrf, hgch, happc, hrowc, hrowc2, hmok, hmh⟩ := hok1 chs rfl
        rw [hNEW] at hlen
        have hcC : chs.val.length ≤ walkC g NE NU MM (walkQ W heap ps T gw out) := hlen.trans hwC
        have hFQ' : (childF g)^[walkC g NE NU MM (walkQ W heap ps T gw out)] X +
            walkQ W heap ps T gw out + 4 * walkC g NE NU MM (walkQ W heap ps T gw out) ≤
            F (walkQ W heap ps T gw out) := by
          rw [hFdef]; unfold walkF; rw [← hXdef]; omega
        have hY : (childF g)^[chs.val.length] (load W1 heap1 ps1) ≤
            (childF g)^[walkC g NE NU MM (walkQ W heap ps T gw out)] X :=
          ((grows_iterate hC _).1 hl1X).trans (iterate_le_iterate hC hcC X)
        have hQC : walkQ W heap ps T gw out + walkC g NE NU MM (walkQ W heap ps T gw out) + 5 ≤
            Usize.max := by omega
        have hYm : (childF g)^[chs.val.length] (load W1 heap1 ps1) + 5 ≤ Usize.max := by omega
        have hrQ : W.reached.entries.val.length + T.length + gw.steps.val.length +
            out.edges.val.length + load W heap ps = walkQ W heap ps T gw out := by
          unfold walkQ wq; omega
        have hownlt : gw.own.val.length < Usize.max := by omega
        obtain ⟨v, hv, hvv⟩ := vpush_ok gw.own mine1 hownlt
        dsimp only
        rw [hv, bind_ok]
        have he1 : HeapExtends heap heap1 := hS1.ext
        have hctx1 : W1.ctx = W0.ctx := hS1.ctx.trans hctx
        have hch : ∀ (c : Nat) ch, (alloc.vec.Vec.deref chs).val[c]? = some ch →
            ChildIn nodes w d l I.path heap1 W1 ch := by
          intro c ch hc'
          have hy : ch ∈ chs.val := List.mem_of_getElem? (by simpa [alloc.vec.Vec.deref] using hc')
          obtain ⟨⟨rs0, hpar⟩, hsit⟩ := hWI
          exact childIn_of_gchild E hok hall hu hne hleads hpar hsit hD hS1.rep.finCanon
            (hgch ch hy) (hra ch hy) (hrf ch hy)
        have hcl' : (alloc.vec.Vec.deref chs).val.length = chs.val.length := by
          simp [alloc.vec.Vec.deref]
        refine spec_bind (global_steps_spec hn E hg hK (G := G) (d := d) (l := l)
          (by rw [hctx1]; exact hwalk)
          (by rw [hctx1]; exact gv_requestRep_ext (heapExtends_trans he he1) hreq)
          (by rw [hctx1]; exact hsite) hS1.wf (hcs1 hcs) hS1.rep hG hGM hGc hReach
          (gv_pathRep_ext he1 hpath) (alloc.vec.Vec.deref chs) hch hRF { gw with own := v } out
          hix hmd (by rw [hcl']; omega) (by rw [hcl', hS1.reached]; omega) (by rw [hcl']; omega)
          (by show gw.insts.val.length + _ + 2 ≤ _; rw [hcl']; omega)
          (by show gw.steps.val.length + _ + 2 ≤ _; rw [hcl']; omega)
          (by rw [hcl']; omega)) ?_
        rintro ⟨r1, W2, heap2, gw2, out2⟩ hgi
        obtain ⟨he2, hw2, hcs2, hctx2, hK2, hR2, ps2, T2, hps2, hT2, hTl2, hG2, hrep2, hl2, hown2,
          hpl2, hix2, hmd2, hip2, hil2, hep2, hel2, hek2, news, hst2, hnl2, hnews2, hnew2, hfin2⟩ := hgi
        dsimp only at he2 hw2 hcs2 hctx2 hK2 hR2 hrep2 hl2 hown2 hpl2 hix2 hmd2 hip2 hil2 hep2 hel2 hst2 hnews2 hnew2 hfin2
        rw [hcl'] at hR2 hTl2 hl2 hil2 hel2 hnl2
        have he12 : HeapExtends heap heap2 := heapExtends_trans he1 he2
        have hstate2 : TourState nodes w wid G W0 heap0 ps0 T0 W2 heap2 ps2 T2 :=
          ⟨heapExtends_trans he he12, hw2, hcs2, hctx2.trans hctx1,
            keepsR_trans (keepsR_trans hKR hS1.keeps) hK2, (hps.trans hS1.pre).trans hps2,
            hT.trans hT2, hG2, hrep2⟩
        have hwq2 : wq W2 heap2 ps2 T2 + 2 * chs.val.length ≤ F (walkQ W heap ps T gw out) := by
          have : wq W2 heap2 ps2 T2 = load W2 heap2 ps2 + T2.length + W2.reached.entries.val.length :=
            rfl
          rw [hS1.reached] at hR2
          omega
        cases r1 with
        | Err e =>
          simp only [uncurry_apply_pair]
          rw [branch_err', bind_ok]
          simp only [from_residual_err', bind_ok, spec_ok, TourPost]
          exact ⟨ps2, T2, hstate2, by omega, hfin2⟩
        | Ok u =>
          simp only [uncurry_apply_pair]
          rw [branch_ok', bind_ok]
          have hk1 : k.val + (1#usize).val ≤ Usize.max := by simp; omega
          obtain ⟨k1, hk1e, hk1v⟩ := usize_add_ok hk1
          rw [hk1e, bind_ok, spec_ok]
          have hk1' : k1.val = k.val + 1 := by simpa using hk1v
          have hnewsl : news.length = chs.val.length := by rw [hfin2, hcl']
          have hipl := hip2.length_le
          refine ⟨⟨W2, heap2, gw2, out2, k1, ps2, T2, rfl, ⟨by omega, hstate2, hix2, hmd2,
            hip.trans hip2, hep.trans hep2, hpl2.trans hpl, ?_, ?_, ?_, ?_, ?_, Ls ++ [news],
            by simp [hLs, hk1'], by rw [hst2, hst]; simp, ?_⟩, ?_⟩, ?_⟩
          · -- every new edge has the keys `EdgesOk` asks
            intro e hem
            rcases hek2 e hem with hem | hem
            · exact (hek e hem).imp_right fun hx =>
                ⟨edgeKeyOk_ext he12 hT2 hx.1, edgeRoot_ext he12 hT2 hx.2⟩
            · exact Or.inr hem
          · -- every instance is one of the walks, its roots first
            intro i hi
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hi
            by_cases hjl : j < gw.insts.val.length
            · obtain ⟨uu, hu'⟩ := hip2
              have hj' := hj
              rw [← hu', List.getElem?_append_left hjl] at hj'
              obtain ⟨J, hJ, hJw, hJr⟩ := hins i (List.mem_of_getElem? hj')
              exact ⟨J, gv_instanceRep_ext he12 hJ, hJw, rootsFirst_prefix hT2 hJr⟩
            · obtain ⟨st, hstm, hstj⟩ := hnew2 j i hj (by omega)
              obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.mp hstm
              obtain ⟨ch, hchc, hso⟩ := hnews2 c' st hc'
              obtain ⟨-, I', xs, hI', -, ⟨T0', ci', e', hT0', hco, hci', -⟩, -⟩ := hso
              rw [hstj, hj] at hci'
              cases hci'
              obtain ⟨I'', rs, xs', hI'', hai, hsI, hstep, -, -, -⟩ := hch c' ch hchc
              have hII : I'' = I' := Lists.instanceFun (gv_instanceRep_ext he2 hI'') I' hI'
              subst hII
              exact childOut_canon E hT0' (hGM T2 hG2) (rootsFirst_prefix hT2 hRF) hai hsI hstep hco
          · -- the edges spell the innermost root of every instance
            intro i hi
            obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hi
            by_cases hjl : j < gw.insts.val.length
            · obtain ⟨uu, hu'⟩ := hip2
              have hj' := hj
              rw [← hu', List.getElem?_append_left hjl] at hj'
              obtain ⟨J, F, C, hJ, hFi, hFc, hsp⟩ := hspl i (List.mem_of_getElem? hj')
              exact ⟨J, F, C, gv_instanceRep_ext he12 hJ, hFi, hFc,
                spellsH_mono he12 (fun e he => hep2.subset he) hsp⟩
            · obtain ⟨st, hstm, hstj⟩ := hnew2 j i hj (by omega)
              obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.mp hstm
              obtain ⟨ch, hchc, hso⟩ := hnews2 c' st hc'
              obtain ⟨-, I', xs, hI', -, ⟨T0', ci', e', hT0', hco, hci', hed⟩, -⟩ := hso
              rw [hstj, hj] at hci'
              cases hci'
              obtain ⟨I'', rs, xs', hI'', hai, hsI, hstep, -, -, -⟩ := hch c' ch hchc
              have hII : I'' = I' := Lists.instanceFun (gv_instanceRep_ext he2 hI'') I' hI'
              subst hII
              obtain ⟨J0, F, C, hJ0, hFi, hFc, hsp⟩ := hspl i1 hi1m
              have hJI : J0 = I := Lists.instanceFun hJ0 I hIr
              subst hJI
              exact childOut_spelled hT0' (hGM T2 hG2) hFi hFc
                (spellsH_mono he12 (fun e he => hep2.subset he) hsp) hstep hco hed
          · -- every instance added is the target of a step
            intro j hj0 hj
            by_cases hjl : j < gw.insts.val.length
            · obtain ⟨st, hstm, hstj⟩ := hnew j hj0 hjl
              exact ⟨st, by rw [hst2]; exact List.mem_append_left _ hstm, hstj⟩
            · obtain ⟨ci, hci⟩ : ∃ ci, gw2.insts.val[j]? = some ci :=
                ⟨_, List.getElem?_eq_getElem hj⟩
              obtain ⟨st, hstm, hstj⟩ := hnew2 j ci hci (by omega)
              exact ⟨st, by rw [hst2]; exact List.mem_append_right _ hstm, hstj⟩
          · rw [hown2, hvv]; simp [hown, hk1']
          · -- what the walk recorded
            intro j mine' news' hjm hjn
            rw [hown2, hvv] at hjm
            by_cases hjk : j.val < k.val
            · rw [List.getElem?_append_left (by omega)] at hjm
              rw [List.getElem?_append_left (by omega)] at hjn
              exact walked_mono he12 (hS1.pre.trans hps2) hT2 hip2 hep2 (hwk j mine' news' hjm hjn)
            · have hjk' : j.val = k.val := by
                have := (List.getElem?_eq_some_iff.mp hjm).1
                simp at this
                omega
              rw [List.getElem?_append_right (by omega), hjk', hown] at hjm
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hjm
              subst hjm
              rw [List.getElem?_append_right (by omega), hjk', hLs] at hjn
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hjn
              subst hjn
              have hjk'' : j = k := UScalar.eq_of_val_eq hjk'
              subst hjk''
              refine ⟨i1, I, D, W1, heap1, ps1, chs.val, getElem?_of_prefix hip2 hi1g,
                gv_instanceRep_ext he12 hIr, hWI, hD, he2, hps2, hmok,
                fun ρ => (hmh ρ).trans (or_iff_right (not_holds_nil hmine ρ)),
                ⟨hra, hrf, hgch, by rw [hS1.ctx]; exact happc, hrowc, hrowc2⟩,
                ⟨T, hT2, canonFacts_of_rep hS1.rep, by rw [hS1.ctx]; exact hcW⟩, hnewsl, ?_⟩
              intro c st hc
              obtain ⟨ch, hch1, hso⟩ := hnews2 c st hc
              exact ⟨ch, by simpa [alloc.vec.Vec.deref] using hch1, hso⟩
          · -- the size of the walk
            have hQ2 : walkQ W2 heap2 ps2 T2 gw2 out2 ≤ F (walkQ W heap ps T gw out) := by
              have : walkQ W2 heap2 ps2 T2 gw2 out2 =
                  wq W2 heap2 ps2 T2 + gw2.steps.val.length + out2.edges.val.length := rfl
              have hs2 : gw2.steps.val.length = gw.steps.val.length + chs.val.length := by
                rw [hst2]; simp [hnewsl]
              have hwqe : wq W2 heap2 ps2 T2 =
                  load W2 heap2 ps2 + T2.length + W2.reached.entries.val.length := rfl
              rw [hS1.reached] at hR2
              omega
            refine hQ2.trans ((hF.1 hQ).trans ?_)
            rw [hk1', ← Function.iterate_succ_apply' F]
          · show N - k1.val < N - k.val
            omega
    · simp only [hlt, ↓reduceIte, spec_ok, TourPost]
      have hke : k.val = gw.insts.val.length := by
        have : ¬ k.val < gw.insts.val.length := by simpa using hlt
        omega
      refine ⟨ps, T, ⟨by omega, ⟨he, hw, hcs, hctx, hKR, hps, hT, hG, hrep⟩, hix, hmd, hip, hep,
        hpl, hek, hins, hspl, hnew, by omega, Ls, by omega, hst, ?_⟩, ?_⟩
      · exact hwk
      · exact hQ.trans (iterate_le_iterate hF (by omega) _)
  · exact ⟨W, heap, gw, out, k, ps, T, rfl, hinv, hQ⟩

/-- **`World::global_walk`** from its start (`TourInv` after no instance): `TourPost`. -/
theorem global_walk_spec {nodes : List ir.program.Node} (hn : WfExprs nodes) {w : World}
    {A : Annotations} {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat}
    (hg : Grows g) (hK : KidsSpec nodes g) {G : List Key → Prop}
    {d l : Nat} {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place}
    {T0 : List Key} (hc : WCtx nodes W0.ctx w) (hwalk : WalkSpec nodes W0.ctx w wid g)
    (hreq : RequestRep heap0 W0.ctx.request w.ctx.req) (hsite : SiteSpec nodes W0.ctx w)
    (hGM : ∀ T', G T' → GoodMet w T')
    (hGc : ∀ T' R, G T' → GlobalRootAt w d l T' R → G (ins w T' R))
    (hReach : wid = true → WorldCheck w A (Reach w))
    {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    (units : Slice (Usize × Usize × Usize))
    (hu : units.val.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (hne : units.val ≠ []) (huo : ∀ sd, UnitsOk nodes sd units.val) (leads : Slice Bool)
    (hleads : ∀ x b, leads.val[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units.val) x))
    (hlen : leads.val.length = w.ctx.prog.definitions.length)
    (gw0 : eval.query.world.GlobalWalk) (out0 : eval.query.world.Globals)
    (hroom : (walkF g W0.ctx.tables.application_of.entries.val.length units.val.length
      (memMax w.ctx.prog))^[instBound w] (walkQ W0 heap0 ps0 T0 gw0 out0) + 5 ≤ Usize.max)
    (hinv : TourInv nodes w wid G leads.val units.val W0 heap0 ps0 T0 gw0 out0 W0 heap0 ps0 T0 gw0
      out0 0) :
    eval.query.world.World.global_walk W0 heap0 units leads gw0 out0 ⦃ r =>
      TourPost nodes w wid G d l leads.val units.val
        ((walkF g W0.ctx.tables.application_of.entries.val.length units.val.length
          (memMax w.ctx.prog))^[instBound w] (walkQ W0 heap0 ps0 T0 gw0 out0)) W0 heap0 ps0 T0 gw0
          out0 r ⦄ := by
  unfold eval.query.world.World.global_walk
  have hsh : Shaped w.ctx.prog w.ctx.ann := E.ann ▸ E.shaped
  have hsc : Scoped w.ctx.prog w.ctx.ann := E.ann ▸ E.scope
  have htyped : WellTyped w.ctx.prog w.ctx.ann := E.ann ▸ E.typed
  have hll : ∀ d' n l' f args, w.ctx.evidence.application d' n = some (l', .apply f n args) →
      f < leads.val.length := fun _ _ _ _ _ h => hlen ▸ app_target_lt hsh hsc h
  have hal : ∀ d' n, AppliesLead w leads.val d' n → n < nameLimit := by
    rintro d' n ⟨l', f, args, h, -⟩
    exact app_name_lt hsh hc.repr h
  exact global_walk_loop_spec hn E hg hK hc hwalk hreq hsite hGM hGc hReach hok hall units hu
    hne huo leads hleads hll hal (fun _ _ h => site_def_w E htyped h)
    (fun _ _ hD => label_lt_of_repr hc.repr hD) (fun _ _ hD => members_le_memMax _ hD) gw0 out0
    hroom W0 heap0 ps0 T0 gw0 out0 0#usize hinv (by simp)

end Lemma.Link.QueryWorld
