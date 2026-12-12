module
public import Proofs.Query.GlobalTrace
public import Proofs.Query.RoomLedgerWalkGlobBound
public import Proofs.Query.RustWorldGlobalTour

/-! The room of the walks, route B, layer 5 (rw-run-4, jobs 1 and 2): **`World::global_walk` in the
ledger** (`global_walk_L`, the port of `global_walk_spec`).

The invariant (`TourInvL`) is `TourInv` with the world ledger for the bound of the size, and two
counts: the steps of each walked instance at most its children (`stepCost` of its definition), and
the edges at most the steps. The instances are distinct canonical instances of the walks with their
roots first, so at most `Ins`, and their steps at most `Gst` (`walk_cost_le_Gst`): the room of every
push of the walk. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomUnit Lemma.Ir.Hnf Lemma.Link.RoomLedger Lemma.Ir.Room
  Lemma.Link.RoomCount

/-! ## Sums -/

/-- A list of numbers each at most `b` of the element at its position is at most the sum. -/
theorem sum_le_map {β : Type} (ns : List Nat) (xs : List β) (b : β → Nat)
    (hl : ns.length ≤ xs.length)
    (h : ∀ (j x : Nat) (y : β), ns[j]? = some x → xs[j]? = some y → x ≤ b y) :
    ns.sum ≤ (xs.map b).sum := by
  induction ns generalizing xs with
  | nil => simp
  | cons a ns ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.sum_cons, List.map_cons]
      have h0 := h 0 a x rfl rfl
      have h1 := ih xs (by simp at hl; omega) (fun j x' y hx hy => h (j + 1) x' y hx hy)
      omega

/-- **The instances of a walk**: the cells of distinct instances of the walks with their roots
first; their steps within `Gst` and their number within `Ins`. -/
theorem walk_insts_room {nodes : List ir.program.Node} {w : World} {A' : Annotations} {L : Limits}
    (E : Demand.Env w A' L) {r : Key → Option ReqVal}
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v) (hrr : ReqRowsIn r L.rows)
    {heap : eval.heap.Heap} (hw : WfHeap nodes heap) {T : List Key}
    (hGM : GoodMet w T) {insts : List Usize} (hnd : insts.Nodup)
    (h : ∀ i ∈ insts, ∃ J, InstanceRep nodes heap i.val J ∧ WalkInst w J ∧ RootsFirst w T J.path) :
    ∃ f : Usize → Instance, (∀ i ∈ insts, InstanceRep nodes heap i.val (f i)) ∧
      ((insts.map f).map fun J => stepCost w.ctx.prog A' L.rows J.definition).sum ≤
        Gst w.ctx.prog A' L.rows ∧ insts.length ≤ Ins w.ctx.prog A' L.rows := by
  have h' : ∀ i : Usize, ∃ J : Instance, i ∈ insts →
      InstanceRep nodes heap i.val J ∧ WalkInst w J ∧ RootsFirst w T J.path :=
    fun i => by
      by_cases hi : i ∈ insts
      · obtain ⟨J, hJ⟩ := h i hi
        exact ⟨J, fun _ => hJ⟩
      · exact ⟨.mk 0 [] [], fun h => absurd h hi⟩
  choose f hf using h'
  have hnd' : (insts.map f).Nodup := by
    refine hnd.map_on fun a ha b hb hab => ?_
    have h1 := (hf a ha).1
    have h2 := (hf b hb).1
    rw [hab] at h1
    exact UScalar.eq_of_val_eq (hw.2.2.2.2.2.1 _ _ _ h1 h2)
  have hJs : ∀ J ∈ insts.map f, WalkInst w J ∧ RootsFirst w T J.path := by
    intro J hJ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hJ
    exact (hf i hi).2
  refine ⟨f, fun i hi => (hf i hi).1, walk_cost_le_Gst E hrq hrr hGM _ hnd' hJs, ?_⟩
  have := walk_insts_le_Ins E hrq hrr hGM _ hnd' hJs
  simpa using this

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap}

/-- The state of a world along the walk in the ledger, from the world `W0`: the heap extends, the
world keeps its ledger with the roots met grown within `G`. -/
def TourStateL (d l : Nat) (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (G : List Key → Prop)
    (units : List (Usize × Usize × Usize)) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key) : Prop :=
  HeapExtends heap0 heap ∧ WfHeap nodes heap ∧ CellsSmall heap ∧ W.ctx = W0.ctx ∧ KeepsF W0 W ∧
    CanonChanges (indices W0) (indices W) ∧
    ps0 <+: ps ∧ T0 <+: T ∧ WalkAlloc w d l units T ps0 ps ∧ G T ∧ ∃ ob, WorldLedger nodes P A N U heapB heap W w wid ps T rs ob ps.toFinset

/-- **The invariant of `global_walk` in the ledger after `k` instances** (`TourInv` with
`TourStateL`): and the steps of each walked instance at most `stepCost` of its definition, the edges
added at most the steps added. -/
def TourInvL (d l : Nat) (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (G : List Key → Prop)
    (A' : Annotations) (Nr : Nat) (leads : List Bool) (units : List (Usize × Usize × Usize))
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (gw0 : eval.query.world.GlobalWalk) (out0 : eval.query.world.Globals)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (gw : eval.query.world.GlobalWalk) (out : eval.query.world.Globals) (k : Nat) : Prop :=
  k ≤ gw.insts.val.length ∧ TourStateL d l nodes P A N U heapB w wid rs G units W0 heap0 ps0 T0 W heap ps T ∧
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
    out.edges.val.length + gw0.steps.val.length ≤ out0.edges.val.length + gw.steps.val.length ∧
    ∃ Ls : List (List (Usize × Usize × eval.query.table.IdSet)), Ls.length = k ∧
      gw.steps.val = gw0.steps.val ++ Ls.flatten ∧
      (∀ (j : Nat) news, Ls[j]? = some news → ∃ i J, gw.insts.val[j]? = some i ∧
        InstanceRep nodes heap i.val J ∧ news.length ≤ stepCost w.ctx.prog A' Nr J.definition) ∧
      ∀ (j : Usize) mine news, gw.own.val[j.val]? = some mine → Ls[j.val]? = some news →
        Walked nodes w leads units T heap ps gw.insts.val out.edges.val j mine news

/-- The branch that suspended the translated tour, at the table returned to its caller. -/
inductive GlobalWalkNeed (w : World) (d l : Nat) (T : List Key) (σ : Place) : Prop where
  | classRoot {R : Key} (root : GlobalRootAt w d l T R) (operand : WalkDem w (ToRoot R) σ)
  | application {I : Instance} {n : Nat} (caller : WalkInst w I) (roots : RootsFirst w T I.path)
      (operand : AppPlace w I n σ) (demand : GlobalDem w d l σ)
  | row {I : Instance} {label : Nat} (caller : WalkInst w I) (roots : RootsFirst w T I.path)
      (operand : RowDem w I label σ) (demand : GlobalDem w d l σ)

theorem GlobalWalkNeed.demand {w d l T σ} (need : GlobalWalkNeed w d l T σ) : GlobalDem w d l σ := by
  cases need with
  | classRoot root operand => exact globalDem_toRoot root operand
  | application _ _ _ dem | row _ _ _ dem => exact dem

/-- What `global_walk` gives in the ledger: on `Ok` the invariant with every instance walked; on
`Err` a place of `GlobalDem`, not finished. -/
def TourPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (rs : Runs) (G : List Key → Prop)
    (A' : Annotations) (Nr : Nat) (d l : Nat) (leads : List Bool)
    (units : List (Usize × Usize × Usize))
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (gw0 : eval.query.world.GlobalWalk) (out0 : eval.query.world.Globals)
    (r : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap ×
      eval.query.world.GlobalWalk × eval.query.world.Globals) : Prop :=
  match r.1 with
  | .Ok _ => ∃ ps T, TourInvL d l nodes P A N U heapB w wid rs G A' Nr leads units W0 heap0 ps0 T0 gw0
      out0 r.2.1 r.2.2.1 ps T r.2.2.2.1 r.2.2.2.2 r.2.2.2.1.insts.val.length
  | .Err q => ∃ ps T, TourStateL d l nodes P A N U heapB w wid rs G units W0 heap0 ps0 T0 r.2.1 r.2.2.1 ps T ∧
      ∃ σ, PlaceRep nodes r.2.2.1 q σ ∧ GlobalWalkNeed w d l T σ ∧ Unfin r.2.1 ps σ

/-- **What the ledger needs of a global walk** under the tables `G`: every canonical instance it may
walk (an instance of the walks with its roots first) covered (`GlobInstCover`, `ZCover`) with its
children (`ChildrenCover`). -/
def WalkGCover (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (w : World) (d l : Nat) (G : List Key → Prop)
    (units : List (Usize × Usize × Usize)) (old : List Place) : Prop :=
  (∀ t, G t → GlobalFunds P A N w units t old) ∧
  ∀ T' I, G T' → WalkInst w I → RootsFirst w T' I.path →
    (∀ s : Finset Place, (∀ p, GlobPlace w units I p → (GlobalDem w d l p ∨ GlobalRead w d l p) → p ∈ s) →
      GlobInstCoverAt {U with places := s} T' w units I (fun π => GlobalDem w d l π ∨ GlobalRead w d l π)) ∧
    ZCover U T' I.path ∧ ChildrenCover P A N U w d l G I.path

/-- The steps of the walked instances and the children of the next are within the cost of all the
instances (`sum_le_map`). -/
theorem steps_room {nodes : List ir.program.Node} {heap : eval.heap.Heap} {insts : List Usize}
    {f : Usize → Instance} (hf : ∀ i ∈ insts, InstanceRep nodes heap i.val (f i)) (cost : Nat → Nat)
    {Ls : List (List (Usize × Usize × eval.query.table.IdSet))} {k : Nat} (hk : Ls.length = k)
    (hb : ∀ (j : Nat) news, Ls[j]? = some news → ∃ i J, insts[j]? = some i ∧
      InstanceRep nodes heap i.val J ∧ news.length ≤ cost J.definition)
    {i1 : Usize} {I : Instance} (hi1 : insts[k]? = some i1) (hI : InstanceRep nodes heap i1.val I) :
    Ls.flatten.length + cost I.definition ≤ (insts.map fun i => cost (f i).definition).sum := by
  have hkl : k < insts.length := (List.getElem?_eq_some_iff.mp hi1).1
  have h := sum_le_map (Ls.map List.length ++ [cost I.definition]) insts
    (fun i => cost (f i).definition) (by simp; omega) (fun j x y hx hy => by
      by_cases hj : j < Ls.length
      · rw [List.getElem?_append_left (by simpa using hj)] at hx
        simp only [List.getElem?_map] at hx
        obtain ⟨news, hn, rfl⟩ := Option.map_eq_some_iff.mp hx
        obtain ⟨i, J, hi, hJ, hle⟩ := hb j news hn
        rw [hi] at hy
        have e := Option.some.inj hy
        subst e
        have hm : i ∈ insts := List.mem_of_getElem? hi
        rw [Lists.instanceFun (hf i hm) J hJ]
        exact hle
      · rw [List.getElem?_append_right (by simpa using hj), List.length_map] at hx
        have hj' : j - Ls.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp hx).1
          simp at this
          omega
        rw [hj'] at hx
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        have hjk : j = k := by omega
        rw [hjk, hi1] at hy
        have e := Option.some.inj hy
        subst e
        rw [Lists.instanceFun (hf i1 (List.mem_of_getElem? hi1)) I hI])
  simpa [List.length_flatten, List.sum_append] using h

/-- **The loop of `global_walk` in the ledger**: from a state of the invariant after `k` instances,
the walk ends (`TourPostL`). Its room is that of the counts: at most `Ins` instances, at most `Gst`
steps and edges. -/
theorem global_walk_loop_L (hn : WfExprs nodes) {w : World} {A' : Annotations} {L : Limits}
    (E : Demand.Env w A' L) (plan : P.queryRoom A N ≤ roomCap) {r : Key → Option ReqVal}
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v) (hrr : ReqRowsIn r L.rows) {wid : Bool}
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    {G : List Key → Prop} {rs : Runs} {d l : Nat}
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key}
    (hc : WCtx nodes W0.ctx w)
    (hreq : RequestRep heap0 W0.ctx.request w.ctx.req) (hsite : SiteSpec nodes W0.ctx w)
    (hGM : ∀ T', G T' → GoodMet w T')
    (hGc : ∀ T' R, G T' → GlobalRootAt w d l T' R → G (ins w T' R))
    (hReach : wid = true → WorldCheck w A' (Reach w))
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
    (hcov : WalkGCover P A N U w d l G units.val ps0)
    (gw0 : eval.query.world.GlobalWalk) (out0 : eval.query.world.Globals)
    (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max)
    (hents : W0.ctx.tables.application_of.entries.val.length < 2 ^ 60)
    (hroomW : Ins w.ctx.prog A' L.rows + Gst w.ctx.prog A' L.rows + 2 * S P A N +
      gw0.steps.val.length + out0.edges.val.length + 4 ≤ Usize.max)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (gw : eval.query.world.GlobalWalk) (out : eval.query.world.Globals) (k : Usize)
    (hinv : TourInvL d l nodes P A N U heapB w wid rs G A' L.rows leads.val units.val W0 heap0 ps0 T0
      gw0 out0 W heap ps T gw out k.val) :
    eval.query.world.World.global_walk_loop W heap units leads gw out k ⦃ res =>
      TourTrace (Ins w.ctx.prog A' L.rows)
        (Gst w.ctx.prog A' L.rows + gw0.steps.val.length + out0.edges.val.length)
        (Pid P A N) units leads (W,heap,gw,out,k) res ∧
      TourPostL nodes P A N U heapB w wid rs G A' L.rows d l leads.val units.val W0 heap0 ps0 T0 gw0
        out0 res ⦄ := by
  set Ni := Ins w.ctx.prog A' L.rows with hNi
  set Ng := Gst w.ctx.prog A' L.rows with hNg
  unfold eval.query.world.World.global_walk_loop
  apply Lemma.Machine.history (measure := fun s => Ni - s.2.2.2.2.val)
    (inv := fun s => ∃ W heap gw out k ps T, s = (W, heap, gw, out, k) ∧
      TourInvL d l nodes P A N U heapB w wid rs G A' L.rows leads.val units.val W0 heap0 ps0 T0 gw0
        out0 W heap ps T gw out k.val)
  · rintro s ⟨W, heap, gw, out, k, ps, T, rfl, hinv⟩
    obtain ⟨hkl, ⟨he, hw, hcs, hctx, hKF, changes, hps, hT, oldSlots, hG, ob, hl⟩, hix, hmd, hip, hep, hpl, hek, hins,
      hspl, hnew, hown, hecnt, Ls, hLs, hst, hLb, hwk⟩ := hinv
    obtain ⟨fI, hfI, hsumG, hNil⟩ := walk_insts_room E hrq hrr hw (hGM T hG)
      (instIndex_nodup hix) hins
    rw [List.map_map] at hsumG
    unfold eval.query.world.World.global_walk_loop.body
    by_cases hlt : k < alloc.vec.Vec.len gw.insts
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < gw.insts.val.length := by simpa using hlt
      step with alloc.vec.Vec.index_usize_spec gw.insts k hlt' as ⟨i1, hi1⟩
      have hi1m : i1 ∈ gw.insts.val := by rw [hi1]; exact List.getElem_mem _
      have hi1g : gw.insts.val[k.val]? = some i1 := by rw [hi1]; exact List.getElem?_eq_getElem hlt'
      obtain ⟨I, hIr, hWI, hRF⟩ := hins i1 hi1m
      obtain ⟨D, hD⟩ := walkInst_def E hdefs hWI
      obtain ⟨memberCover, hZi, hCCi⟩ := hcov.2 T I hG hWI hRF
      have hsr := steps_room hfI (stepCost w.ctx.prog A' L.rows) hLs hLb hi1g hIr
      have hsc : (gw.insts.val.map fun i => stepCost w.ctx.prog A' L.rows (fI i).definition).sum ≤
          Ng := hsumG
      have hstl : gw.steps.val.length = gw0.steps.val.length + Ls.flatten.length := by
        rw [hst]; simp
      have hcI : stepCost w.ctx.prog A' L.rows I.definition ≤ Ng := by omega
      have hcIe : stepCost w.ctx.prog A' L.rows I.definition = appsOf w.ctx.prog A' I.definition +
          rowLists w.ctx.prog I.definition * (L.rows + 1) := rfl
      step with (with_call (gv_instance_path hIr)) as ⟨path, pathCall, hpath⟩
      step with (with_call idSet_new_spec) as ⟨mine, fresh, hmine⟩
      have hcW : WCtx nodes W.ctx w := by rw [hctx]; exact hc
      have hsiteW : SiteSpec nodes W.ctx w := by rw [hctx]; exact hsite
      have hreqW : RequestRep heap W.ctx.request w.ctx.req := by
        rw [hctx]; exact gv_requestRep_ext he hreq
      obtain ⟨s,cap,inside,add,allowed⟩ := ((hcov.1 T hG).advance oldSlots).operands d l
      let B : WalkBudget := ⟨{U with places := s}, some U.places, some (GlobPlace w units.val I)⟩
      have funded : WalkState nodes P A N B heapB w wid T rs W heap ps :=
        ⟨⟨ob,hl.rep,{hl.ledger with places := inside},hl.mat,hl.fams⟩,
          fun _ slot => (globPlace_path slot.2).symm ▸ hRF⟩
      have hGCi := memberCover s (fun p slot => add p ⟨I,hWI,hRF,slot⟩)
      refine spec_bind (with_call (global_children_L (U := B) E plan h64 (fits_slots hf cap) hn hcW hsiteW hreqW hw hcs funded hIr hWI hD
        (hnl _ _ hD) units huo leads (fun n l' f' args h => hll _ n l' f' args h)
        (fun n h => hal _ n h) ⟨[], hmine, by simp⟩ hroom (by rw [hctx]; exact hents)
        (by omega)
        (fun sd hs => by
          obtain ⟨frame, paid⟩ := hGCi.1 sd hs fun π hπ => .inr
            (globalRead_of_own E hok hall hu hne hleads hWI hD (.inl ⟨sd, hs, hπ⟩))
          exact ⟨frame, fun π size => ⟨paid π size, .size hs size⟩⟩)
        (fun n hl label e found => by
          obtain ⟨frame, paid, key⟩ := hGCi.2.1 n (fun π hap => .inl
            (globalDem_of_app E hok hall hu hne hleads hWI hl hap)) label e found
          exact ⟨frame, ⟨paid, .app found⟩, key⟩)
        (fun mm hmm => by
          obtain ⟨key, members⟩ := hGCi.2.2 mm.label D mm hD
            (by obtain ⟨mi, -, hmi, hgo⟩ := hmm; exact member_of_memGo hmi hgo)
            (fun π hrow => .inl (globalDem_of_row E hok hall hu hne hleads hWI hD hmm hrow))
          refine ⟨key, fun D' m hd hm hr => ?_⟩
          obtain ⟨frame, paid⟩ := members D' m hd hm hr
          exact ⟨frame, paid, .rows hd hm hr⟩)
        hZi)) ?_
      rintro ⟨res, W1, heap1, mine1⟩ ⟨childrenCall,slotsUsed,parts,slotsCap, ps1, hS1, hok1, herr1⟩
      dsimp only at hS1 hok1 herr1
      obtain ⟨ob1,localLedger⟩ := hS1.wl.1
      have hl1 : WorldLedger nodes P A N U heapB heap1 W1 w wid ps1 T rs ob1 ps1.toFinset :=
        ⟨localLedger.rep,{localLedger.ledger with places := fun _ mem => List.mem_toFinset.mpr mem},
          localLedger.mat,localLedger.fams⟩
      have slots1 : WalkAlloc w d l units.val T ps0 ps1 := oldSlots.trans (List.prefix_refl _) (by
        intro π mem
        by_cases was : π ∈ ps
        · exact .inl was
        · have slot := (hS1.growth (fun τ p => (globPlace_path p).symm ▸ hRF) π mem).resolve_left was
          exact .inr ⟨⟨I,hWI,hRF,slot⟩,(allowed π (localLedger.ledger.places π mem)).resolve_left was⟩)
      have child := changes.trans (.reads ⟨P,A,N,plan,hS1.reads⟩)
      have hst1 : TourStateL d l nodes P A N U heapB w wid rs G units.val W0 heap0 ps0 T0 W1 heap1 ps1 T :=
        ⟨heapExtends_trans he hS1.stp.ext, hS1.stp.wf, hS1.small, hS1.stp.ctx.trans hctx,
          keepsF_trans hKF hS1.keepsF, child, hps.trans hS1.stp.pre, hT, slots1, hG, ob1, hl1⟩
      cases res with
      | Err e =>
        simp only [uncurry_apply_pair]
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨.inr ⟨i1,mine,.Err e,W1,heap1,mine1,hi1g,fresh,childrenCall,
            ⟨slotsUsed,stepCost w.ctx.prog A' L.rows I.definition,slotsCap,by omega,parts⟩,rfl,rfl⟩,
          ps1, T, hst1, ?_⟩
        rcases herr1 e rfl with ⟨σ, hσ, ⟨n, hal', hap⟩, hun⟩ | ⟨σ, hσ, ⟨mm, hmm, hrd⟩, hun⟩
        · exact ⟨σ, hσ, .application hWI hRF hap (globalDem_of_app E hok hall hu hne hleads hWI hal' hap), hun⟩
        · exact ⟨σ, hσ, .row hWI hRF hrd (globalDem_of_row E hok hall hu hne hleads hWI hD hmm hrd), hun⟩
      | Ok chs =>
        simp only [uncurry_apply_pair]
        rw [branch_ok', bind_ok]
        obtain ⟨hlen, hra, hrf, hgch, happc, hrowc, hrowc2, hmok, hmh⟩ := hok1 chs rfl
        have hchI : chs.val.length ≤ stepCost w.ctx.prog A' L.rows I.definition := by
          rw [hcIe]; exact hlen
        have hownlt : gw.own.val.length < Usize.max := by omega
        obtain ⟨v, hv, hvv⟩ := vpush_ok gw.own mine1 hownlt
        dsimp only
        rw [hv, bind_ok]
        have he1 : HeapExtends heap heap1 := hS1.stp.ext
        have hctx1 : W1.ctx = W0.ctx := hS1.stp.ctx.trans hctx
        have hch : ∀ (c : Nat) ch, (alloc.vec.Vec.deref chs).val[c]? = some ch →
            ChildIn nodes w d l I.path heap1 W1 ch := by
          intro c ch hc'
          have hy : ch ∈ chs.val := List.mem_of_getElem? (by simpa [alloc.vec.Vec.deref] using hc')
          obtain ⟨⟨rs0, hpar⟩, hsit⟩ := hWI
          exact childIn_of_gchild E hok hall hu hne hleads hpar hsit hD hS1.stp.rep.finCanon
            (hgch ch hy) (hra ch hy) (hrf ch hy)
        have hcl' : (alloc.vec.Vec.deref chs).val.length = chs.val.length := by
          simp [alloc.vec.Vec.deref]
        refine spec_bind (with_call (global_steps_L hn E plan h64 hf (G := G) (d := d) (l := l)
          (hS1.stp.ctx ▸ hcW)
          (by rw [hctx1]; exact gv_requestRep_ext (heapExtends_trans he he1) hreq)
          (by rw [hctx1]; exact hsite) hS1.stp.wf hS1.small hl1 hG hGM hGc hReach
          (gv_pathRep_ext he1 hpath) (alloc.vec.Vec.deref chs) hch hRF hCCi
          (fun t valid ext => ((hcov.1 t valid).advance
            (slots1.trans ext (fun _ mem => .inl mem))).child) { gw with own := v }
          out hix hmd hroom
          (by show gw.insts.val.length + _ + 2 ≤ _; rw [hcl']; omega)
          (by show gw.steps.val.length + _ + 2 ≤ _; rw [hcl']; omega)
          (by rw [hcl']; omega))) ?_
        rintro ⟨r1, W2, heap2, gw2, out2⟩ ⟨stepsCall,canonRun,hgi⟩
        obtain ⟨he2, hw2, hcs2, hctx2, hK2, classes, ps2, T2, ob2, hps2, hT2, slots2, hTl2, hG2, hl2, growIx, growMade, hown2, hpl2,
          hix2, hmd2, hip2, hil2, hep2, hel2, hek2, news, hst2, hnl2, built, hnews2, hnew2, hfin2⟩ := hgi
        dsimp only at he2 hw2 hcs2 hctx2 hK2 hl2 hown2 hpl2 hix2 hmd2 hip2 hil2 hep2 hel2 hst2 hnews2 hnew2 hfin2
        rw [hcl'] at hTl2 hil2 hel2 hnl2
        have he12 : HeapExtends heap heap2 := heapExtends_trans he1 he2
        have hstate2 : TourStateL d l nodes P A N U heapB w wid rs G units.val W0 heap0 ps0 T0 W2 heap2 ps2 T2 :=
          ⟨heapExtends_trans he he12, hw2, hcs2, hctx2.trans hctx1,
            keepsF_trans (keepsF_trans hKF hS1.keepsF) hK2, child.trans classes, (hps.trans hS1.stp.pre).trans hps2,
            hT.trans hT2, slots1.trans hT2 (fun π mem => (slots2 π mem).imp_right (fun h => ⟨h.1.ofEmpty,h.2⟩)),
            hG2, ob2, hl2⟩
        have batch : Batch Ni (Ng + gw0.steps.val.length + out0.edges.val.length)
            (Pid P A N) gw out gw2 out2 mine1 chs := by
          have bound := ((hcov.1 T hG).advance slots1).length hl1.rep.table.2.1
          have ownEq : gw2.own.val = gw.own.val ++ [mine1] := by rw [hown2]; exact hvv
          have len : gw2.steps.val.length = gw.steps.val.length + news.length := by
            rw [hst2,List.length_append]
          refine ⟨⟨ps1,bound,hmok,hra,news,hst2,hnl2,?_⟩,by omega,ownEq,
            by rw [ownEq,List.length_append]; simp; omega,hip2,by omega,by omega,hep2,hpl2,
            by omega,hix2,hmd2,growIx,growMade⟩
          intro st mem
          refine ⟨?_,built st mem⟩
          obtain ⟨j,hj⟩ := List.getElem?_of_mem mem
          obtain ⟨ch,-,-,I',xs,-,-,-,ys,rep,canon⟩ := hnews2 j st hj
          refine ⟨ys,rep,fun y hy => ?_⟩
          obtain ⟨x,-,id,atId,rfl⟩ := (canon y).mp hy
          obtain ⟨π,ks,-,-,slot,-⟩ := (canonFacts_of_rep hS1.stp.rep).1 x id atId
          exact (List.getElem?_eq_some_iff.mp slot).1
        cases r1 with
        | Err e =>
          simp only [uncurry_apply_pair]
          rw [branch_err', bind_ok]
          simp only [from_residual_err', bind_ok, spec_ok, TourPostL]
          obtain ⟨σ, rep, ⟨R, root, operand⟩, unfinished⟩ := hfin2
          exact ⟨.inr ⟨i1,mine,.Ok chs,W1,heap1,mine1,hi1g,fresh,childrenCall,
            ⟨slotsUsed,stepCost w.ctx.prog A' L.rows I.definition,slotsCap,by omega,parts⟩,
            path,v,.Err e,W2,heap2,pathCall,hv,stepsCall,canonRun,batch⟩,
            ps2, T2, hstate2, σ, rep, .classRoot root operand, unfinished⟩
        | Ok u =>
          simp only [uncurry_apply_pair]
          rw [branch_ok', bind_ok]
          have hk1 : k.val + (1#usize).val ≤ Usize.max := by simp; omega
          obtain ⟨k1, hk1e, hk1v⟩ := usize_add_ok hk1
          rw [hk1e, bind_ok, spec_ok]
          have hk1' : k1.val = k.val + 1 := by simpa using hk1v
          have hnewsl : news.length = chs.val.length := by rw [hfin2, hcl']
          have hipl := hip2.length_le
          have hstl2 : gw2.steps.val.length = gw.steps.val.length + chs.val.length := by
            rw [hst2]; simp [hnewsl]
          refine ⟨.inr ⟨i1,mine,.Ok chs,W1,heap1,mine1,hi1g,fresh,childrenCall,
            ⟨slotsUsed,stepCost w.ctx.prog A' L.rows I.definition,slotsCap,by omega,parts⟩,
            path,v,.Ok u,W2,heap2,pathCall,hv,stepsCall,canonRun,batch⟩,
            ⟨W2, heap2, gw2, out2, k1, ps2, T2, rfl, ⟨by omega, hstate2, hix2, hmd2,
            hip.trans hip2, hep.trans hep2, hpl2.trans hpl, ?_, ?_, ?_, ?_, ?_, by omega,
            Ls ++ [news], by simp [hLs, hk1'], by rw [hst2, hst]; simp, ?_, ?_⟩⟩, ?_⟩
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
              obtain ⟨I'', rs', xs', hI'', hai, hsI, hstep, -, -, -⟩ := hch c' ch hchc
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
              obtain ⟨I'', rs', xs', hI'', hai, hsI, hstep, -, -, -⟩ := hch c' ch hchc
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
          · -- the steps of each walked instance at most its children
            intro j news' hjn
            by_cases hjk : j < k.val
            · rw [List.getElem?_append_left (by omega)] at hjn
              obtain ⟨i, J, hi, hJ, hle⟩ := hLb j news' hjn
              exact ⟨i, J, getElem?_of_prefix hip2 hi, gv_instanceRep_ext he12 hJ, hle⟩
            · have hjk' : j = k.val := by
                have := (List.getElem?_eq_some_iff.mp hjn).1
                simp at this
                omega
              rw [List.getElem?_append_right (by omega), hjk', hLs] at hjn
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hjn
              subst hjn
              exact ⟨i1, I, by rw [hjk']; exact getElem?_of_prefix hip2 hi1g,
                gv_instanceRep_ext he12 hIr, by omega⟩
          · -- what the walk recorded
            intro j mine' news' hjm hjn
            rw [hown2, hvv] at hjm
            by_cases hjk : j.val < k.val
            · rw [List.getElem?_append_left (by omega)] at hjm
              rw [List.getElem?_append_left (by omega)] at hjn
              exact walked_mono he12 (hS1.stp.pre.trans hps2) hT2 hip2 hep2
                (hwk j mine' news' hjm hjn)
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
                ⟨hra, hrf, hgch, by rw [hS1.stp.ctx]; exact happc, hrowc, hrowc2⟩,
                ⟨T, hT2, canonFacts_of_rep hS1.stp.rep, by rw [hS1.stp.ctx]; exact hcW⟩, hnewsl,
                ?_⟩
              intro c st hc
              obtain ⟨ch, hch1, hso⟩ := hnews2 c st hc
              exact ⟨ch, by simpa [alloc.vec.Vec.deref] using hch1, hso⟩
          · show Ni - k1.val < Ni - k.val
            omega
    · simp only [hlt, ↓reduceIte, spec_ok, TourPostL]
      have hke : k.val = gw.insts.val.length := by
        have : ¬ k.val < gw.insts.val.length := by simpa using hlt
        omega
      exact ⟨.inl ⟨hke,rfl⟩,ps, T, by omega, ⟨he, hw, hcs, hctx, hKF, changes, hps, hT, oldSlots, hG, ob, hl⟩, hix, hmd, hip, hep,
        hpl, hek, hins, hspl, hnew, by omega, hecnt, Ls, by omega, hst, hLb, hwk⟩
  · exact ⟨W, heap, gw, out, k, ps, T, rfl, hinv⟩

/-- **`World::global_walk` in the ledger** from its start (`TourInvL` after no instance):
`TourPostL`. -/
theorem global_walk_L (hn : WfExprs nodes) {w : World} {A' : Annotations} {L : Limits}
    (E : Demand.Env w A' L) (plan : P.queryRoom A N ≤ roomCap) {r : Key → Option ReqVal}
    (hrq : ∀ k v, w.ctx.req k = some v → r k = some v) (hrr : ReqRowsIn r L.rows) {wid : Bool}
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    {G : List Key → Prop} {rs : Runs} {d l : Nat}
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key}
    (hc : WCtx nodes W0.ctx w)
    (hreq : RequestRep heap0 W0.ctx.request w.ctx.req) (hsite : SiteSpec nodes W0.ctx w)
    (hGM : ∀ T', G T' → GoodMet w T')
    (hGc : ∀ T' R, G T' → GlobalRootAt w d l T' R → G (ins w T' R))
    (hReach : wid = true → WorldCheck w A' (Reach w))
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
    (hcov : WalkGCover P A N U w d l G units.val ps0)
    (gw0 : eval.query.world.GlobalWalk) (out0 : eval.query.world.Globals)
    (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max)
    (hents : W0.ctx.tables.application_of.entries.val.length < 2 ^ 60)
    (hroomW : Ins w.ctx.prog A' L.rows + Gst w.ctx.prog A' L.rows + 2 * S P A N +
      gw0.steps.val.length + out0.edges.val.length + 4 ≤ Usize.max)
    (hinv : TourInvL d l nodes P A N U heapB w wid rs G A' L.rows leads.val units.val W0 heap0 ps0 T0
      gw0 out0 W0 heap0 ps0 T0 gw0 out0 0) :
    eval.query.world.World.global_walk W0 heap0 units leads gw0 out0 ⦃ res =>
      TourTrace (Ins w.ctx.prog A' L.rows)
        (Gst w.ctx.prog A' L.rows + gw0.steps.val.length + out0.edges.val.length)
        (Pid P A N) units leads (W0,heap0,gw0,out0,0#usize) res ∧
      TourPostL nodes P A N U heapB w wid rs G A' L.rows d l leads.val units.val W0 heap0 ps0 T0 gw0
        out0 res ⦄ := by
  unfold eval.query.world.World.global_walk
  have hsh : Shaped w.ctx.prog w.ctx.ann := E.ann ▸ E.shaped
  have hsc : Scoped w.ctx.prog w.ctx.ann := E.ann ▸ E.scope
  have htyped : WellTyped w.ctx.prog w.ctx.ann := E.ann ▸ E.typed
  have hll : ∀ d' n l' f args, w.ctx.evidence.application d' n = some (l', .apply f n args) →
      f < leads.val.length := fun _ _ _ _ _ h => hlen ▸ app_target_lt hsh hsc h
  have hal : ∀ d' n, AppliesLead w leads.val d' n → n < nameLimit := by
    rintro d' n ⟨l', f, args, h, -⟩
    exact app_name_lt hsh hc.repr h
  exact global_walk_loop_L hn E plan hrq hrr h64 hf hc hreq hsite hGM hGc hReach hok hall units hu
    hne huo leads hleads hll hal (fun _ _ h => site_def_w E htyped h)
    (fun _ _ hD => label_lt_of_repr hc.repr hD) hcov gw0 out0 hroom hents hroomW W0 heap0 ps0 T0
    gw0 out0 0#usize hinv

end Lemma.Link.QueryWorld
