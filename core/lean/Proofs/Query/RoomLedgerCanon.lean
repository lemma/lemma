module
public import Proofs.Query.CanonVisit
public import Proofs.Query.RoomLedgerCanonPrefix

/-! The room of the canonical places, route B, layer 3 (rd-run-7): `World::root_reached`,
`World::class_root` and `World::canonicalize` in the ledger form. Each takes the ledger of the world
(`WorldLedger`), the static count of its universes (`UnivFits`) and `4 * S + 2 ≤ Usize.max`, and
gives the ledger back; nothing composes numerically.

What the ledger needs of the model is stated as premises in the terms of the model, for layer 9 to
count (`CoverAt`, `CanonCover`): the keys and the instance that a root met makes are objects of the
universe, the root is a root of the table `reached` charged against the table of roots met, at most
`U.rmax` for each table (rd-run-24), the tables of the run are at
most `Sw` long, a swap's roots are at most `Kq` long and what it renames is covered (`ObjCover`,
`RecCover`), and the places given ids are places of the universe. The walk to a root is a premise in
the ledger form (`WalkLedger`, layer 5). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room

/-- **`id` stays unfinished** (rd-run-17): if `id` was neither finished nor decided in `W0`, it is
not finished in `W`. -/
def FinId (id : Usize) (W0 W : eval.query.world.World) : Prop :=
  W0.finished.val[id.val]? = some false → W0.canon.val[id.val]? = some none →
    W.finished.val[id.val]? ≠ some true

/-- What `canonicalize` keeps up to its last turn, then a step that keeps `KeepsR` and the flags
`finished`: `KeepsR`, `FinMat` and `FinId`. -/
theorem cpost_keeps {id : Usize} {W0 W W' : eval.query.world.World} (hk : KeepsF W0 W)
    (hd : KeepsR W W') (hfe : W'.finished = W.finished) :
    KeepsR W0 W' ∧ FinMat W0 W' ∧ FinId id W0 W' := by
  refine ⟨keepsR_trans hk.1 hd, fun i hi => ?_, fun hf0 hc0 hi => ?_⟩
  · rw [hfe] at hi
    rcases hk.2.1 i hi with h1 | ⟨c, hc, hne⟩
    · exact Or.inl h1
    · exact Or.inr ⟨c, hd.1.1.2.1 i c hc, hne⟩
  · rw [hfe] at hi
    rcases hk.2.1 _ hi with h1 | ⟨c, hc, -⟩
    · rw [hf0] at h1; cases h1
    · rw [hk.2.2 _ c hc] at hc0; cases hc0

theorem cpost_of_keepsF {id : Usize} {W0 W : eval.query.world.World} (hk : KeepsF W0 W) :
    KeepsR W0 W ∧ FinMat W0 W ∧ FinId id W0 W :=
  cpost_keeps hk (keepsR_refl W) rfl

/-! ## Premises -/

/-- **Premise (layer 5): the walk to a root, in the ledger.** From a world with its ledger and a root
of `Wk` (the roots the walks start at), `walk` (not `wild`) gives the instances that `AInstanceAt`
reaches at the root, or a place on the walk (`WalkDem`) whose record it needs, which is not finished;
the heap grows and stays small, the world keeps its ledger with more places, runs and objects and
the same roots met, its context and tables `classes` and `reached` are kept, and what `ensure`
relies on (`KeepsR`); the places it finishes are materialized (`FinMat`). Layer 5 proves it under
`UnivFits` and `4 * S + 2 ≤ Usize.max`. -/
def WalkLedger (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heap1 : eval.heap.Heap) (ctx : eval.context.Ctx) (w : World) (wid : Bool)
    (Wk : Key → Prop) (slots : List Key → Key → List Place → List Place → Prop :=
      fun _ _ => List.IsPrefix) (guard : List Key → List Place → Prop := fun _ _ => True)
    (images : Finset Place := U.places) : Prop :=
  ∀ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (rs : Runs) (ob : List SObj) (root : Usize) (R : Key), W.ctx = ctx →
    RequestRep heap ctx.request w.ctx.req → WfHeap nodes heap → CellsSmall heap →
    WorldLedger nodes P A N U heap1 heap W w wid ps T rs ob U.places images → PathRep heap root.val R → Wk R → guard T ps →
    eval.query.world.World.walk W heap root false ⦃ r =>
      (P.queryRoom A N ≤ roomCap → RootRun W heap root r) ∧
      RecallChain P A N (indices W) (indices r.2.1) ∧
      HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧ CellsSmall r.2.2 ∧
      r.2.1.ctx = W.ctx ∧ KeepsF W r.2.1 ∧
      r.2.1.classes = W.classes ∧ r.2.1.reached = W.reached ∧
      ∃ ps' ob', slots T R ps ps' ∧ WorldLedger nodes P A N U heap1 r.2.2 r.2.1 w wid ps' T rs ob' U.places images ∧
      match r.1 with
      | .Ok x => ∀ I, (∃ s ∈ x.1.val, InstanceRep nodes r.2.2 s.«instance».val I) ↔
          ∃ rs, AInstanceAt w R I rs
      | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ WalkDem w (ToRoot R) σ ∧ Unfin r.2.1 ps' σ ⦄

def classWalkSlots (w : World) (T : List Key) (R : Key) (before after : List Place) : Prop :=
  before <+: after ∧ ClassWalkGrowth w T R before after

/-- **What the ledger needs of a root met** `R` from the table `T` (`class_root`): the walks start
at it (`Wk`), its prefixes and those of its key with positions `0` made `1` are objects charged
against `T` (the keys `path_of` and `zero_to_one` make, before `R` is in the table: `class_root`
makes them, then may give a place on the walk with the table unchanged), the instance with no
arguments of its site definition at it is one (`make_instance`), and it is a root of the table
`reached` charged against `T`, with the roots reached charged against the table with it at most
`U.rmax` (rd-run-24). -/
def RootCover (U : Univ) (w : World) (Wk : Key → Prop) (T : List Key) (R : Key) : Prop :=
  Wk R ∧ (∀ k, k <+: R → SObj.key k ∈ U.robj T) ∧
  (∀ k, k <+: Demand.zeroToOne R → SObj.key k ∈ U.robj T) ∧
  (∀ dd, w.ctx.evidence.site (Demand.zeroToOne R) = some dd →
    SObj.inst (.mk dd R []) ∈ U.robj T) ∧
  R ∈ U.reached T ∧ (U.reached (ins w T R)).card ≤ U.rmax

/-- **What the ledger needs of a swap** of the root `R` for `R'` at the place `π`: both roots at most
`Kq` long, the frame of the place renamed covered (`ObjCover`), and each inverse image of a finished record at the place
it gives covered (`RecCover`: `materialize` renames it back). -/
def SwapCover (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (w : World) (R R' : Key) (π : Place) : Prop :=
  R.length ≤ Kq P A N ∧ R'.length ≤ Kq P A N ∧ ObjCover nodes U (Kq P A N) R R' (.frame π.frame) ∧
  ∀ a, ARec.Rep w (rP (swapK R R') π) a → InverseSource w (rP (swapK R R') π) a → RecCover nodes U (Kq P A N) R R' a

/-- The endpoint just before its ID lookup, including the table on entry to this
canonicalization and the slot holding its operand. -/
def CanonEnd (w : World) (initial : List Key) (raw : Place) (T : List Key)
    (ps : List Place) (c : Place) : Prop :=
  ∃ input id s, CanonPrefix w initial input id raw T ps s c ∧
    ∀ n, RootAt (Place.path c) n → n ≤ s

theorem CanonEnd.done {w initial raw T ps c} (stop : CanonEnd w initial raw T ps c) :
    Done w T raw c :=
  let ⟨_,_,s,trace,last⟩ := stop
  ⟨s,trace.loop,last⟩

/-- **Premise (the model, layer 9): the ledger of canonicalizing `ρ`.** Under a table of `G`, at
every state of the loop of `ρ`, the root met next is covered (`RootCover`) and, when its
representative differs, the swap (`SwapCover`); the tables have bounded length and object charge. -/
def CanonCover (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (w : World) (Wk : Key → Prop) (G : List Key → Prop) (ρ : Place) : Prop :=
  (∀ T π s n, G T → Loop w T 0 ρ s π → FirstRoot (Place.path π) s n →
    RootCover U w Wk T ((Place.path π).take n) ∧
    (firstMet w (ins w T ((Place.path π).take n)) ((Place.path π).take n) ≠
        (Place.path π).take n →
      SwapCover nodes P A N (U.atMemo (ins w T ((Place.path π).take n))) w ((Place.path π).take n)
        (firstMet w (ins w T ((Place.path π).take n)) ((Place.path π).take n)) π)) ∧
  (∀ T, G T → T.length ≤ Sw P A N) ∧
  (∀ T, G T → (U.robj T).card ≤ objectRoom P A N)

/-- The caller funds exactly the walks, endpoint and inverse images of its
own decision, at the table reached before each lookup. -/
structure CanonFunds (U : Univ) (w : World) (T : List Key) (raw : Place) : Prop where
  walk : ∀ π s n, Loop w T 0 raw s π → FirstRoot (Place.path π) s n →
    ∀ p, WalkDem w (ToRoot ((Place.path π).take n)) p → p ∈ U.slots T
  endpoint : ∀ π, Done w T raw π → π ∈ U.slots T
  images : ∀ π ks, Done w T raw π → canonOf ks raw = π → SwapsOk w ks raw →
    ∀ a, ARec.Rep w π a → ReachableFamilies w π a →
      ∀ p ∈ (Ren.materialize ks a).families ++ (Ren.materialize ks a).reads, p ∈ U.slots T

def CurrentWalk (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (base : eval.heap.Heap) (ctx : eval.context.Ctx) (w : World) (wid : Bool)
    (Wk : Key → Prop) : Prop :=
  ∀ t, WalkLedger nodes P A N (U.current t) base ctx w wid
    (fun R => Wk R ∧ R ∈ U.reached t ∧ Sited w R ∧ ∀ p, WalkDem w (ToRoot R) p → p ∈ U.slots t)
    (classWalkSlots w) (fun T _ => T = t)

/-! ## The ledger with other parts -/

section Parts

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heap1 : eval.heap.Heap}

/-- The subobjects of an inverse swap remain paid when more roots are met. -/
theorem RecCover.extendMemo {T T' : List Key} (pre : T <+: T') {K R R' a}
    (h : RecCover nodes (U.atMemo T) K R R' a) : RecCover nodes (U.atMemo T') K R R' a := by
  have grow {x} (cover : ObjCover nodes (U.atMemo T) K R R' x) :
      ObjCover nodes (U.atMemo T') K R R' x := by
    intro heap i hw rep
    obtain ⟨sub, paths⟩ := cover heap i hw rep
    refine ⟨fun j reach => ?_, paths⟩
    obtain ⟨o, ho, mem⟩ := sub j reach
    exact ⟨o, ho, U.memoMono _ _ pre mem⟩
  exact ⟨fun x hx => grow (h.1 x hx), fun t ht => grow (h.2.1 t ht),
    fun p hp => grow (h.2.2 p hp)⟩

theorem DecCover.extendMemo {T T' : List Key} (pre : T <+: T') {K w heap W ps images}
    (h : DecCover nodes (U.atMemo T) K w heap W ps images) :
    DecCover nodes (U.atMemo T') K w heap W ps images := by
  intro i c decided diff
  obtain ⟨v, ks, p, sw, rep, atEnd, paid⟩ := h i c decided diff
  refine ⟨v, ks, p, sw, rep, atEnd, fun a ha reach => ?_⟩
  obtain ⟨objects, slots⟩ := paid a ha reach
  refine ⟨fun k hk => ?_, slots⟩
  obtain ⟨l, r, cover⟩ := objects k hk
  exact ⟨l, r, cover.extendMemo pre⟩

/-- The ledger with a table of roots met that extends the table, at most `Sw` long, whose objects
charged are at most `objectRoom` and whose roots reached charged at most `U.rmax` (those charged
before stay charged: `Univ.robjMono`, `Univ.reachedMono`). -/
theorem ledger_roots {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T T' : List Key} {rs : Runs} {ob : List SObj}
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs ob) (hT : T'.length ≤ Sw P A N)
    (hp : T <+: T') (hc : (U.robj T').card ≤ objectRoom P A N)
    (hrc : (U.reached T').card ≤ U.rmax) :
    LedgerInv nodes P A N U heap1 W heap ps T' rs ob :=
  { hl with
    runs := fun x hx => ⟨U.activeRuns_mono hp (hl.runs x hx).1,(hl.runs x hx).2⟩
    memo := fun x hx => by
      obtain ⟨o, ho, rel⟩ := hl.memo x hx
      exact ⟨o, U.memoMono T T' hp ho, rel⟩
    roots := hT
    robj := hc
    obj := fun o ho => (hl.obj o ho).imp id fun h => U.paidMono hp h
    reached := fun x hx => by
      obtain ⟨R, hR, hr⟩ := hl.reached x hx
      exact ⟨R, U.reachedMono T T' hp hR, hr⟩
    reachedCard := hrc }

/-- The ledger of a world with another table `classes`. -/
theorem ledger_classes {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {rs : Runs} {ob : List SObj}
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs ob) (t : eval.table.KeyTable) :
    LedgerInv nodes P A N U heap1 { W with classes := t } heap ps T rs ob :=
  { hl with }

/-- **A root of the universe inserted into the table `reached`** keeps the ledger: the key added, if
any, is the root's, absent before. -/
theorem ledger_reached {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {rs : Runs} {ob : List SObj}
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs ob) {root x : Usize} {R : Key}
    (hp : PathRep heap root.val R) (hR : R ∈ U.reached T) {p : Bool × eval.table.KeyTable}
    (hins : Inserted W.reached (root, 0#usize, 0#usize) x p) :
    LedgerInv nodes P A N U heap1 { W with reached := p.2 } heap ps T rs ob := by
  obtain ⟨added, t'⟩ := p
  rcases hins with ⟨-, hnew, he⟩ | ⟨-, -, he⟩
  · have hk : tableKeys t' = tableKeys W.reached ++ [(root.val, 0, 0)] := by
      simp [tableKeys, he]
    refine { hl with reached := ?_, reachedNodup := ?_ }
    · intro y hy
      change y ∈ tableKeys t' at hy
      rw [hk] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hl.reached y hy
      · rw [List.mem_singleton.mp hy]
        exact ⟨R, hR, hp, rfl, rfl⟩
    · change (tableKeys t').Nodup
      rw [hk]
      refine List.nodup_append.mpr ⟨hl.reachedNodup, List.nodup_singleton _, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton.mp hb] at hab
      subst hab
      obtain ⟨e, he', hee⟩ := List.mem_map.mp ha
      simp only [Prod.mk.injEq] at hee
      obtain ⟨e1, e2, e3⟩ := hee
      exact hnew e he' (Prod.ext (usize_ext e1)
        (Prod.ext (usize_ext (by simpa using e2)) (usize_ext (by simpa using e3))))
  · cases he
    exact { hl with }

/-- **`make_instance` in the ledger**: the cell it adds, if any, is the instance it makes, an object
of the universe that no cell held before. -/
theorem ledger_inst {W : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps : List Place}
    {T : List Key} {rs : Runs} {ob : List SObj}
    (hl : LedgerInv nodes P A N U heap1 W heap ps T rs ob)
    (hw' : WfHeap nodes heap') (he : HeapExtends heap heap') {i : Usize} {I : Instance}
    (hI : InstanceRep nodes heap' i.val I) (hU : SObj.inst I ∈ U.obj ∨ SObj.inst I ∈ U.robj T)
    (hc : heap'.cells.val.length ≤ heap.cells.val.length + 1)
    (hnew : ∀ (q : Nat) (c : eval.heap.Cell), heap.cells.val.length ≤ q →
      heap'.cells.val[q]? = some c → q = i.val) :
    ∃ os : List SObj, LedgerInv nodes P A N U heap1 W heap' ps T rs (ob ++ os) := by
  have hle := he.1.length_le
  by_cases hsame : heap'.cells.val.length = heap.cells.val.length
  · exact ⟨[], ledger_growR hl he .nil (by simp) (by simp) (by simp) (by simp [hsame])⟩
  · have hlt : heap.cells.val.length < heap'.cells.val.length := by omega
    have hq : heap'.cells.val[heap.cells.val.length]? = some
        heap'.cells.val[heap.cells.val.length] := List.getElem?_eq_getElem hlt
    have hiq : heap.cells.val.length = i.val := hnew _ _ le_rfl hq
    refine ⟨[.inst I], ledger_growR hl he (List.nodup_singleton _) (by simpa using hU)
      (by simpa using ⟨i.val, hI⟩) ?_ (by simp; omega)⟩
    intro o ho j hj
    rw [List.mem_singleton.mp ho] at hj
    have hj' := objRep_mono (o := .inst I) he hj
    have e := objRep_inj hw' hj' (o := .inst I) hI
    have hjl : j < heap.cells.val.length := Lists.instance_lt hj
    omega

end Parts

/-! ## `World::root_reached` and `World::class_root` -/

section Root

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heap1 : eval.heap.Heap}

/-- **`World::root_reached` in the ledger**: whether `AInstanceAt` reaches the row of a root at its
site definition, from the table `reached` or by the walk to the root (`WalkLedger`), which it then
records; or a place on the walk whose record the walk needs. The instance it makes and the root it
records are objects of the universe. -/
theorem root_reached_ledger_spec (hn : WfExprs nodes) {Dr : Place → Nat}
    (hf : UnivFits P A N U Dr heap1) {w : World} {wid : Bool} {Wk : Key → Prop}
    {heap : eval.heap.Heap} (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    {W : eval.query.world.World} {slots : List Key → Key → List Place → List Place → Prop}
    {guard : List Key → List Place → Prop} {images : Finset Place}
    (hwalk : WalkLedger nodes P A N U heap1 W.ctx w wid Wk slots guard images)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    {ps : List Place} {T : List Key} {rs : Runs} {ob : List SObj}
    (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs ob U.places images)
    {root : Usize} {R : Key} (hp : PathRep heap root.val R) {dd : Usize}
    (hdd : w.ctx.evidence.site (Demand.zeroToOne R) = some dd.val) (hddl : dd.val < nameLimit)
    (hWk : Wk R) (hinst : SObj.inst (.mk dd.val R []) ∈ U.robj T) (hRU : R ∈ U.reached T)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (cached : ∀ T R ps, slots T R ps ps := by intros; exact List.prefix_refl _)
    (fund : guard T ps := by trivial) :
    eval.query.world.World.root_reached W heap root dd ⦃ r =>
      (P.queryRoom A N ≤ roomCap → ReachTrace RootRun W heap root dd) ∧ ReachWrite W r.2.1 root ∧
      RecallChain P A N (indices W) (W.classes,W.reached,r.2.1.renamer.memo,r.2.1.table.records.val) ∧
      HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧ CellsSmall r.2.2 ∧
      r.2.1.ctx = W.ctx ∧ KeepsF W r.2.1 ∧ r.2.1.classes = W.classes ∧
      ∃ ps' ob', slots T R ps ps' ∧ WorldLedger nodes P A N U heap1 r.2.2 r.2.1 w wid ps' T rs ob' U.places images ∧
      match r.1 with
      | .Ok b => b = decide (Ren.Reached w R dd.val)
      | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ WalkDem w (ToRoot R) σ ∧ Unfin r.2.1 ps' σ ⦄ := by
  have hL := ledger_load h.ledger hw hf
  unfold wlR at hL
  unfold eval.query.world.World.root_reached
  refine spec_bind (with_call (get_spec W.reached (root, 0#usize, 0#usize) h.rep.reached.1)) ?_
  rintro o ⟨lookup,ho⟩
  cases o with
  | some x =>
    rw [spec_ok]
    refine ⟨fun _ => .inl ⟨x,lookup⟩,.inl rfl,.refl,heapExtends_refl _, hw, hcs, rfl, keepsF_refl W, rfl, ps, ob, cached T R ps,
      h, ?_⟩
    have hk : keyGet W.reached root.val 0 0 = some x.val := by simpa using ho.symm
    obtain ⟨-, -, hx1, R', dd', hR', hs', hiff⟩ := h.rep.reached.2 _ _ _ _ hk
    have e1 := Lists.pathFun hp _ hR'
    subst e1
    rw [hdd] at hs'
    cases hs'
    show decide (x = 1#usize) = decide (Ren.Reached w R dd.val)
    have : x = 1#usize ↔ Ren.Reached w R dd.val := by
      rw [← hiff]
      constructor
      · rintro rfl; rfl
      · intro h1; exact usize_ext (by simpa using h1)
    simp only [this]
  | none =>
    obtain ⟨⟨target, heap2⟩, hmk, hext1, hlen1, hw1, htgt, hsm1, hnew1, -⟩ :=
      spec_imp_exists (make_instance_new_spec hn hw (by omega) (dl := dd.val) ⟨rfl, hddl⟩ hp)
    dsimp only at hext1 hlen1 hw1 htgt hsm1 hnew1
    rw [hmk, bind_ok]
    obtain ⟨os, hl1⟩ := ledger_inst h.ledger hw1 hext1 htgt (Or.inr hinst) hlen1 hnew1
    have h1 := worldLedger_heap h hext1 hl1
    step with (with_call (hwalk W heap2 ps T rs (ob ++ os) root R rfl (gv_requestRep_ext hext1 hreq) hw1
      (hsm1 hcs) h1 (pathRep_mono hext1 hp) hWk fund)) as
      ⟨r, W1, heap3, walkCall,walkRun,reads,hext2, hw2, hcs2, hctx, hkp, hcls, hrch, ps', ob', hps', h2, hres⟩
    unfold indices at reads
    rw [hcls,hrch] at reads
    have trace : P.queryRoom A N ≤ roomCap → ReachTrace RootRun W heap root dd := by
      intro plan
      obtain ⟨segs,-,paid,-⟩ := spec_imp_exists (segmentSpace hw1 (pathRep_mono hext1 hp)
        (cells_budget plan (ledger_cells hl1 hw1 hf.toStaticFits)))
      exact .inr ⟨lookup,target,heap2,_,segs,
        Machine.GlobalBytes.emptyInstance hmk (ledgerBytes hf ⟨_,h1⟩ hw1 (hsm1 hcs) plan),walkCall,paid,walkRun plan⟩
    have hL2 := ledger_load h2.ledger hw2 hf
    unfold wlR at hL2
    cases r with
    | Err q =>
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact ⟨trace,.inl hrch,reads,heapExtends_trans hext1 hext2, hw2, hcs2, hctx, hkp, hcls, ps', ob', hps', h2,
        hres⟩
    | Ok val =>
      rw [branch_ok', bind_ok]
      obtain ⟨states, lists⟩ := val
      step with root_reached_loop_spec W1 target states as ⟨p, a, t, r1, k, i, i1, pt, v, v1, v2,
        v3, v4, v5, i2, i3, kt, kt1, r2, dt, kt2, v6, found, hfound⟩
      simp only [tup, Prod.mk.injEq] at hfound
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩ := hfound
      have hiff : (∃ s ∈ states.val, s.«instance» = target) ↔ Ren.Reached w R dd.val := by
        have hI := hres (.mk dd.val R [])
        rw [← show (∃ rs, AInstanceAt w R (.mk dd.val R []) rs) ↔ Ren.Reached w R dd.val from
          Iff.rfl, ← hI]
        have htgt2 := heapExtends_instance hext2 htgt
        constructor
        · rintro ⟨s, hs, he⟩
          exact ⟨s, hs, he ▸ htgt2⟩
        · rintro ⟨s, hs, hI'⟩
          refine ⟨s, hs, usize_ext ?_⟩
          exact ((wfHeap_iff.mp hw2).2.1.inst _ _ _ hI' htgt2)
      have hR2 := h2.rep.reached
      have hp2 := heapExtends_path hext2 (pathRep_mono hext1 hp)
      have hroom2 : W1.reached.entries.val.length + 2 ≤ Usize.max := by
        have := Hcells_le_S (P := P) (A := A) (N := N); omega
      have hext12 := heapExtends_trans hext1 hext2
      by_cases hf' : (∃ s ∈ states.val, s.«instance» = target)
      · have hd : decide (∃ s ∈ states.val, s.«instance» = target) = true := decide_eq_true hf'
        simp only [hd, ↓reduceIte]
        refine spec_bind (with_call (spec_and (reached_insert hR2 hp2 hdd 1#usize (by simp)
          (by simp [← hiff, hf']) hroom2)
          (insert_spec W1.reached _ 1#usize hR2.1 (fun _ => hroom2)))) ?_
        rintro ⟨added, kt3⟩ ⟨inserted,⟨hkt3, -⟩, hins, -⟩
        refine (spec_ok _).mpr ?_
        have write : TableWrite W.reached kt3 (root,0#usize,0#usize) 1#usize :=
          ⟨added,by rw [← hrch]; exact inserted⟩
        refine ⟨trace,.inr ⟨_,write⟩,reads,hext12, hw2, hcs2, hctx,
          keepsF_trans hkp (keepsF_same rfl rfl rfl rfl rfl rfl rfl rfl),
          hcls, ps', ob', hps', ⟨worldRep_reached h2.rep hkt3,
            ledger_reached h2.ledger hp2 hRU hins, h2.mat, famInv_same h2.fams rfl rfl rfl⟩, ?_⟩
        show true = decide (Ren.Reached w R dd.val)
        rw [decide_eq_true (hiff.mp hf')]
      · have hd : decide (∃ s ∈ states.val, s.«instance» = target) = false := decide_eq_false hf'
        simp only [hd, Bool.false_eq_true, ↓reduceIte]
        refine spec_bind (with_call (spec_and (reached_insert hR2 hp2 hdd 0#usize (by simp)
          (by simp only [← hiff]; simp [hf']) hroom2)
          (insert_spec W1.reached _ 0#usize hR2.1 (fun _ => hroom2)))) ?_
        rintro ⟨added, kt3⟩ ⟨inserted,⟨hkt3, -⟩, hins, -⟩
        refine (spec_ok _).mpr ?_
        have write : TableWrite W.reached kt3 (root,0#usize,0#usize) 0#usize :=
          ⟨added,by rw [← hrch]; exact inserted⟩
        refine ⟨trace,.inr ⟨_,write⟩,reads,hext12, hw2, hcs2, hctx,
          keepsF_trans hkp (keepsF_same rfl rfl rfl rfl rfl rfl rfl rfl),
          hcls, ps', ob', hps', ⟨worldRep_reached h2.rep hkt3,
            ledger_reached h2.ledger hp2 hRU hins, h2.mat, famInv_same h2.fams rfl rfl rfl⟩, ?_⟩
        show false = decide (Ren.Reached w R dd.val)
        rw [decide_eq_false (fun h' => hf' (hiff.mpr h'))]

/-- **`World::class_root` in the ledger**: the representative of the class of a root, the first
root met of its key (`firstMet` of the roots met with it), with the root met added to the table of
roots met (at most `Sw` long); or a place on the walk to the root whose record the walk needs. The
site of the root exists and, when the world widens, its row is reached (else the Rust panics). -/
theorem class_root_ledger_spec (hn : WfExprs nodes) {Dr : Place → Nat}
    (hf : UnivFits P A N U Dr heap1) {w : World} {wid : Bool} {Wk : Key → Prop}
    {heap : eval.heap.Heap} (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    {W : eval.query.world.World} {slots : List Key → Key → List Place → List Place → Prop}
    {guard : List Key → List Place → Prop} {images : Finset Place}
    (hwalk : WalkLedger nodes P A N U heap1 W.ctx w wid Wk slots guard images)
    (hreq : RequestRep heap W.ctx.request w.ctx.req) (hsite : SiteSpec nodes W.ctx w)
    {ps : List Place} {T : List Key} {rs : Runs} {ob : List SObj}
    (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs ob U.places images)
    {root : Usize} {R : Key} (hp : PathRep heap root.val R)
    (hex : ∃ dd, w.ctx.evidence.site (Demand.zeroToOne R) = some dd)
    (hwid : wid = true → ∀ dd, w.ctx.evidence.site (Demand.zeroToOne R) = some dd →
      Ren.Reached w R dd)
    (hcov : RootCover U w Wk T R) (hT : (ins w T R).length ≤ Sw P A N)
    (hrc : (U.robj (ins w T R)).card ≤ objectRoom P A N)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (cached : ∀ T R ps, slots T R ps ps := by intros; exact List.prefix_refl _)
    (fund : guard T ps := by trivial) :
    eval.query.world.World.class_root W heap root ⦃ r =>
      (P.queryRoom A N ≤ roomCap → ClassTrace RootRun W heap root) ∧
      HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧ CellsSmall r.2.2 ∧
      r.2.1.ctx = W.ctx ∧ KeepsF W r.2.1 ∧
      ∃ ps' ob', slots T R ps ps' ∧
      match r.1 with
      | .Ok x => WorldLedger nodes P A N U heap1 r.2.2 r.2.1 w wid ps' (ins w T R) rs ob' U.places images ∧
          PathRep r.2.2 x.val (firstMet w (ins w T R) R)
      | .Err q => WorldLedger nodes P A N U heap1 r.2.2 r.2.1 w wid ps' T rs ob' U.places images ∧
          ∃ σ, PlaceRep nodes r.2.2 q σ ∧ WalkDem w (ToRoot R) σ ∧ Unfin r.2.1 ps' σ ⦄ := by
  obtain ⟨hWk, -, hz, hinst, hRU, hRc⟩ := hcov
  have hL := ledger_load h.ledger hw hf
  unfold wlR at hL
  have hS1 := Hcells_le_S (P := P) (A := A) (N := N)
  unfold eval.query.world.World.class_root
  have hRl : R.length < heap.cells.val.length :=
    lt_of_le_of_lt (QueryCanon.pathRep_length_le hw hp) hp.lt
  refine spec_bind (with_call (spec_and (zero_to_one_new_spec heap hw root R hp (by omega))
    (zero_to_one_small_spec heap hw root R hp (by omega)))) ?_
  rintro ⟨one, heap2⟩ ⟨zeroCall,⟨hext1, hw1, hone, -, -, hnp⟩, -, -, -, -, hsm1⟩
  simp only [uncurry_apply_pair] at hext1 hw1 hone hnp hsm1 ⊢
  rw [map_zeroToOne] at hone hnp
  obtain ⟨ks, -, hl1⟩ := ledger_newPrefixesR h.ledger hw1 hext1 hnp
    (fun k' hk' _ => Or.inr (hz k' hk'))
  have h1 := worldLedger_heap h hext1 hl1
  refine spec_bind (with_call (hsite heap2 one (Demand.zeroToOne R) hw1 hone)) ?_
  rintro o ⟨siteCall,ho,hol⟩
  cases o with
  | none =>
    exfalso
    obtain ⟨dd, hdd⟩ := hex
    simp [hdd] at ho
  | some d =>
    have hdd : w.ctx.evidence.site (Demand.zeroToOne R) = some d.val := by simpa using ho.symm
    have hp1 := pathRep_mono hext1 hp
    refine spec_bind (with_call (key_rows_spec heap2 hw1 root R hp1)) ?_
    rintro rows ⟨rowCall,hrows⟩
    step with (with_call (root_reached_ledger_spec hn hf hw1 (hsm1 hcs) hwalk (gv_requestRep_ext hext1 hreq)
      h1 hp1 hdd (hol d rfl) hWk (hinst d.val hdd) hRU hroom cached fund)) as
      ⟨r, W1, heap3, reachCall,reachTrace,write,reads,hext2, hw2, hcs2, hctx, hkp, hcls, ps', ob', hps', h2, hres⟩
    have before := (length_le_card_rel h.ledger.reachedNodup h.ledger.reached
      fun _ _ _ _ _ a b => reachRel_inj hw a b).trans (h.ledger.reachedCard.trans hf.reached)
    have after := (length_le_card_rel h2.ledger.reachedNodup h2.ledger.reached
      fun _ _ _ _ _ a b => reachRel_inj hw2 a b).trans (h2.ledger.reachedCard.trans hf.reached)
    rw [tableKeys_length] at before after
    have trace (plan : P.queryRoom A N ≤ roomCap) (classes : ClassWrite W1 root d rows r) :
        ClassTrace RootRun W heap root := by
      have count := cells_budget plan (ledger_cells hl1 hw1 hf.toStaticFits)
      obtain ⟨v,-,siteSpace,-⟩ := spec_imp_exists (segmentSpace hw1 hone count)
      obtain ⟨u,-,rowSpace,-⟩ := spec_imp_exists (segmentSpace hw1 hp1 count)
      exact ⟨one,heap2,d,rows,_,v,u,normalized hw hp
        (cells_budget plan (ledger_cells h.ledger hw hf.toStaticFits)) count zeroCall,
        siteCall,siteSpace,rowCall,rowSpace,reachCall,reachTrace plan,⟨P,A,N,plan,reads⟩,write,hcls,
        classIndex plan before,classIndex plan after,classIndex plan (h.rep.classes.2.1.trans h.ledger.roots),classes⟩
    have hext12 := heapExtends_trans hext1 hext2
    have hL2 := ledger_load h2.ledger hw2 hf
    unfold wlR at hL2
    cases r with
    | Err q =>
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      exact ⟨fun plan => trace plan trivial,hext12, hw2, hcs2, hctx, hkp, ps', ob', hps', h2, hres⟩
    | Ok val =>
      simp only at hres
      subst hres
      simp only [branch_ok', bind_ok]
      rw [kind_eq_spec, bind_ok]
      have hass : (¬ decide (W1.kind = .Widening) || decide (Ren.Reached w R d.val)) = true := by
        by_cases hk : W1.kind = .Widening
        · have := hwid (h2.rep.kind.mp hk) d.val hdd
          simp [this]
        · simp [hk]
      simp only [massert, hass, ↓reduceIte, bind_ok]
      have hp2 := heapExtends_path hext2 hp1
      have hkey : ∀ i : Usize, (i.val = 1 ↔ Ren.Reached w R d.val) → i.val ≤ 1 →
          ClassKey w R d.val rows.val i.val :=
        fun i h1 h2 => ⟨hdd, hrows.symm, h1, h2⟩
      have hcl2 : ClassesRep heap3 w W1.classes T := h2.rep.classes
      have hroomT : T.length + 2 ≤ Usize.max := by omega
      by_cases hR : Ren.Reached w R d.val
      · simp only [decide_eq_true hR, ↓reduceIte, bind_ok]
        step with (with_call (classes_insert hcl2 hp2 (hkey 1#usize (by simp [hR]) (by simp)) hroomT)) as
          ⟨added, kt, inserted, hkt, hget⟩
        refine spec_bind (with_call hget) ?_
        rintro o ⟨found,x, rfl, hx⟩
        simp only [spec_ok]
        exact ⟨fun plan => trace plan (by
          simp only [ClassWrite,decide_eq_true hR,↓reduceIte]
          exact ⟨kt,x,⟨added,inserted⟩,classIndex plan (hkt.2.1.trans hT),found⟩),hext12, hw2, hcs2, hctx,
          keepsF_trans hkp (keepsF_same rfl rfl rfl rfl rfl rfl rfl rfl), ps', ob', hps',
          ⟨worldRep_classes h2.rep hkt, ledger_roots (ledger_classes h2.ledger kt) hT (ins_prefix w T R) hrc hRc,
            h2.mat.extendMemo (ins_prefix w T R),
            famInv_same h2.fams rfl rfl rfl⟩,
          hx⟩
      · simp only [decide_eq_false hR, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step with (with_call (classes_insert hcl2 hp2 (hkey 0#usize (by simp [hR]) (by simp)) hroomT)) as
          ⟨added, kt, inserted, hkt, hget⟩
        refine spec_bind (with_call hget) ?_
        rintro o ⟨found,x, rfl, hx⟩
        simp only [spec_ok]
        exact ⟨fun plan => trace plan (by
          simp only [ClassWrite,decide_eq_false hR, Bool.false_eq_true,↓reduceIte]
          exact ⟨kt,x,⟨added,inserted⟩,classIndex plan (hkt.2.1.trans hT),found⟩),hext12, hw2, hcs2, hctx,
          keepsF_trans hkp (keepsF_same rfl rfl rfl rfl rfl rfl rfl rfl), ps', ob', hps',
          ⟨worldRep_classes h2.rep hkt, ledger_roots (ledger_classes h2.ledger kt) hT (ins_prefix w T R) hrc hRc,
            h2.mat.extendMemo (ins_prefix w T R),
            famInv_same h2.fams rfl rfl rfl⟩,
          hx⟩

end Root

/-! ## The swaps of a place covered, turn by turn -/

section Acc

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heap1 : eval.heap.Heap}

/-- The swaps so far of the loop of `canonicalize`, at the place `π` they give: undone on the inverse image of a finished
record at `π`, each swap renames a record the ledger covers (the first part of `MatCover`). -/
def MatAcc (nodes : List ir.program.Node) (U : Univ) (Kp : Nat) (w : World)
    (ks : List (Key × Key)) (π : Place) : Prop :=
  ∀ a0, ARec.Rep w π a0 → InverseSource w π a0 → ∀ k (hk : k < ks.length), ks[k].1.length ≤ Kp ∧ ks[k].2.length ≤ Kp ∧
    RecCover nodes U Kp ks[k].1 ks[k].2 (Ren.materialize (ks.drop (k + 1)) a0)

theorem materialize_append : ∀ (l1 l2 : List (Key × Key)) (a : ARec),
    Ren.materialize (l1 ++ l2) a = Ren.materialize l1 (Ren.materialize l2 a)
  | [], _, _ => rfl
  | s :: l1, l2, a => by
    show renRec (swapK s.1 s.2) (Ren.materialize (l1 ++ l2) a) =
      renRec (swapK s.1 s.2) (Ren.materialize l1 (Ren.materialize l2 a))
    rw [materialize_append l1 l2 a]

theorem matAcc_nil (Kp : Nat) (w : World) (π : Place) : MatAcc nodes U Kp w [] π :=
  fun _ _ _ k hk => absurd hk (Nat.not_lt_zero k)

/-- **A swap made keeps the swaps covered**: the record of the place it gives, renamed back by the
swap, is an exact record of the place before (`materialize_rep`), which the swaps before cover;
the swap renames a record that the premise covers. -/
theorem matAcc_snoc {w : World} {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {Kp : Nat} {ks : List (Key × Key)} {π : Place} (h : MatAcc nodes U Kp w ks π) {R R' : Key}
    (hsw : SwapsOk w [(R, R')] π) (hR : R.length ≤ Kp) (hR' : R'.length ≤ Kp)
    (hrec : ∀ a, ARec.Rep w (rP (swapK R R') π) a → InverseSource w (rP (swapK R R') π) a → RecCover nodes U Kp R R' a) :
    MatAcc nodes U Kp w (ks ++ [(R, R')]) (rP (swapK R R') π) := by
  intro a0 ha0 src k hk
  have hrep : ARec.Rep w π (Ren.materialize [(R, R')] a0) :=
    Ren.materialize_rep E.hyp E.openKey [(R, R')] π hsw ha0
  rw [List.length_append, List.length_singleton] at hk
  by_cases hk' : k < ks.length
  · have e2 : (ks ++ [(R, R')]).drop (k + 1) = ks.drop (k + 1) ++ [(R, R')] :=
      List.drop_append_of_le_length (by omega)
    simp only [List.getElem_append_left hk', e2, materialize_append]
    exact h _ hrep (src.undo hsw) k hk'
  · have hk2 : k = ks.length := by omega
    subst hk2
    have e2 : (ks ++ [(R, R')]).drop (ks.length + 1) = [] := by simp
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, e2]
    exact ⟨hR, hR', hrec a0 ha0 src⟩

/-- **The decision of `canonicalize` keeps the decided places covered**: the place of `id` decided
for its canonical place of `c`, with its swaps covered when `c` is another place; `c` decided as
itself adds nothing. -/
theorem decCover_decide {Kp : Nat} {w : World} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {ps : List Place} (h : DecCover nodes U Kp w heap W ps)
    {id c : Usize} {π : Place} (hc : ps[c.val]? = some π)
    (hidl : id.val < W.canon.val.length) {sw : alloc.vec.Vec eval.query.canon.Swap}
    {ks : List (Key × Key)} (hsw : SwapsRep heap sw.val ks)
    (hcov : c.val ≠ id.val → ∀ a0, ARec.Rep w π a0 → InverseSource w π a0 → MatCover nodes U Kp ks a0)
    {C : alloc.vec.Vec (Option Usize)} {S : alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap)}
    (hC : C.val = if (W.canon.val.set id.val (some c))[c.val]? = some none then
      (W.canon.val.set id.val (some c)).set c.val (some c) else W.canon.val.set id.val (some c))
    (hS : S.val = W.swaps.val.set id.val sw) (hsl : W.swaps.val.length = W.canon.val.length) :
    DecCover nodes U Kp w heap { W with canon := C, swaps := S } ps := by
  have hC1id : (W.canon.val.set id.val (some c))[id.val]? = some (some c) :=
    List.getElem?_set_self hidl
  intro i j hij hne
  change C.val[i]? = some (some j) at hij
  show ∃ (v : alloc.vec.Vec eval.query.canon.Swap) (ks : List (Key × Key)) (π' : Place),
    S.val[i]? = some v ∧ SwapsRep heap v.val ks ∧ ps[j.val]? = some π' ∧
      ∀ a0, ARec.Rep w π' a0 → InverseSource w π' a0 → MatCover nodes U Kp ks a0
  by_cases hi : i = id.val
  · subst hi
    have hCid : C.val[id.val]? = some (some c) := by
      rw [hC]; split
      · rename_i hn
        have hne' : c.val ≠ id.val := fun e => by rw [e, hC1id] at hn; cases hn
        rw [List.getElem?_set_ne hne']; exact hC1id
      · exact hC1id
    rw [hCid] at hij
    cases hij
    exact ⟨sw, ks, π, by rw [hS]; exact List.getElem?_set_self (by omega), hsw, hc, hcov hne⟩
  · have hold : W.canon.val[i]? = some (some j) := by
      rw [hC] at hij
      split at hij
      · by_cases e : i = c.val
        · subst e
          rw [List.getElem?_set_self (by simpa using
            (List.getElem?_eq_some_iff.mp hij).1)] at hij
          cases hij
          exact absurd rfl hne
        · rw [List.getElem?_set_ne (Ne.symm e), List.getElem?_set_ne (Ne.symm hi)] at hij
          exact hij
      · rwa [List.getElem?_set_ne (Ne.symm hi)] at hij
    obtain ⟨v, ks', π', hv, hks', hπ', hm⟩ := h i j hold hne
    exact ⟨v, ks', π', by rw [hS, List.getElem?_set_ne (Ne.symm hi)]; exact hv, hks', hπ', hm⟩

end Acc

/-! ## `World::canonicalize` -/

section Canon

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heap1 : eval.heap.Heap}

/-- **The invariant of the loop of `canonicalize` in the ledger** for the place `ρ` (`id`) from the
world `W0`, the heap `heap0` and its places `ps0`: a state of the loop of the model under a table
of `G`, with its swaps, covered so far (`MatAcc`), and the world with its ledger; when it stops, no
root is after `start`. -/
def CInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heap1 : eval.heap.Heap) (w : World) (wid : Bool) (G : List Key → Prop) (ρ : Place)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (initial : List Key) (id : Usize) (rs : Runs)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (cur : eval.outcome.Place)
    (swaps : alloc.vec.Vec eval.query.canon.Swap) (start : Usize) (more : Bool) : Prop :=
  HeapExtends heap0 heap ∧ WfHeap nodes heap ∧ CellsSmall heap ∧ W.ctx = W0.ctx ∧ KeepsF W0 W ∧
  ∃ ps T ob π ks, ps0 <+: ps ∧ G T ∧ WorldLedger nodes P A N (U.current T) heap1 heap W w wid ps T rs ob ∧
    PlaceRep nodes heap cur π ∧ SwapsRep heap swaps.val ks ∧ canonOf ks ρ = π ∧ SwapsOk w ks ρ ∧
    CanonPrefix w initial ps0 id ρ T ps start.val π ∧ (more = false → ∀ n, RootAt (Place.path π) n → n ≤ start.val) ∧
    start.val ≤ (Place.path π).length ∧
    (Place.path π).length - start.val ≤ (Place.path ρ).length ∧
    ks.length ≤ (Place.path ρ).length - ((Place.path π).length - start.val) ∧
    MatAcc nodes (U.atMemo T) (Kq P A N) w ks π ∧ (Place.path ρ).length < heap.cells.val.length

/-- **What `canonicalize` of `ρ` (`id`) gives in the ledger**: a world with its ledger and more
places, under a table of `G`; either `ρ` is decided (its canonical place is where the loop of the
model ends, `Done`), or a place on the walk to the root met next at a state of the loop
(`Asked.walk`). -/
def CPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heap1 : eval.heap.Heap) (w : World) (wid : Bool) (G : List Key → Prop) (ρ : Place)
    (id : Usize) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (initial : List Key) (rs : Runs)
    (y : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap) :
    Prop :=
  HeapExtends heap0 y.2.2 ∧ WfHeap nodes y.2.2 ∧ CellsSmall y.2.2 ∧ y.2.1.ctx = W0.ctx ∧
  (KeepsR W0 y.2.1 ∧ FinMat W0 y.2.1 ∧ FinId id W0 y.2.1) ∧
  ∃ ps T ob, ps0 <+: ps ∧ initial <+: T ∧ G T ∧ WorldLedger nodes P A N (U.current T) heap1 y.2.2 y.2.1 w wid ps T rs ob ∧
    match y.1 with
    | .Ok _ => ∃ c j before s, CanonPrefix w initial ps0 id ρ T before s c ∧
        before <+: ps ∧ (ps = before ∨ (c ∉ before ∧ ps = before ++ [c])) ∧ (∀ n, RootAt (Place.path c) n → n ≤ s) ∧ y.2.1.canon.val[id.val]? = some (some j) ∧ ps[j.val]? = some c
    | .Err q => ∃ π s n σ before, CanonPrefix w initial ps0 id ρ T before s π ∧ before <+: ps ∧ FirstRoot (Place.path π) s n ∧
        ClassWait nodes w wid T ((Place.path π).take n) before ps y.2.1 y.2.2 q σ

/-- **A turn of the loop of `canonicalize` in the ledger** that goes on: it stops when no root is
after `start`; else it meets the first root after it (`path_of`, its prefixes objects of the
universe), whose class `class_root` puts in the table, and either stops with a place of the walk to
it, or swaps it for its representative when they differ (`Renamer::place`, the swap covered) and
goes on after the representative. -/
theorem canon_turn_ledger (hn : WfExprs nodes) {w : World} {A' : Annotations} {L : Limits}
    (E : Demand.Env w A' L) {wid : Bool} {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : StaticFits P A N U Dr heap1) {Wk : Key → Prop} {G : List Key → Prop} {ρ : Place} {initial : List Key}
    (hM : CanonModel w wid G ρ) (hC : CanonCover nodes P A N U w Wk G ρ) (bound : SlotBound P A N U)
    (fund : ∀ t, initial <+: t → G t → CanonFunds U w t ρ)
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {rs : Runs}
    (hwalk : CurrentWalk nodes P A N U heap1 W0.ctx w wid Wk)
    (hreq : RequestRep heap0 W0.ctx.request w.ctx.req) (hsite : SiteSpec nodes W0.ctx w)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (id : Usize) {W : eval.query.world.World} {heap : eval.heap.Heap} {cur : eval.outcome.Place}
    {swaps : alloc.vec.Vec eval.query.canon.Swap} {start : Usize}
    (hI : CInvL nodes P A N U heap1 w wid G ρ W0 heap0 ps0 initial id rs W heap cur swaps start true) :
    eval.query.world.World.canonicalize_loop.body id W.ctx.program W.ctx.annotations
      W.ctx.tables W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps
      W.finished W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths
      W.globals W.global_sets heap cur swaps start true ⦃ r =>
      (P.queryRoom A N ≤ roomCap → CanonFrame P A N (ctup W heap cur swaps start true) r) ∧
      match r with
      | .done y => CPostL nodes P A N U heap1 w wid G ρ id W0 heap0 ps0 initial rs y
      | .cont x' => (∃ W' heap' cur' swaps' start' more', x' = ctup W' heap' cur' swaps' start' more' ∧
          CInvL nodes P A N U heap1 w wid G ρ W0 heap0 ps0 initial id rs W' heap' cur' swaps' start' more') ∧
          cmeasure nodes x' < cmeasure nodes (ctup W heap cur swaps start true) ⦄ := by
  obtain ⟨hext, hw, hcs, hctx, hkp, ps, T, ob, π, ks, hps, hG, h, hcur, hsw, hcan, hok, trace, -,
    hst, hm, hks, hacc, hρl⟩ := hI
  have hf := hf.current bound T
  have hl := trace.loop
  have hL := ledger_load h.ledger hw hf
  unfold wlR at hL
  have hS1 := Hcells_le_S (P := P) (A := A) (N := N)
  unfold eval.query.world.World.canonicalize_loop.body
  simp only [↓reduceIte]
  step with (with_call (gv_frame_instance hcur.1)) as ⟨i4, frameCall, hi4⟩
  step with (with_call (gv_instance_path hi4)) as ⟨path, pathCall, hpath⟩
  step with (with_call (Encode.path_segments_spec heap hw path _ hpath)) as ⟨segs, segments, hsegs, hsegl⟩
  have hpl : (Place.path π).length < heap.cells.val.length :=
    lt_of_le_of_lt (pathRep_length_le hw hpath) hpath.lt
  obtain ⟨i5, hi5, hi5v⟩ := usize_add_ok (x := start) (y := 1#usize) (by simp; omega)
  rw [hi5, bind_ok]
  have hi5' : i5.val = start.val + 1 := by simpa using hi5v
  have hsegs' : List.Forall₂ SegRep (alloc.vec.Vec.deref segs).val (Place.path π) := by
    simpa [alloc.vec.Vec.deref] using hsegs
  step with (with_call (first_root_spec hsegs' i5)) as ⟨o, firstCall, hsome, hnone⟩
  have hmeas : cmeasure nodes (ctup W heap cur swaps start true) =
      (Place.path π).length + 1 - start.val := by
    simp only [cmeasure, ctup, ↓reduceIte, pathLen_eq hcur]
  have cells := ledger_cells h.ledger hw hf.toStaticFits
  have swapCount := hsw.length_eq
  have room (plan : P.queryRoom A N ≤ roomCap) : Lemma.Machine.GraphRoom swaps.val.length 16 := by
    have := cells_budget plan cells
    exact Lemma.Machine.graphRoom (by unfold Lemma.Link.VecFits Lemma.Link.isizeMax; omega) (by decide)
  cases o with
  | none =>
    rw [spec_ok]
    refine ⟨fun plan => ⟨⟨W,heap,cur,swaps,start,true,rfl,room plan,fun _ =>
        ⟨i4,path,segs,i5,_,frameCall,pathCall,readSegments hw hpath (cells_budget plan cells) segments,
          hi5,firstCall,trivial⟩⟩,.skip⟩,⟨W, heap, cur, swaps, start, false, rfl, hext, hw, hcs, hctx, hkp, ps, T, ob, π, ks,
      hps, hG, h, hcur, hsw, hcan, hok, trace, fun _ n hr => ?_, hst, hm, hks, hacc, hρl⟩, ?_⟩
    · have := hnone rfl n hr
      omega
    · rw [hmeas]
      simp only [cmeasure, Bool.false_eq_true, ↓reduceIte]
      omega
  | some len =>
    obtain ⟨hr, hle, hmin⟩ := hsome len rfl
    have hf' : FirstRoot (Place.path π) start.val len.val :=
      ⟨hr, by omega, fun n' h1 h2 => hmin n' h1 (by omega)⟩
    have hlenl := hr.le_length
    obtain ⟨⟨hex, hwid', hbR, hswapF⟩, hG'⟩ := hM.1 T π start.val len.val hG hl hf'
    obtain ⟨hRC, hSC⟩ := hC.1 T π start.val len.val hG hl hf'
    have hsl : segs.val.length = (Place.path π).length := hsegs.length_eq
    step with (with_call (alloc.vec.Vec.index_RangeTo_spec segs { «end» := len } (by simp; omega))) as
      ⟨s1, borrow, hs1v, hs1l⟩
    have hs1 : List.Forall₂ SegRep s1.val ((Place.path π).take len.val) := by
      rw [hs1v]
      simpa [List.slice] using List.forall₂_take len.val hsegs
    have hs1len : s1.val.length = len.val := by simpa using hs1l
    refine spec_bind (with_call (spec_and (path_of_new_spec heap hw s1 _ hs1 (by omega))
      (path_of_small_spec heap hw s1 _ hs1 (by omega)))) ?_
    rintro ⟨root, heap1'⟩ ⟨intern,⟨hext1, hw1, hroot, -, -, hnp⟩, -, -, -, -, hcs1⟩
    replace hcs1 := hcs1 hcs
    change HeapExtends heap heap1' at hext1
    change WfHeap nodes heap1' at hw1
    change PathRep heap1' root.val _ at hroot
    obtain ⟨kn, -, hl1⟩ := ledger_newPrefixesR h.ledger hw1 hext1 hnp
      (fun k' hk' _ => Or.inr (hRC.2.1 k' hk'))
    have h1 := worldLedger_heap h hext1 hl1
    obtain ⟨⟨r2,self,heap2⟩,called,classRun,hext2,hw2,hcs2,hctx2,hkp2,ps',ob',hps',hres⟩ :=
      spec_imp_exists (class_root_ledger_spec (Wk := fun R => Wk R ∧ R ∈ U.reached T ∧ Sited w R ∧ ∀ p, WalkDem w (ToRoot R) p → p ∈ U.slots T) hn hf hw1 hcs1 (by rw [hctx]; exact hwalk T)
      (by rw [hctx]; exact gv_requestRep_ext (heapExtends_trans hext hext1) hreq)
      (by rw [hctx]; exact hsite) h1 hroot hex hwid'
      ⟨⟨hRC.1,hRC.2.2.2.2.1,sited_iff.mpr hex,(fund _ trace.tables hG).walk _ _ _ hl hf'⟩,hRC.2⟩ (hC.2.1 _ hG')
      (hC.2.2 _ hG') hroom (slots := classWalkSlots w) (guard := fun t _ => t = T)
      (fun _ _ _ => ⟨List.prefix_refl _, fun _ _ _ mem => .inl mem⟩) rfl)
    obtain ⟨hps', growth⟩ := hps'
    dsimp only at hext2 hw2 hcs2 hctx2 hkp2 hres
    have selectedCall : eval.query.world.World.class_root W heap1' root ⦃ r => r = (r2,self,heap2) ⦄ := by
      rw [called]
      exact (spec_ok _).mpr rfl
    step with selectedCall as ⟨observed,observedWorld,observedHeap,eqResult,eqWorld,eqHeap⟩
    subst observed observedWorld observedHeap
    have hhe2 := heapExtends_trans hext (heapExtends_trans hext1 hext2)
    cases r2 with
    | Err q =>
      obtain ⟨h2, σ, hσ, hwd, hun⟩ := hres
      simp only [branch_err', bind_ok, from_residual_err', spec_ok]
      exact ⟨fun plan => ⟨⟨W,heap,cur,swaps,start,true,rfl,room plan,fun _ =>
        ⟨i4,path,segs,i5,_,frameCall,pathCall,readSegments hw hpath (cells_budget plan cells) segments,
          hi5,firstCall,s1,root,heap1',_,self,heap2,borrow,
          Machine.GlobalBytes.pathBuilt intern (cells_budget plan (ledger_cells hl1 hw1 hf.toStaticFits)),called,classRun plan,trivial⟩⟩,
        .suspend called (classRun plan)⟩,hhe2, hw2, hcs2, hctx2.trans hctx, cpost_of_keepsF (keepsF_trans hkp hkp2), ps', T, ob',
        hps.trans hps', trace.tables, hG, h2, π, start.val, len.val, σ, ps, trace, hps', hf',
        ⟨⟨W,heap1',root,h1.rep,hroot,called⟩,h2.rep.table.2.1,growth,sited_iff.mpr hex,hwd,hσ,hun⟩⟩
    | Ok val =>
      obtain ⟨h2, hval⟩ := hres
      have hL2 := ledger_load h2.ledger hw2 hf
      have h2 := h2.extendPlaces (U.slotsMono T _ (ins_prefix w T ((Place.path π).take len.val)))
      unfold wlR at hL2
      simp only [branch_ok', bind_ok]
      have hroot2 := heapExtends_path hext2 hroot
      have he12 := heapExtends_trans hext1 hext2
      have hcur2 := placeRep_mono (nodesMono_refl nodes) he12 hcur
      have hsw2 : SwapsRep heap2 swaps.val ks := swapsRep_mono he12 hsw
      have hs : Sited w ((Place.path π).take len.val) := sited_iff.mpr hex
      have selected := trace.select hf' hps' ⟨growth,nodes,wid,W,heap1',self,heap2,root,val,h1.rep,hroot,called,h2.rep,hval⟩ hs (fun _ => hbR)
      have hacc : MatAcc nodes (U.atMemo (ins w T ((Place.path π).take len.val))) (Kq P A N) w ks π := by
        intro a ha src k hk
        obtain ⟨l, r, cover⟩ := hacc a ha src k hk
        exact ⟨l, r, cover.extendMemo (ins_prefix w T _)⟩
      have cells2 := ledger_cells h2.ledger hw2
        (hf.current bound (ins w T ((Place.path π).take len.val))).toStaticFits
      have hRlen : ((Place.path π).take len.val).length = len.val := by simp; omega
      by_cases hrep : firstMet w (ins w T ((Place.path π).take len.val))
          ((Place.path π).take len.val) = (Place.path π).take len.val
      · have hvr : val = root := usize_ext (hw2.2.2.1 _ _ _ hval (by rw [hrep]; exact hroot2))
        subst hvr
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
        step with (with_call (Encode.path_segments_spec heap2 hw2 val _ hval)) as ⟨v7, nextCall, hv7, hv7l⟩
        have hv7len : (alloc.vec.Vec.len v7).val =
            (firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val)).length
            := by simpa using hv7.length_eq
        rw [hrep, hRlen] at hv7len
        rw [next_self hrep, hrep, hRlen] at selected
        have selected' : CanonPrefix w initial ps0 id ρ (ins w T ((Place.path π).take len.val)) ps'
            (alloc.vec.Vec.len v7).val π := by rw [hv7len]; exact selected
        refine ⟨fun plan => ⟨⟨W,heap,cur,swaps,start,true,rfl,room plan,fun _ =>
        ⟨i4,path,segs,i5,_,frameCall,pathCall,readSegments hw hpath (cells_budget plan cells) segments,
          hi5,firstCall,s1,val,heap1',_,self,heap2,borrow,
          Machine.GlobalBytes.pathBuilt intern (cells_budget plan (ledger_cells hl1 hw1 hf.toStaticFits)),called,classRun plan,.inl ⟨rfl,v7,
          readSegments hw2 hval (cells_budget plan cells2) nextCall⟩⟩⟩,
          .select called (classRun plan)⟩,⟨self, heap2, cur, swaps, alloc.vec.Vec.len v7, true, rfl, hhe2, hw2, hcs2,
          hctx2.trans hctx, keepsF_trans hkp hkp2, ps', ins w T ((Place.path π).take len.val),
          ob', π, ks, hps.trans hps', hG', h2, hcur2, hsw2, hcan, hok, selected',
          fun h => absurd h (by simp), by omega, by omega, by omega, hacc,
          lt_of_lt_of_le hρl (heapExtends_trans hext1 hext2).1.length_le⟩, ?_⟩
        · rw [hmeas]
          simp only [cmeasure, ↓reduceIte, pathLen_eq hcur2, hv7len]
          omega
      · have hvr : val ≠ root := by
          intro e
          subst e
          exact hrep (Lists.pathFun hval _ hroot2)
        simp only [bne_iff_ne, ne_eq, hvr, not_false_eq_true, ↓reduceIte]
        obtain ⟨⟨dd, hOne⟩, hWL, hBel⟩ := hswapF hrep
        obtain ⟨hRa, hRb, hOC, hRec⟩ := hSC hrep
        have hs2 : Stands nodes heap2 cur.frame.val :=
          Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hcur2.1⟩)))
        step with (with_call (all_below_spec hw2 cur.frame root hs2 hroot2
          (kidsFit_mono (kidsFit_of_small h64 hcs2 _) le_rfl (Nat.zero_le 2)))) as ⟨b, belowCall, below, hb⟩
        have hbt : b = true := hb.mpr (allBelow_of_oP hw2 hcur2 hbR)
        subst hbt
        simp only [massert, ↓reduceIte, bind_ok]
        have hksl := hsw.length_eq
        step with (with_call (alloc.vec.Vec.push_spec swaps ({ a := root, b := val } : eval.query.canon.Swap)
          (by omega))) as ⟨swaps2, pushed, hsws2⟩
        have hinc := Ren.incomparable hOne
        obtain ⟨hcovR, hKp⟩ := hOC heap2 cur.frame.val hw2 hcur2.1
        refine spec_bind (with_call (place_ledger_step (s := { a := root, b := val }) h64 (hf.current bound (ins w T ((Place.path π).take len.val))).toStaticFits h2.ledger hw2 hn
          h2.rep.renamer hcs2 hroot2 hval hinc hRa hRb hcur2 hKp hcovR (by omega))) ?_
        rintro ⟨cur2, r3, heap4⟩ ⟨placeCall,rename,hext4, hw4, hcs4, hr4, hcur4, hl4⟩
        have hval4 := heapExtends_path hext4 hval
        step with (with_call (Encode.path_segments_spec heap4 hw4 val _ hval4)) as ⟨v7, nextCall, hv7, hv7l⟩
        have hv7len : (alloc.vec.Vec.len v7).val =
            (firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val)).length
            := by simpa using hv7.length_eq
        rw [next_swap hrep] at selected
        have selected' : CanonPrefix w initial ps0 id ρ (ins w T ((Place.path π).take len.val)) ps'
            (alloc.vec.Vec.len v7).val (rP (swapK ((Place.path π).take len.val)
              (firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val))) π)
            := by rw [hv7len]; exact selected
        have hpath' : (Place.path (rP (swapK ((Place.path π).take len.val)
            (firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val)))
              π)).length = (alloc.vec.Vec.len v7).val + ((Place.path π).length - len.val) := by
          rw [path_rP, swap_one (List.take_prefix _ _), List.length_append, List.length_drop,
            hv7len, hRlen]
        have hsw4 : SwapsRep heap4 swaps2.val (ks ++ [((Place.path π).take len.val,
            firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val))]) := by
          rw [hsws2]
          exact List.rel_append (swapsRep_mono hext4 hsw2)
            (.cons ⟨heapExtends_path hext4 hroot2, hval4⟩ .nil)
        have hm' : (Place.path (rP (swapK ((Place.path π).take len.val)
            (firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val)))
              π)).length - (alloc.vec.Vec.len v7).val = (Place.path π).length - len.val := by
          rw [hpath']; omega
        have hks4 : (ks ++ [((Place.path π).take len.val,
            firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val))]).length
            ≤ (Place.path ρ).length - ((Place.path π).length - len.val) := by
          simp only [List.length_append, List.length_singleton]
          omega
        have hacc4 := matAcc_snoc E hacc (π := π) (R := (Place.path π).take len.val)
          (R' := firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val))
          ⟨⟨dd, hOne⟩, hWL, by rw [← hcan] at hBel ⊢; exact hBel, trivial⟩ hRa hRb hRec
        have cells4 := ledger_cells hl4 hw4
          (hf.current bound (ins w T ((Place.path π).take len.val))).toStaticFits
        have outRoom (plan : P.queryRoom A N ≤ roomCap) : Lemma.Machine.GraphRoom swaps2.val.length 16 := by
          have := cells_budget plan cells
          rw [hsws2,List.length_append,List.length_singleton]
          exact Lemma.Machine.graphRoom (by unfold Lemma.Link.VecFits Lemma.Link.isizeMax; omega) (by decide)
        refine ⟨fun plan => ⟨⟨W,heap,cur,swaps,start,true,rfl,room plan,fun _ =>
        ⟨i4,path,segs,i5,_,frameCall,pathCall,readSegments hw hpath (cells_budget plan cells) segments,
          hi5,firstCall,s1,root,heap1',_,self,heap2,borrow,
          Machine.GlobalBytes.pathBuilt intern (cells_budget plan (ledger_cells hl1 hw1 hf.toStaticFits)),called,classRun plan,.inr ⟨hvr,
          ⟨nodes,_,hw2,hs2,hroot2,cells_budget plan cells2,belowCall,below⟩,
          swaps2,cur2,r3,heap4,v7,pushed,outRoom plan,placeCall,rename,
          readSegments hw4 hval4 (cells_budget plan cells4) nextCall⟩⟩⟩,
          .rename called (classRun plan) rename⟩,⟨{ self with renamer := r3 }, heap4, cur2, swaps2, alloc.vec.Vec.len v7, true, rfl,
          heapExtends_trans hhe2 hext4, hw4, hcs4, hctx2.trans hctx,
          keepsF_trans hkp (keepsF_trans hkp2 (keepsF_same rfl rfl rfl rfl rfl rfl rfl rfl)), ps',
          ins w T ((Place.path π).take len.val), ob', rP (swapK ((Place.path π).take len.val)
            (firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val))) π,
          ks ++ [((Place.path π).take len.val,
            firstMet w (ins w T ((Place.path π).take len.val)) ((Place.path π).take len.val))],
          hps.trans hps', hG',
          ⟨worldRep_renamer (worldRep_mono hext4 h2.rep) hr4, hl4,
            decCover_grown h2.mat hext4 (List.prefix_refl _) (grown_renamer self r3),
            famInv_same (famInv_mono h2.fams h2.rep.finishedLen hext4 (List.prefix_refl _)) rfl rfl
              rfl⟩, hcur4, hsw4,
          by rw [canonOf_snoc, hcan], swapsOk_snoc ks _ ρ hok ⟨⟨dd, hOne⟩, hWL, by rw [hcan]; exact hBel⟩,
          selected', fun h => absurd h (by simp), by rw [hpath']; omega, by rw [hm']; omega,
          by rw [hm']; exact hks4, hacc4,
          lt_of_lt_of_le hρl (heapExtends_trans (heapExtends_trans hext1 hext2) hext4).1.length_le⟩,
          ?_⟩
        · rw [hmeas]
          simp only [cmeasure, ↓reduceIte, pathLen_eq hcur4, hpath']
          omega

/-- **The last turn of the loop of `canonicalize` in the ledger**: no root is after `start`, so the
place is canonical (`Done`); `id` of it (a place of the universe), then `ρ` decided as it with its
swaps covered (`DecCover`: `materialize` undoes them), and it decided as itself if it was not. -/
theorem canon_end_ledger (hn : WfExprs nodes) {w : World} {wid : Bool} {Dr : Place → Nat} (hf : StaticFits P A N U Dr heap1)
    {G : List Key → Prop} {ρ : Place} {initial : List Key}
    (hM : CanonModel w wid G ρ) (bound : SlotBound P A N U)
    (fund : ∀ t, initial <+: t → G t → CanonFunds U w t ρ)
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {rs : Runs}
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    {id : Usize} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {cur : eval.outcome.Place}
    {swaps : alloc.vec.Vec eval.query.canon.Swap} {start : Usize}
    (hI : CInvL nodes P A N U heap1 w wid G ρ W0 heap0 ps0 initial id rs W heap cur swaps start false) :
    eval.query.world.World.canonicalize_loop.body id W.ctx.program W.ctx.annotations
      W.ctx.tables W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps
      W.finished W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths
      W.globals W.global_sets heap cur swaps start false ⦃ r =>
      match r with
      | .done y => CPostL nodes P A N U heap1 w wid G ρ id W0 heap0 ps0 initial rs y
      | .cont _ => False ⦄ := by
  obtain ⟨hext, hw, hcs, hctx, hkp, ps, T, ob, π, ks, hps, hG, h, hcur, hsw, hcan, hok, trace,
    hroots, hst, hm, hks, hacc, -⟩ := hI
  have stopped : CanonEnd w initial ρ T ps π := ⟨_,_,_,trace,hroots rfl⟩
  have hd := stopped.done
  have hcc := hM.2 T π hG hd
  have hS1 := Hcells_le_S (P := P) (A := A) (N := N)
  unfold eval.query.world.World.canonicalize_loop.body
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hf := hf.current bound T
  have funds := fund T trace.tables hG
  have slot := funds.endpoint π hd
  step with world_id_ledger_spec hf hn hw h hcur slot (by omega) as
    ⟨c, W1, ps2, hps2, hc2, h1, hpad, hpre⟩
  have hkpad := keepsF_padded hpad
  obtain ⟨t, cc, ss, f, wt, a, rfl, hcc', hss', -⟩ := hpad
  have hid2 : ps2[id.val]? = some ρ :=
    getElem?_of_prefix hpre trace.slots.2
  have hidl : id.val < cc.val.length := by
    rw [show cc.val.length = ps2.length from h1.rep.canonLen]
    exact (List.getElem?_eq_some_iff.mp hid2).1
  have hidl' : id.val < ss.val.length := by
    rw [show ss.val.length = ps2.length from h1.rep.swapsLen]
    exact (List.getElem?_eq_some_iff.mp hid2).1
  have hcl : c.val < cc.val.length := by
    rw [show cc.val.length = ps2.length from h1.rep.canonLen]
    exact (List.getElem?_eq_some_iff.mp hc2).1
  have hssl : ss.val.length = cc.val.length := by
    rw [show cc.val.length = ps2.length from h1.rep.canonLen,
      show ss.val.length = ps2.length from h1.rep.swapsLen]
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
  have hks' : ks.length ≤ (Place.path ρ).length := by omega
  have hS : (alloc.vec.Vec.set ss id swaps).val = ss.val.set id.val swaps :=
    alloc.vec.Vec.set_val_eq _ _ _
  have hC1id : (cc.val.set id.val (some c))[id.val]? = some (some c) :=
    List.getElem?_set_self hidl
  have hcov : c.val ≠ id.val → ∀ a0, ARec.Rep w π a0 → InverseSource w π a0 → MatCover nodes ((U.current T).atMemo T) (Kq P A N) ks a0 :=
    fun _ a0 ha0 src => ⟨hacc a0 ha0 src, funds.images π ks hd hcan hok a0 ha0 src.reach⟩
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
      cpost_keeps (keepsF_trans hkp hkpad)
        (keeps_decide h1.rep hid2 hc2 hd (keepsR_refl _) hC rfl rfl rfl rfl rfl rfl rfl rfl) rfl,
      ps2, T, ob, hps.trans hpre, trace.tables, hG, ⟨worldRep_decide h1.rep hid2 hc2 hd hcc hsw
      hcan hok hks' hC hS, { h1.ledger with },
      decCover_decide h1.mat hc2 hidl hsw hcov hC hS hssl,
      famInv_keepsCanon h1.fams h1.rep rfl rfl
        (keeps_decide h1.rep hid2 hc2 hd (keepsR_refl _) hC rfl rfl rfl rfl rfl rfl rfl rfl)⟩,
      π, c, ps, start.val, trace, hpre, hps2, hroots rfl, ?_, hc2⟩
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
      cpost_keeps (keepsF_trans hkp hkpad)
        (keeps_decide h1.rep hid2 hc2 hd (keepsR_refl _) hC rfl rfl rfl rfl rfl rfl rfl rfl) rfl,
      ps2, T, ob, hps.trans hpre, trace.tables, hG, ⟨worldRep_decide h1.rep hid2 hc2 hd hcc hsw
      hcan hok hks' hC hS, { h1.ledger with },
      decCover_decide h1.mat hc2 hidl hsw hcov hC hS hssl,
      famInv_keepsCanon h1.fams h1.rep rfl rfl
        (keeps_decide h1.rep hid2 hc2 hd (keepsR_refl _) hC rfl rfl rfl rfl rfl rfl rfl rfl)⟩,
      π, c, ps, start.val, trace, hpre, hps2, hroots rfl, ?_, hc2⟩
    show (alloc.vec.Vec.set cc id (some c)).val[id.val]? = _
    rw [alloc.vec.Vec.set_val_eq, hC1id]

/-- **`World::canonicalize` in the ledger** of the place `ρ` of `id`: the loop of the model from
`ρ`; it decides `ρ` as the place the loop of the model ends at (`Done`), or gives a place on the
walk to the root met at a state of it. The world keeps its ledger: what the loop makes is covered
by the premises `CanonCover` (the model, layer 9) and `WalkLedger` (layer 5); the room is
`4 * S + 2 ≤ Usize.max`. -/
theorem canonicalize_ledger_spec (hn : WfExprs nodes) {w : World} {A' : Annotations} {L : Limits}
    (E : Demand.Env w A' L) {wid : Bool} {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : StaticFits P A N U Dr heap1) {Wk : Key → Prop} {G : List Key → Prop} {ρ : Place} {T : List Key}
    (hM : CanonModel w wid G ρ) (hC : CanonCover nodes P A N U w Wk G ρ) (bound : SlotBound P A N U)
    (fund : ∀ t, T <+: t → G t → CanonFunds U w t ρ)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {rs : Runs} {ob : List SObj}
    (hwalk : CurrentWalk nodes P A N U heap1 W.ctx w wid Wk)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hsite : SiteSpec nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WorldLedger nodes P A N (U.current T) heap1 heap W w wid ps T rs ob) (hG : G T) {id : Usize}
    (hid : ps[id.val]? = some ρ) (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.canonicalize W heap id ⦃ q =>
      (P.queryRoom A N ≤ roomCap → CanonRun P A N W heap id q) ∧
      CPostL nodes P A N U heap1 w wid G ρ id W heap ps T rs q ⦄ := by
  unfold eval.query.world.World.canonicalize
  step with (with_call (canon_input_spec h.rep.table hid T w)) as ⟨cur, initialCall, hcur, hcurt, beginAt, selection⟩
  unfold eval.query.world.World.canonicalize_loop
  refine spec_mono (plannedHistory (P.queryRoom A N ≤ roomCap) (cmeasure nodes)
    (inv := fun x => ∃ W' heap' cur' swaps' start' more', x = ctup W' heap' cur' swaps' start' more' ∧
      CInvL nodes P A N U heap1 w wid G ρ W heap ps T id rs W' heap' cur' swaps' start' more')
    (CPostL nodes P A N U heap1 w wid G ρ id W heap ps T rs)
    (visitBody id) (CanonFrame P A N)
    (ctup W heap cur (alloc.vec.Vec.new _) 0#usize true) ?_ ?_) ?_
  · rintro x ⟨W', heap', cur', swaps', start', more', rfl, hI⟩
    dsimp only [ctup]
    cases more' with
    | true =>
      refine spec_mono (canon_turn_ledger hn E h64 hf hM hC bound fund hwalk hreq hsite hroom id hI) ?_
      rintro (y | x') hr
      · exact hr
      · dsimp only [ctup] at hr
        exact hr
    | false =>
      refine spec_mono (canon_end_ledger hn hf hM bound fund hroom hI) ?_
      rintro (y | y) hy
      · exact hy.elim
      · refine ⟨fun plan => ?_,hy⟩
        obtain ⟨-,wf,-,-,-,ps1,T1,ob1,π,ks,-,-,state,-,sw,-,-,-,-,-,-,k,-,lt⟩ := hI
        have := cells_budget plan (ledger_cells state.ledger wf (hf.current bound T1).toStaticFits)
        have := sw.length_eq
        exact ⟨⟨W',heap',cur',swaps',start',false,rfl,
          Lemma.Machine.graphRoom (by unfold Lemma.Link.VecFits Lemma.Link.isizeMax; omega) (by decide),
          fun bad => by cases bad⟩,.finish⟩
  · refine ⟨W, heap, cur, alloc.vec.Vec.new eval.query.canon.Swap, 0#usize, true, rfl,
      heapExtends_refl heap, hw, hcs, rfl, keepsF_refl W, ps, T, ob, ρ, [],
      List.prefix_refl _, hG, h, hcur, .nil, rfl, trivial, beginAt, fun h => absurd h (by simp),
      by simp, by simp, by simp, matAcc_nil _ w ρ, placeRep_path_lt hw hcur⟩
  · rintro t ⟨run,post⟩
    exact ⟨fun plan => ⟨cur,initialCall,run plan⟩,post⟩

end Canon

end Lemma.Link.QueryWorld
