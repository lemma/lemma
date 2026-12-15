module
public import Proofs.Query.RoomLedgerWalkGlobChildren
public import Proofs.Query.RoomLedgerWalkGlobClass
public import Proofs.Encode.IntakeKey

/-! The room of the walks, route B, layer 5 (rw-run-4, job 2): **`World::canonical_child` in the
ledger** (`canonical_child_L`, the port of `canonical_child_spec`).

When the child makes a root deeper than the innermost root of its parent, `class_root` meets it
(`global_class_at`, the table grows by that root), and `make_instance` interns the argument-free
row at the first root of its class; `path_of` makes the keys of the edge: the root and `from`
are prefixes of the child's key, which the heap holds, and `rel` is new (its prefixes covered). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.RoomCount

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap}

/-- **`path_of` in the world ledger**: the key of the parts, whose prefixes the heap does not hold
are objects of the universe or charged against the table. -/
theorem path_of_WL {images : Finset Place} {w : World} {wid : Bool} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} {rs : Runs} {ob : List SObj}
    (h : WorldLedger nodes P A N U heapB heap W w wid ps T rs ob U.places images) (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) (segs : Slice eval.heap.Seg) (k : Key)
    (hs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + segs.val.length < Usize.max)
    (hU : ∀ k', k' <+: k → (∀ i, ¬ PathRep heap i k') →
      SObj.key k' ∈ U.obj ∨ SObj.key k' ∈ U.robj T) :
    eval.query.canon.path_of heap segs ⦃ r => HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧
      CellsSmall r.2 ∧ PathRep r.2 r.1.val k ∧
      ∃ ob', WorldLedger nodes P A N U heapB r.2 W w wid ps T rs ob' U.places images ⦄ := by
  refine spec_mono (spec_and (path_of_new_spec heap hw segs k hs hroom)
    (path_of_small_spec heap hw segs k hs hroom)) ?_
  rintro ⟨p, heap'⟩ ⟨⟨he, hw', hp, -, -, hn⟩, -, -, -, -, hsm⟩
  obtain ⟨ks, -, hl'⟩ := ledger_newPrefixesR h.ledger hw' he hn hU
  exact ⟨he, hw', hsm hcs, hp, _, worldLedger_heap h he hl'⟩

/-- The prefixes of a key the heap holds are held. -/
theorem held_prefix {heap : eval.heap.Heap} {i : Nat} {k : Key} (hp : PathRep heap i k) {k' : Key}
    (hk : k' <+: k) : ∃ j, PathRep heap j k' := by
  obtain ⟨t, rfl⟩ := hk
  obtain ⟨q, hq⟩ := Encode.pathRep_prefixes hp k'.length (by simp)
  exact ⟨q, by simpa using hq⟩

/-- **What the ledger needs of a root `R` that the global walk meets from the table `T`** at the
child `I` (`canonical_child`): the table with it is good and the exact walk is covered at `T` (`RootCover`),
the table at most `Sw` long and its objects charged at most `Hpath + Hglob`
(`global_class_at`), and its representative instance charged against the post-table. -/
def ChildRootCover (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (w : World) (T : List Key) (I : Instance) (R : Key) : Prop :=
  GoodMet w (ins w T R) ∧ RootCover U w (WalkCoverAt U w T) T R ∧ (ins w T R).length ≤ Sw P A N ∧
    (U.robj (ins w T R)).card ≤ objectRoom P A N ∧
    SObj.inst (.mk I.definition (firstMet w (ins w T R) R) []) ∈ U.robj (ins w T R)

/-- **What the ledger needs of a child `I` of the instance at `Kp`** under the table `T`
(`canonical_child`, rw-run-7: what the Rust interns). Only when the innermost root `cb` of the
child is deeper than the innermost root `pb` of its parent does `canonical_child` make keys: the
root `I.path.take cb` met (`ChildRootCover`), and the key `rel = segs[pb..cb]`, whose prefixes are
objects of the universe or charged against the table. -/
def GlobCoverAt (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (w : World) (d l : Nat) (T : List Key) (Kp : Key)
    (I : Instance) : Prop :=
  ∀ pb cb, Innermost Kp pb → Innermost I.path cb → pb < cb →
    GlobalRootAt w d l T (I.path.take cb) →
    ChildRootCover P A N U w T I (I.path.take cb) ∧
    ∀ k', k' <+: (I.path.drop pb).take (cb - pb) → k' ≠ [] →
      SObj.key k' ∈ U.obj ∨ SObj.key k' ∈ U.robj T

/-- **What `canonical_child` gives in the world ledger** (the post of `canonical_child_spec` with
the ledger for the bound of the load): the table grows by at most the root met. -/
def CChildPostL (images : Finset Place) (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (heapB : eval.heap.Heap) (w : World) (wid : Bool) (d l : Nat) (rs : Runs)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (Kp : Key) (I : Instance)
    (r : core.result.Result (Usize × Option (Usize × Usize × Usize)) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap) : Prop :=
  HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧ CellsSmall r.2.2 ∧ r.2.1.ctx = W.ctx ∧
    KeepsF W r.2.1 ∧
    ∃ ps' T' ob', ps <+: ps' ∧ T <+: T' ∧ WalkAlloc w d l [] T' ps ps' ∧ (T' = T ∨ ∃ R, GlobalRootAt w d l T R ∧ T' = ins w T R) ∧
      WorldLedger nodes P A N U heapB r.2.2 r.2.1 w wid ps' T' rs ob' U.places images ∧
      match r.1 with
      | .Ok x => ChildOut nodes w T' Kp I r.2.2 x
      | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ (∃ R, GlobalRootAt w d l T' R ∧ WalkDem w (ToRoot R) σ) ∧ Unfin r.2.1 ps' σ

/-- Global children can recall operands, select classes or leave all
three indices unchanged. Only calls that actually returned are joined. -/
inductive CanonChanges : CanonIndices → CanonIndices → Prop
  | refl {a} : CanonChanges a a
  | reads {a b} : FundedReads a b → CanonChanges a b
  | select {W : eval.query.world.World} {h root r V hv} :
      W.class_root h root = ok (r,V,hv) → ClassTrace RootRun W h root →
      CanonChanges (indices W) (indices V)
  | trans {a b c} : CanonChanges a b → CanonChanges b c → CanonChanges a c

abbrev ChildAnswer := core.result.Result (Usize × Option (Usize × Usize × Usize)) eval.outcome.Place ×
  eval.query.world.World × eval.heap.Heap

def EdgePaths (segs : alloc.vec.Vec eval.heap.Seg) (pb cb : Usize)
    (h : eval.heap.Heap) (fr rel : Usize) (last : eval.heap.Heap) :=
  ∃ first mid tail,
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice eval.heap.Seg)
      segs {«end» := pb} = ok first ∧ Machine.GlobalBytes.PathBuilt h first fr mid ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice eval.heap.Seg)
      segs {start := pb,«end» := cb} = ok tail ∧ Machine.GlobalBytes.PathBuilt mid tail rel last

def ChildFinish (segs : alloc.vec.Vec eval.heap.Seg) (pb cb child root : Usize)
    (r : core.result.Result Usize eval.outcome.Place × eval.query.world.World × eval.heap.Heap)
    (q : ChildAnswer) : Prop :=
  match r.1 with
  | .Err p => q = (.Err p,r.2)
  | .Ok val => ∃ c h fr rel, q = (.Ok (c,some (fr,rel,val)),r.2.1,q.2.2) ∧
      ((val = root ∧ c = child ∧ h = r.2.2) ∨
        (val ≠ root ∧ ∃ d args, r.2.2.cells.val[child.val]? = some (.Instance d root args) ∧
          args.len = 0#usize ∧ Machine.GlobalBytes.EmptyInstance r.2.2 d val c h)) ∧
      EdgePaths segs pb cb h fr rel q.2.2

/-- The borrowed prefix only exists for a new root. The class lookup may
itself stop at a missing operand. -/
def ChildCanon (work : RootWork) (W : eval.query.world.World) (h : eval.heap.Heap)
    (parent child : Usize) (q : ChildAnswer) : Prop :=
  ∃ ip segs v pb cb, eval.cells.instance_path h child = ok ip ∧
    SegmentSpace h ip segs ∧ SegmentSpace h parent v ∧
    eval.query.canon.innermost_root v.deref = ok pb ∧
    eval.query.canon.innermost_root segs.deref = ok cb ∧
    ((cb ≤ pb ∧ q = (.Ok (child,none),W,h)) ∨ (¬ cb ≤ pb) ∧ ∃ pre root h1 r,
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice eval.heap.Seg)
        segs { «end» := cb } = ok pre ∧
      Machine.GlobalBytes.PathBuilt h pre root h1 ∧ W.class_root h1 root = ok r ∧
      ClassTrace work W h1 root ∧ ChildFinish segs pb cb child root r q)

/-- **`World::canonical_child` in the ledger** at the path `Kp` of a canonical instance of the
global walk of the member `l` of `d` and a child `I` one part below it that `AInstanceAt` reaches at
a sited key on the way to a unit named by the shape of the member. -/
theorem canonical_child_L {images : Finset Place} (hn : WfExprs nodes) {w : World} {A' : Annotations} {L : Limits}
    (E : Demand.Env w A' L) {wid : Bool} {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) {d l : Nat}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {rs : Runs} {ob : List SObj}
    (hc : WCtx nodes W.ctx w)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hsite : SiteSpec nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WorldLedger nodes P A N U heapB heap W w wid ps T rs ob U.places images)
    (hReach : wid = true → WorldCheck w A' (Reach w))
    {parent child : Usize} {Kp : Key} {I : Instance} {rs' : List Place}
    (hp : PathRep heap parent.val Kp) (hi : InstanceRep nodes heap child.val I)
    (hai : AInstanceAt w I.path I rs') (hsI : Sited w I.path)
    (hstep : (∃ n, I.path = Kp ++ [.application n]) ∨ ∃ l j, I.path = Kp ++ [.label l, .position j])
    (hfxP : ∀ n, RootAt Kp n →
      T.find? (fun y => decide (SameKey w (Kp.take n) y)) = some (Kp.take n))
    (hnamed : ∃ f, NamedUnit w d l f ∧ ToUnit f.1 I.path)
    (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max)
    (hcov : GlobCoverAt P A N U w d l T Kp I) (allowed : ∀ p ∈ U.places, p ∈ ps ∨ GlobalDem w d l p ∨ GlobalRead w d l p) :
    eval.query.world.World.canonical_child W heap parent child ⦃ r =>
      (P.queryRoom A N ≤ roomCap → ChildCanon RootRun W heap parent child r ∧
        CanonChanges (indices W) (indices r.2.1)) ∧
      CChildPostL images nodes P A N U heapB w wid d l rs W heap ps T Kp I r ⦄ := by
  have hL := ledger_load h.ledger hw hf
  unfold wlR at hL
  have hS1 := Hcells_le_S (P := P) (A := A) (N := N)
  have hroom4 : 4 * S P A N + 2 ≤ Usize.max := by omega
  unfold eval.query.world.World.canonical_child
  step with (with_call (gv_instance_path hi)) as ⟨ip, ipCall, hip⟩
  step with (with_call (Encode.path_segments_spec heap hw ip _ hip)) as ⟨segs, childSegs, hsegs, hsegl⟩
  step with (with_call (Encode.path_segments_spec heap hw parent _ hp)) as ⟨v, parentSegs, hv, hvl⟩
  have hIl : I.path.length < heap.cells.val.length :=
    lt_of_le_of_lt (pathRep_length_le hw hip) hip.lt
  have hKl : Kp.length < heap.cells.val.length :=
    lt_of_le_of_lt (pathRep_length_le hw hp) hp.lt
  have hv' : List.Forall₂ SegRep (alloc.vec.Vec.deref v).val Kp := by
    simpa [alloc.vec.Vec.deref] using hv
  have hsegs' : List.Forall₂ SegRep (alloc.vec.Vec.deref segs).val I.path := by
    simpa [alloc.vec.Vec.deref] using hsegs
  have hvlen := hv.length_eq
  have hslen := hsegs.length_eq
  step with (with_call (innermost_root_spec hv' (by simp [alloc.vec.Vec.deref]; omega))) as
    ⟨pb, pbCall, hpb0, hpb1, hpb2⟩
  step with (with_call (innermost_root_spec hsegs' (by simp [alloc.vec.Vec.deref]; omega))) as
    ⟨cb, cbCall, hcb0, hcb1, hcb2⟩
  have hpbI : Innermost Kp pb.val := innermost_of_spec hpb0 hpb1 hpb2
  have hcbI : Innermost I.path cb.val := innermost_of_spec hcb0 hcb1 hcb2
  have buffers (plan : P.queryRoom A N ≤ roomCap) :
      SegmentSpace heap ip segs ∧ SegmentSpace heap parent v := by
    have cap := cells_budget plan (ledger_cells h.ledger hw hf.toStaticFits)
    obtain ⟨a,ea,paid,-⟩ := spec_imp_exists (segmentSpace hw hip cap)
    obtain ⟨b,eb,paid',-⟩ := spec_imp_exists (segmentSpace hw hp cap)
    cases Result.ok_injective (ea.symm.trans childSegs)
    cases Result.ok_injective (eb.symm.trans parentSegs)
    exact ⟨paid,paid'⟩
  by_cases hle : cb ≤ pb
  · simp only [hle, ↓reduceIte]
    rw [spec_ok]
    refine ⟨fun plan => ⟨⟨ip,segs,v,pb,cb,ipCall,(buffers plan).1,(buffers plan).2,pbCall,cbCall,.inl ⟨hle,rfl⟩⟩,.refl⟩,
      heapExtends_refl _, hw, hcs, rfl, keepsF_same rfl rfl rfl rfl rfl rfl rfl rfl, ps, T,
      ob, List.prefix_refl _, List.prefix_refl _, (fun _ mem => .inl mem), Or.inl rfl, h, pb.val, cb.val, hpbI, hcbI,
      fun _ => ⟨rfl, hi⟩, fun h' => by have : cb.val ≤ pb.val := hle; omega⟩
  · have hlt : pb.val < cb.val := by
      have : ¬ cb.val ≤ pb.val := hle
      omega
    simp only [hle, ↓reduceIte]
    obtain ⟨hrR, hcbl, hsh⟩ := child_root hstep hpbI hcbI hlt
    obtain ⟨f, hfn, hu⟩ := hnamed
    have hGR : GlobalRootAt w d l T (I.path.take cb.val) :=
      ⟨f, I.path, I, rs', cb.val, hfn, hai, hsI, hrR, hu, fun n' hn' hlt' => by
        obtain ⟨hk, he⟩ := hsh n' hn' hlt'
        rw [he]
        exact hfxP n' hk, rfl⟩
    have hcovC := hcov pb.val cb.val hpbI hcbI hlt hGR
    obtain ⟨-, hcovR0, hTl, hrc, hinst⟩ := hcovC.1
    obtain ⟨⟨dd, hIsR⟩, -, -⟩ := globalRoot_good E hai hsI hrR
    have hex : ∃ dd, w.ctx.evidence.site (Demand.zeroToOne (I.path.take cb.val)) = some dd :=
      ⟨dd, isRoot_site E hIsR⟩
    have hwid : wid = true → ∀ dd', w.ctx.evidence.site (Demand.zeroToOne (I.path.take cb.val)) =
        some dd' → Ren.Reached w (I.path.take cb.val) dd' := by
      intro hwd dd' hsd
      obtain ⟨dd'', hR'', hre⟩ := ((aInst_hold E (hReach hwd) hai hsI).1.holds).2.2 cb.val hrR
      have e := (isRoot_site E hR'').symm.trans hsd
      cases e
      exact hre
    step with (with_call (alloc.vec.Vec.index_RangeTo_spec segs { «end» := cb } (by simp; omega))) as
      ⟨s2, prefixCall, hs2v, hs2l⟩
    have hs2 : List.Forall₂ SegRep s2.val (I.path.take cb.val) := by
      rw [hs2v]
      simpa [List.slice] using List.forall₂_take cb.val hsegs
    have hs2len : s2.val.length = cb.val := by simpa using hs2l
    refine spec_bind (with_call (path_of_WL h hw hcs s2 _ hs2 (by omega) (fun k' hk' hno => ?_))) ?_
    · obtain ⟨j, hj⟩ := held_prefix hip (hk'.trans (List.take_prefix _ _))
      exact absurd hj (hno j)
    rintro ⟨root, heap1⟩ ⟨pathCall,hext1, hw1, hcs1, hroot, ob1, h1⟩
    simp only at hext1 hw1 hcs1 hroot h1 ⊢
    step with (with_call (global_class_at E h64 hf hn hc hw1 hcs1 (gv_requestRep_ext hext1 hreq) hsite h1
      hGR hroot hex hwid hcovR0 hTl hrc hroom4 allowed)) as
      ⟨r2, self, heap2, classCall, classRun, hext2, hw2, hcs2, hctx2, hkp2, ps', ob', hps', newSlots, hres⟩
    have hhe2 := heapExtends_trans hext1 hext2
    have paid (plan : P.queryRoom A N ≤ roomCap) {q : ChildAnswer}
        (finish : ChildFinish segs pb cb child root (r2,self,heap2) q) :
        ChildCanon RootRun W heap parent child q := by
      exact ⟨ip,segs,v,pb,cb,ipCall,(buffers plan).1,(buffers plan).2,pbCall,cbCall,
        .inr ⟨hle,s2,root,heap1,_,prefixCall,
          Machine.GlobalBytes.pathBuilt pathCall (cells_budget plan (ledger_cells h1.ledger hw1 hf.toStaticFits)),
          classCall,classRun plan,finish⟩⟩
    have change (plan : P.queryRoom A N ≤ roomCap) : CanonChanges (indices W) (indices self) :=
      .select classCall (classRun plan)
    cases r2 with
    | Err q =>
      obtain ⟨h2, σ, hσ, hwd, hun⟩ := hres
      simp only [branch_err', bind_ok, from_residual_err']
      rw [spec_ok]
      exact ⟨fun plan => ⟨paid plan rfl,change plan⟩,hhe2, hw2, hcs2, hctx2, hkp2, ps', T, ob', hps', List.prefix_refl _, newSlots, Or.inl rfl,
        h2, σ, hσ, ⟨_, hGR, hwd⟩, hun⟩
    | Ok val =>
      obtain ⟨h2, hval⟩ := hres
      simp only [branch_ok', bind_ok]
      set T' := ins w T (I.path.take cb.val) with hT'
      have hinsT : T <+: T' := ins_prefix w T (I.path.take cb.val)
      have hroot2 := heapExtends_path hext2 hroot
      have hpbl : pb.val ≤ cb.val := by omega
      have hcbs : cb.val ≤ segs.val.length := by
        have := hrR.le_length
        omega
      have hip2 := heapExtends_path hhe2 hip
      -- the edge: the paths of the parts up to `pb` and from `pb` to `cb`
      have edge : ∀ (W3 : eval.query.world.World) (heap3 : eval.heap.Heap) (ob3 : List SObj)
          (c : Usize), HeapExtends heap heap3 → WfHeap nodes heap3 → CellsSmall heap3 →
          WorldLedger nodes P A N U heapB heap3 W3 w wid ps' T' rs ob3 U.places images →
          ∀ (Q : eval.heap.Heap → Usize → Usize → Prop),
          (∀ heap6 fr rel ob6, HeapExtends heap3 heap6 → WfHeap nodes heap6 → CellsSmall heap6 →
            PathRep heap6 fr.val (I.path.take pb.val) →
            PathRep heap6 rel.val ((I.path.drop pb.val).take (cb.val - pb.val)) →
            WorldLedger nodes P A N U heapB heap6 W3 w wid ps' T' rs ob6 U.places images → Q heap6 fr rel) →
          (do
            let s3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              eval.heap.Seg) segs { «end» := pb }
            let (fr, heap4) ← eval.query.canon.path_of heap3 s3
            let s4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              eval.heap.Seg) segs { start := pb, «end» := cb }
            let (rel, heap5) ← eval.query.canon.path_of heap4 s4
            ok (core.result.Result.Ok (c, some (fr, rel, val)), W3, heap5) :
            Result ((core.result.Result (Usize × Option (Usize × Usize × Usize))
              eval.outcome.Place) × eval.query.world.World × eval.heap.Heap)) ⦃ r =>
            ∃ heap6 fr rel, r = (core.result.Result.Ok (c, some (fr, rel, val)), W3, heap6) ∧
              (P.queryRoom A N ≤ roomCap → EdgePaths segs pb cb heap3 fr rel heap6) ∧ Q heap6 fr rel ⦄ := by
        intro W3 heap3 ob3 c he3 hw3 hcs3 h3 Q hQ
        have hL3 := ledger_load h3.ledger hw3 hf
        unfold wlR at hL3
        have hip3 := heapExtends_path he3 hip
        step with (with_call (alloc.vec.Vec.index_RangeTo_spec segs { «end» := pb } (by simp; omega))) as
          ⟨s3, first, hs3v, hs3l⟩
        have hs3 : List.Forall₂ SegRep s3.val (I.path.take pb.val) := by
          rw [hs3v]
          simpa [List.slice] using List.forall₂_take pb.val hsegs
        have hs3len : s3.val.length = pb.val := by simpa using hs3l
        refine spec_bind (with_call (path_of_WL h3 hw3 hcs3 s3 _ hs3 (by omega) (fun k' hk' hno => ?_))) ?_
        · obtain ⟨j, hj⟩ := held_prefix hip3 (hk'.trans (List.take_prefix _ _))
          exact absurd hj (hno j)
        rintro ⟨fr, heap4⟩ ⟨build3,hext4, hw4, hcs4, hfr, ob4, h4⟩
        simp only at hext4 hw4 hcs4 hfr h4 ⊢
        have hL4 := ledger_load h4.ledger hw4 hf
        unfold wlR at hL4
        step with (with_call (alloc.vec.Vec.index_Range_spec segs { start := pb, «end» := cb } (by simp; omega)
          (by simp; omega))) as ⟨s4, tail, hs4v, hs4l⟩
        have hs4 : List.Forall₂ SegRep s4.val ((I.path.drop pb.val).take (cb.val - pb.val)) := by
          rw [hs4v]
          simpa [List.slice] using List.forall₂_take (cb.val - pb.val) (List.forall₂_drop pb.val hsegs)
        have hs4len : s4.val.length = cb.val - pb.val := by simpa using hs4l
        refine spec_bind (with_call (path_of_WL h4 hw4 hcs4 s4 _ hs4 (by omega) (fun k' hk' hno => ?_))) ?_
        · have hk0 : k' ≠ [] := by
            rintro rfl
            exact hno 0 (PathRep.nil hw4.1)
          rcases hcovC.2 k' hk' hk0 with h' | h'
          · exact Or.inl h'
          · exact Or.inr (U.robjMono T T' hinsT h')
        rintro ⟨rel, heap5⟩ ⟨build4,hext5, hw5, hcs5, hrel, ob5, h5⟩
        simp only [uncurry_apply_pair] at hext5 hw5 hcs5 hrel h5 ⊢
        rw [spec_ok]
        exact ⟨heap5, fr, rel, rfl, fun plan =>
          ⟨s3,heap4,s4,first,
            Machine.GlobalBytes.pathBuilt build3 (cells_budget plan (ledger_cells h4.ledger hw4 hf.toStaticFits)),
            tail,Machine.GlobalBytes.pathBuilt build4 (cells_budget plan (ledger_cells h5.ledger hw5 hf.toStaticFits))⟩,
          hQ heap5 fr rel ob5 (heapExtends_trans hext4 hext5) hw5 hcs5
          (heapExtends_path hext5 hfr) hrel h5⟩
      have hval0 := heapExtends_path (heapExtends_refl heap2) hval
      by_cases hrep : firstMet w T' (I.path.take cb.val) = I.path.take cb.val
      · have hvr : val = root := usize_ext (hw2.2.2.1 _ _ _ hval (by rw [hrep]; exact hroot2))
        subst hvr
        simp only [↓reduceIte, bind_ok]
        refine spec_mono (edge self heap2 ob' child hhe2 hw2 hcs2 h2
          (fun heap6 fr rel => ∃ ob6, HeapExtends heap2 heap6 ∧ WfHeap nodes heap6 ∧
            CellsSmall heap6 ∧ PathRep heap6 fr.val (I.path.take pb.val) ∧
            PathRep heap6 rel.val ((I.path.drop pb.val).take (cb.val - pb.val)) ∧
            WorldLedger nodes P A N U heapB heap6 self w wid ps' T' rs ob6 U.places images)
          (fun _ _ _ ob6 a b c d e f => ⟨ob6, a, b, c, d, e, f⟩)) ?_
        rintro r ⟨heap6, fr, rel, rfl, paths, ob6, he6, hw6, hcs6, hfr, hrel, h6⟩
        refine ⟨fun plan => ⟨paid plan
          ⟨child,heap2,fr,rel,rfl,.inl ⟨rfl,rfl,rfl⟩,paths plan⟩,change plan⟩,heapExtends_trans hhe2 he6, hw6, hcs6, hctx2, hkp2, ps', T', ob6, hps', hinsT,
          (fun π mem => (newSlots π mem).imp_right (fun h => ⟨h.1.extend hinsT,h.2⟩)), Or.inr ⟨_, hGR, rfl⟩, h6, pb.val, cb.val, hpbI, hcbI, fun h => absurd h (by omega),
          fun _ => ⟨inT_ins_self _ _, ?_, fr, rel, val, rfl, hfr, hrel,
            heapExtends_path he6 hval⟩⟩
        rw [hrep]
        simp only [↓reduceIte]
        exact heapExtends_instance (heapExtends_trans hhe2 he6) hi
      · have hvr : val ≠ root := by
          intro e
          subst e
          exact hrep (Lists.pathFun hval _ hroot2)
        simp only [hvr, ↓reduceIte]
        have hRI : I.path.take cb.val = I.path := by rw [hcbl, List.take_length]
        obtain ⟨d, args, hcell, hargs, hd, hrename⟩ := rowChild_rep E hw2 hIsR
          (hRI ▸ hai) hroot2 (heapExtends_instance hhe2 hi)
        have hidx := (vec_index_usize_eq_ok_iff _ _ _).mpr hcell
        obtain ⟨c1, heap4, hmk, hc1, hstep⟩ := ws_make_instance (U := ⟨U, some images, some (fun _ => False)⟩) hf hn hw2 hcs2
          ⟨⟨ob', h2⟩,fun _ slot => slot.2.elim⟩
          hroom4 hd hval (Or.inr hinst)
        have hext4 := hstep.stp.ext
        have hw4 := hstep.stp.wf
        obtain ⟨ob4, h4⟩ := hstep.wl.1
        simp only [hidx, bind_ok, hargs, massert, ↓reduceIte, hmk]
        simp only [uncurry_apply_pair, bind_ok]
        refine spec_mono (edge self heap4 ob4 c1
          (heapExtends_trans hhe2 hext4) hw4 hstep.small h4
          (fun heap6 fr rel => ∃ ob6, HeapExtends heap4 heap6 ∧ WfHeap nodes heap6 ∧
            CellsSmall heap6 ∧ PathRep heap6 fr.val (I.path.take pb.val) ∧
            PathRep heap6 rel.val ((I.path.drop pb.val).take (cb.val - pb.val)) ∧
            WorldLedger nodes P A N U heapB heap6 self w wid ps' T' rs ob6 U.places images)
          (fun _ _ _ ob6 a b c d e f => ⟨ob6, a, b, c, d, e, f⟩)) ?_
        rintro r ⟨heap6, fr, rel, rfl, paths, ob6, he6, hw6, hcs6, hfr, hrel, h6⟩
        refine ⟨fun plan => ⟨paid plan
          ⟨c1,heap4,fr,rel,rfl,.inr ⟨hvr,d,args,hcell,hargs,
            Machine.GlobalBytes.emptyInstance hmk (ledgerBytes hf ⟨_,h4⟩ hw4 hstep.small plan)⟩,
            paths plan⟩,change plan⟩,heapExtends_trans (heapExtends_trans hhe2 hext4) he6, hw6, hcs6, hctx2,
          hkp2, ps', T', ob6, hps',
          hinsT, (fun π mem => (newSlots π mem).imp_right (fun h => ⟨h.1.extend hinsT,h.2⟩)), Or.inr ⟨_, hGR, rfl⟩, h6, pb.val, cb.val, hpbI, hcbI,
          fun h => absurd h (by omega), fun _ => ⟨inT_ins_self _ _, ?_, fr, rel, val,
          rfl, hfr, hrel, heapExtends_path (heapExtends_trans hext4 he6) hval⟩⟩
        simp only [hrep, ↓reduceIte]
        rw [hrename]
        exact heapExtends_instance he6 hc1

end Lemma.Link.QueryWorld
