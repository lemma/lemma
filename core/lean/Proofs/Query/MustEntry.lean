module
public import Proofs.Machine.BytesMust
public import Proofs.Query.QueryEntry
public import Proofs.Query.RustMustEntry
public import Proofs.QueryFamily

/-! Part C11 of goal 5: **`eval::must` at the place of an entry of an answer of `total`**
(`must_top_spec`): `Memo::index_of` finds the entry, `Request::new` is the request that supplies
nothing, `depth_limit` is the bound of the program, `World::new` on the context with that request
is the world `c.accepting A L`, and `must` there gives the keys of `Must` (`must_entry_spec`, with
every world premise discharged: `qWorld_accepting`, `family_unobserved_accepting`,
`famW_accepting`, `rowsPinned_accepting`, `setup_none`, `env_accepting`, `recallFSpec_holds`,
`siteSpec_holds`), in the ledger (rd-run-20). Left: `KeyFit` of the accepting world, the bound `K` of
the forms of the places `must` finishes (`hlen`), the ledger of the run (`RunLedger`, initialized by
`lg_new`), and the room (`MustRoom`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Link.QueryClose Lemma.Ir.FramesSitedProof Lemma.Link.RoomLedger

/-! ## The request that supplies nothing -/

/-- The request of `Request::new`. -/
def emptyRequest : eval.request.Request :=
  { values := alloc.vec.Vec.new eval.request.ReqVal,
    entries := alloc.vec.Vec.new (Usize × Usize),
    first := alloc.vec.Vec.new Usize }

/-- The context of `must`: the context with the request that supplies nothing. -/
def mustCtx (ctx : eval.context.Ctx) : eval.context.Ctx := { ctx with request := emptyRequest }

theorem request_new_eq : eval.request.Request.new = ok emptyRequest := rfl

theorem emptyRequest_rep (heap : eval.heap.Heap) :
    RequestRep heap emptyRequest (fun _ => none) := by
  refine ⟨fun e he => ?_, fun k x => ?_, fun k => ?_⟩
  · simp [emptyRequest, alloc.vec.Vec.new] at he
  · simp [emptyRequest, alloc.vec.Vec.new]
  · simp [emptyRequest, alloc.vec.Vec.new, firstEntry]

theorem emptyRequest_wf (heap : eval.heap.Heap) : WfRequest heap emptyRequest :=
  ⟨fun i v h => by simp [emptyRequest, alloc.vec.Vec.new] at h,
    fun e he => by simp [emptyRequest, alloc.vec.Vec.new] at he⟩

theorem mustCtx_ordered (ctx : eval.context.Ctx) : ReqOrdered (mustCtx ctx) :=
  fun i v h => by simp [mustCtx, emptyRequest, alloc.vec.Vec.new] at h

/-- The empty request needs only representable program data. -/
theorem representable_none_of {c : Ctx} (hp : c.prog.Representable)
    (ha : Annotations.Representable c.prog c.ann) :
    ({ c with req := fun _ => none } : Ctx).Representable := by
  have hn : (1 : Nat) < nameLimit := by unfold nameLimit; norm_num
  refine ⟨hp, ha, ⟨[], by simp; omega, by simp⟩, by simp, by simp, ⟨[[]], by simp; omega, ?_⟩,
    ⟨[], by simp; omega, ?_⟩, ⟨[], by simp, by simp⟩, by simp⟩
  · intro k hk
    rcases hk with rfl | ⟨k0, x, hx, -⟩ | ⟨y, ⟨k0, x, hx, -⟩, -⟩
    · simp
    · simp at hx
    · simp at hx
  · rintro y ⟨k0, x, hx, -⟩
    simp at hx

/-- The context that supplies nothing is representable when the context is. -/
theorem representable_none {c : Ctx} (h : c.Representable) :
    ({ c with req := fun _ => none } : Ctx).Representable :=
  representable_none_of h.1 h.2.1

/-! ## The room of `must` -/

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

/-- **The count of the stack of `must`** (named premise, rd-run-23, in the form LC run 21 proves):
over the canonical places of the run of `must` of the entry `e` (`MDc`), `Σ (1 + nd)` (each place
on the stack, and the places past the first its top may push: the instances of the operand of a
projection, `nd`) is at most the planner's term of the stack of the musts, `Dc + Cm * rrSum`
(`Program.queryRoom`: `(Dc + Cm * rrSum) * bPlace`). -/
def MustCount (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    Prop :=
  ∑ π ∈ MDc hS hT he, (1 + nd (c.accepting A L) π) ≤
    Room.Dc c.prog A L.rows + Room.Cm * Room.rrSum c.prog A L.rows

/-- **The count of the stack of `must` under the tables of each run** (rd-run-27): `MustCount`
for the places of one run (`MDcR Tf`, the form of LC's `MDcT`), for every table `Tf` of a run. The
Rust runs one order, so its stack holds the places of that run only. -/
def MustCountT (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    Prop :=
  ∀ Tf, MRun c A L e Tf → ∑ π ∈ MDcR hS hT he Tf, (1 + nd (c.accepting A L) π) ≤
    Room.Dc c.prog A L.rows + Room.Cm * Room.rrSum c.prog A L.rows

/-- **The room of `must` at the entry `e`** (named premise, for the room phase): the count of its
stack under each run (`MustCountT`) and the bound `K` of the forms. The room of the stack in machine
words follows from the planner (`mustStack_room`). -/
def MustRoom (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (K : Nat) : Prop :=
  MustCountT hS hT he ∧ K ≤ Usize.max

/-- A member of a list of numbers is at most their greatest. -/
theorem le_foldr_max' {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.foldr max 0
  | _ :: _, .head _ => by simp
  | y :: _, .tail _ h => by
    simp only [List.foldr_cons]
    exact le_trans (le_foldr_max' h) (le_max_right y _)

/-- The planner's term of the stack of the musts is an entry of `queryRoom`. -/
theorem mustStack_le_queryRoom (P : Program) (A : Annotations) (N : Nat) :
    (Room.Dc P A N + Room.Cm * Room.rrSum P A N) * Room.bPlace ≤ P.queryRoom A N := by
  unfold Program.queryRoom
  apply le_foldr_max'
  simp

/-- **The room of the stack of `must`** (`must_entry_spec`'s `hroom`), from the count
(`MustCountT`) and the planner's acceptance (`queryRoom ≤ roomCap`) on a 64-bit platform, for
the tables of each run. -/
theorem mustStack_room (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (h64 : Usize.max = 2 ^ 64 - 1) (hC : MustCountT hS hT he) (Tf : List Key)
    (hR : MRun c A L e Tf) :
    4 * ∑ π ∈ MDcR hS hT he Tf, (1 + nd (c.accepting A L) π) + 3 ≤ Usize.max := by
  have h1 := mustStack_le_queryRoom c.prog A L.rows
  have h2 := hS.planned.hroom
  have hC := hC Tf hR
  unfold Room.bPlace at h1
  unfold Room.roomCap at h2
  rw [h64]
  omega

/-- **The bound `K` of the places that `must` finishes** in the run of the entry `e` (premise
`hlen` of `must_entry_spec`, verbatim). -/
def MustLen (c : Ctx) (A : Annotations) (L : Limits) (e : Entry) (K : Nat) : Prop :=
  ∀ T σ π', MRun c A L e T → AskedMust (c.accepting A L) T e.place σ →
    Done (c.accepting A L) T σ π' → formLen π'.expr ≤ K ∧ π'.expr.strictParts.length ≤ K

/-! ## `eval::must` at an entry -/

/-- **`eval::must` at the place of an entry of an answer of `total`**: every key is one of `Must`,
or the path ids stand for exactly the keys of `Must`. Premises: the facts of the context
(`CtxFacts`), the heap after `total` (well formed, small), the memo of the answer, the place of the
entry, the rows of the limits; the keys of the forced instances (`KeyFit`) in the accepting world;
the bound `K` (`MustLen`); the ledger of the run (`RunLedger`), whose base heap is the
heap after `total`, and the room (`MustRoom`). -/
theorem must_top_spec (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {ctx : eval.context.Ctx} (F : CtxFacts ctx c) {heap : eval.heap.Heap}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    {memo : eval.outcome.Memo} (hm : MemoRep c ctx.program.exprs.nodes.val heap memo es)
    {place : eval.outcome.Place} (hp : PlaceRep ctx.program.exprs.nodes.val heap place e.place)
    {rows : Usize} (hrows : rows.val = L.rows) (hrl : L.rows < nameLimit)
    {Kk K : Nat} (hKF : KeyFit (c.accepting A L) A Kk) (hlen : MustLen c A L e K)
    {N : Nat} {U : Univ} {Dr : Place → Nat} {Wk : Key → Prop}
    {Da Kg Kel Dk Dm De Df : Place → Nat}
    (R : RunLedger ctx.program.exprs.nodes.val (mustCtx ctx) (c.accepting A L) A false
      (MRun c A L e) (MAsk c A L e) N U heap Dr Wk Da Kg Kel Dk Dm De Df
      (starts := fun T => AskedMust (c.accepting A L) T e.place))
    (hroom : MustRoom hS hT he K) :
    eval.must ctx heap memo place rows ⦃ r =>
      (c.prog.queryRoom A N ≤ Room.roomCap →
        Lemma.Machine.MustBuffers (mustCtx ctx) heap place rows r.1 r.2) ∧
      match r.1 with
      | .All => ∀ k, Must c A L e.place k
      | .Keys ks => (∃ xs, List.Forall₂ (fun i k => PathRep r.2 i.val k) ks.val xs) ∧
          ∀ xs, List.Forall₂ (fun i k => PathRep r.2 i.val k) ks.val xs →
            ∀ k, Must c A L e.place k ↔ k ∈ xs ⦄ := by
  have hwe : WfExprs ctx.program.exprs.nodes.val := F.wfProg.1
  -- index_of
  obtain ⟨o, ho, hop⟩ := spec_imp_exists (Lemma.Machine.index_of_spec hwe hw hm hp)
  obtain ⟨i0, rfl⟩ : ∃ i0, o = some i0 := by
    cases o with
    | none => exact absurd (hop.1.mp rfl e he) (fun h => h rfl)
    | some i0 => exact ⟨i0, rfl⟩
  -- depth_limit
  have hin : PlanInputs ctx.program ctx.annotations c.prog A := by
    obtain rfl := hS.ann
    exact ⟨F.prog, F.wfProg, F.ann, F.wfAnn, F.repr.1, F.repr.2.1⟩
  obtain ⟨depth, hd, hdv⟩ := spec_imp_exists (depth_limit_spec hin rows (hrows ▸ hrl)
    (hrows ▸ hS.planned.hlimit))
  have depthSpace := Lemma.Machine.GlobalBytes.entryDepthBuffers hin (hrows ▸ hrl)
    (hrows ▸ hS.planned.hlimit) hd hdv
  -- World::new on the context that supplies nothing
  have hwn := world_new_spec ctx.program.exprs.nodes.val heap (c.accepting A L) false (mustCtx ctx)
    .Accepting rows depth (by simp) (fun _ => by simp [mustCtx, emptyRequest, alloc.vec.Vec.new])
    hrows (by rw [hdv, hrows]; rfl)
  obtain ⟨W0, hW0e, ⟨hW0, hW0c, -, -, -, -⟩, hwant, hmemo, hreach⟩ := spec_imp_exists (WP.spec_and hwn
    (world_new_wanted heap (mustCtx ctx) .Accepting rows depth
      (fun _ => by simp [mustCtx, emptyRequest, alloc.vec.Vec.new])))
  have hM0 : MWorldL ctx.program.exprs.nodes.val (lΛ (c.accepting A L) A N U heap Dr) (mustCtx ctx)
      (c.accepting A L) false (MRun c A L e) W0 heap [] [] :=
    ⟨⟨hW0c, emptyRequest_rep heap, emptyRequest_wf heap, hw, hcs, hW0, .nil, fun i h => by
      have := hW0.waitingLen
      simp only [List.length_nil, List.length_eq_zero_iff] at this
      rw [this] at h
      simp at h, hwant⟩, lg_new hW0 hmemo hreach rfl R.ok (R.robj [] .nil) (R.reached [] .nil), R.ok⟩
  -- the facts of the accepting world
  have E := env_accepting hS
  have hset : Setup (c.accepting A L).ctx (c.accepting A L).ctx.ann L := by
    obtain rfl := hS.ann; exact QueryDepthW.TS.setup_none hS
  have hagree : Encode.CtxAgree (mustCtx ctx) (c.accepting A L).ctx.prog
      (c.accepting A L).ctx.ann :=
    have h := F.agree hS
    ⟨h.prog, h.tables, h.shaped, h.nodup, h.wf⟩
  have hc : WCtx ctx.program.exprs.nodes.val (mustCtx ctx) (c.accepting A L) :=
    ⟨hagree, F.repr.1, rfl⟩
  have hsite : SiteSpec ctx.program.exprs.nodes.val (mustCtx ctx) (c.accepting A L) := by
    have htyped : WellTyped (c.accepting A L).ctx.prog (c.accepting A L).ctx.ann := by
      obtain rfl := hS.ann
      exact hS.planned.haccepted.htyped
    exact siteSpec_holds hagree fun k dd hk => by
      obtain ⟨D', hD'⟩ := site_def_w E htyped hk
      have := (List.getElem?_eq_some_iff.mp hD').1
      have h2 : (c.accepting A L).ctx.prog.definitions.length < nameLimit := F.repr.1.2.2.1.1
      omega
  have hspec := must_entry_spec hS hT he (nodes := ctx.program.exprs.nodes.val) (ctx := mustCtx ctx)
    hwe rfl (QueryAStep.qWorld_accepting hS)
    (QueryDepthW.Family.family_unobserved_accepting hS) (QueryDepthW.Family.famW_accepting hS)
    Record.rowsPinned_accepting (representable_none F.repr) F.δ hset hKF R.step R.og hc F.ann F.wfProg
    F.wfAnn rfl (mustCtx_ordered ctx)
    (fun t _ => walkWildF_holds E R.ok.h64 (R.ok.fits.current R.ok.bound t) hwe hc R.ok.walkRoom
      (fun R h => (requestedUnit_accepting c A L R h).elim))
    (classWalkLedger_holds E R.ok.h64 R.ok.fits hwe hc R.ok.walkRoom R.ok.bound R.walk) hsite R.ask R.startSlot R.run
    hlen (mustStack_room hS hT he R.ok.h64 hroom.1)
    hroom.2 hM0 hp
  obtain ⟨⟨mk, W1, heap1⟩, hmu, hpost⟩ := spec_imp_exists hspec
  -- the run
  unfold eval.must
  rw [ho, bind_ok]
  dsimp only [core.option.Option.is_none, Option.isNone]
  refine spec_bind (Pₘ := fun _ => True) (by simp [massert]) ?_
  intro _ _
  have hW0e' : eval.query.world.World.new { ctx with request := emptyRequest }
      eval.query.world.Kind.Accepting rows depth = ok W0 := hW0e
  simp only [request_new_eq, hd, hW0e', hmu, bind_ok, uncurry_apply_pair, spec_ok]
  obtain ⟨⟨ps,T,state⟩,⟨ks,eq,keys,run⟩,post⟩ := hpost
  refine ⟨fun plan => ?_,post⟩
  have world := Lemma.Machine.worldBytes state hwe (representable_none F.repr) plan
  have room := Lemma.Machine.keySetRoom keys world.buffers.heap
  have start := (Lemma.Machine.GlobalBytes.memoNewWithCanon R.ok.h64 hW0e).2.history
  have slots := Lemma.Machine.GlobalBytes.SlotHistory.empty hW0.table.2.2.1
  refine ⟨depth,W0,W1,ks,depthSpace,hW0e,hmu,world,eq,room,
    Lemma.Machine.mustHistory R.ok.h64 ?_ start slots run world⟩
  rintro x ⟨W,h,ps0,T0,c0,ps',T',inv⟩
  exact (Lemma.Machine.mustLoopBytes hS hT he hroom.1 hwe (representable_none F.repr) inv plan).1

end Lemma.Link.QueryTop
