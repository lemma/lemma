module
public import Proofs.Query.RustMustGet
public import Proofs.Query.RoomLedgerEnsureAt
public import Proofs.Query.RoomLedgerWalkBase

/-! Route B, layer 6 (rd-run-19): **the world of the runs of `close` and `must` in the ledger**.

`MWorldL` is `MWorld` with the world ledger and the ghost of the runs (`LG`: `WorldLedger` and
`GhostInv`, the pre and post of `EnsureAtL`) and the static facts of the universe (`LedgOk`: the
universe fits, `Usize.max = 2^64 - 1` and the room `18 * S + 2 ^ 34 ≤ Usize.max`). `MStepL` is a step
of it. The ledger bounds the measure of every world of the run by `S` (`MWorldL.small_le`), so no
function of the machine takes a room premise on the world: the load functions (`canF`, `recF`, `wl`
bounds) are gone. `canonical_of`, `Musts::get` and `World::record` in the ledger:
`canonical_of_specL`, `musts_get_specL`, `record_specL`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.RoomLedger

/-! ## The universe and the world of the run -/

/-- **The universe of a run in the ledger**: the program, annotations and bound of the static
count, the universes, the heap the run starts with, the cells of one run at a place, and the
determinism of the abstract step (`StepDone`). -/
structure Ledg where
  P : Program
  A : Annotations
  N : Nat
  U : Univ
  heapB : eval.heap.Heap
  Dr : Place → Nat
  SD : Place → List Place → Prop

/-- **The static facts of the universe**: it fits (`UnivFits`), `usize` has 64 bits, the room
of the ledger, and the objects of the request are objects of the universe (`reqSub`, the field of
the same name of every `LedgerInv` of the run). -/
structure LedgOk (Λ : Ledg) : Prop where
  h64 : Usize.max = 2 ^ 64 - 1
  bound : SlotBound Λ.P Λ.A Λ.N Λ.U
  fits : StaticFits Λ.P Λ.A Λ.N Λ.U Λ.Dr Λ.heapB
  room : 18 * S Λ.P Λ.A Λ.N + 2 ^ 34 ≤ Usize.max
  reqSub : ∀ o ∈ Λ.U.req, o ∈ Λ.U.obj
  plan : Λ.P.queryRoom Λ.A Λ.N ≤ Room.roomCap

/-- **The room of the walks** (`4 S + 2`, `walkLedger_holds`) from the room of the ledger. -/
theorem LedgOk.walkRoom {Λ : Ledg} (h : LedgOk Λ) : 4 * S Λ.P Λ.A Λ.N + 2 ≤ Usize.max := by
  have := h.room
  omega

/-- The indexed account reserves slots at the current table. A physical caller pays the
occupied vector at this return, including any inherited slots. -/
inductive SlotAccount where
  | indexed
  | physical

def LG (nodes : List ir.program.Node) (Λ : Ledg) (w : World) (wid : Bool)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (account : SlotAccount := .indexed) : Prop :=
  let held := fun eligible => ∃ rs ob eg,
    WorldLedger nodes Λ.P Λ.A Λ.N (Λ.U.current T) Λ.heapB heap W w wid ps T rs ob eligible ∧
    GhostInv nodes Λ.SD w heap W ps rs eg (fun _ => False)
  match account with
  | .indexed => held (Λ.U.slots T)
  | .physical => held ps.toFinset ∧ ps.length ≤ Room.Pid Λ.P Λ.A Λ.N

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {wid : Bool} {G : List Key → Prop}

/-- **The world in the run of `must` or `close`, in the ledger.** -/
structure MWorldL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (G : List Key → Prop) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (T : List Key) (account : SlotAccount := .indexed) : Prop extends MWorld nodes ctx w wid G W heap ps T where
  led : LG nodes Λ w wid W heap ps T account
  ok : LedgOk Λ

/-- **A step of the world in the run, in the ledger.** -/
structure MStepL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (G : List Key → Prop) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (T : List Key) (W' : eval.query.world.World) (heap' : eval.heap.Heap)
    (ps' : List Place) (T' : List Key) (account : SlotAccount := .indexed) : Prop
    extends MStep nodes ctx w wid G W heap ps T W' heap' ps' T' where
  led : LG nodes Λ w wid W' heap' ps' T' account
  ok : LedgOk Λ

theorem MStepL.stateL {account : SlotAccount} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {T T' : List Key}
    (h : MStepL nodes Λ ctx w wid G W heap ps T W' heap' ps' T' account) :
    MWorldL nodes Λ ctx w wid G W' heap' ps' T' account :=
  ⟨h.state, h.led, h.ok⟩

theorem MStepL.refl {account : SlotAccount} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (h : MWorldL nodes Λ ctx w wid G W heap ps T account) :
    MStepL nodes Λ ctx w wid G W heap ps T W heap ps T account :=
  ⟨MStep.refl h.toMWorld, h.led, h.ok⟩

theorem MStepL.trans {prior account : SlotAccount} {W W1 W2 : eval.query.world.World} {heap heap1 heap2 : eval.heap.Heap}
    {ps ps1 ps2 : List Place} {T T1 T2 : List Key}
    (a : MStepL nodes Λ ctx w wid G W heap ps T W1 heap1 ps1 T1 prior)
    (b : MStepL nodes Λ ctx w wid G W1 heap1 ps1 T1 W2 heap2 ps2 T2 account) :
    MStepL nodes Λ ctx w wid G W heap ps T W2 heap2 ps2 T2 account :=
  ⟨MStep.trans a.toMStep b.toMStep, b.led, b.ok⟩

/-! ## The room from the ledger -/

/-- **The measure of a world of the run is at most `S`.** -/
theorem MWorldL.load_le {account : SlotAccount} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (h : MWorldL nodes Λ ctx w wid G W heap ps T account) :
    wlR W heap ps T ≤ S Λ.P Λ.A Λ.N := by
  cases account with
  | indexed =>
    obtain ⟨rs, ob, eg, hl, -⟩ := h.led
    exact ledger_load hl.ledger h.wf (h.ok.fits.current h.ok.bound T)
  | physical =>
    obtain ⟨⟨rs, ob, eg, hl, -⟩, count⟩ := h.led
    exact ledger_load_of_place_count hl.ledger h.wf (Dr := Λ.Dr) {h.ok.fits with} count

/-- **The cells and the places of a world of the run**, with room. -/
theorem MWorldL.small_le {account : SlotAccount} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (h : MWorldL nodes Λ ctx w wid G W heap ps T account) :
    heap.cells.val.length + ps.length + 2 ≤ S Λ.P Λ.A Λ.N ∧
      18 * S Λ.P Λ.A Λ.N + 2 ^ 34 ≤ Usize.max := by
  have := h.load_le
  unfold wlR at this
  exact ⟨by omega, h.ok.room⟩

/-- The places of a world of the run are places of the universe. -/
theorem MWorldL.places {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (h : MWorldL nodes Λ ctx w wid G W heap ps T) {π : Place} (hπ : π ∈ ps) :
    π ∈ Λ.U.slots T := by
  obtain ⟨rs, ob, eg, hl, -⟩ := h.led
  exact hl.ledger.places π hπ

theorem MWorldL.prefixSlots {W heap ps T} (state : MWorldL nodes Λ ctx w wid G W heap ps T) :
    PrefixSlots G (fun t p => p ∈ Λ.U.slots t) T ps :=
  fun t pre _ _ inside => Λ.U.slotsMono T t pre (state.places inside)

/-- Reindex the physical vector at the current table using its paid slots. -/
theorem indexedState {G V heap ps t}
    (state : MWorldL nodes Λ ctx w wid G V heap ps t .physical)
    (inside : ∀ p ∈ ps, p ∈ Λ.U.slots t) : MWorldL nodes Λ ctx w wid G V heap ps t := by
  obtain ⟨⟨rs,ob,eg,h,ghost⟩,_⟩ := state.led
  exact ⟨state.toMWorld,⟨rs,ob,eg,h.withSlots inside,ghost⟩,state.ok⟩

/-! ## The ghost and the steps of the walk -/

/-- **A step of the walk keeps the ghost**: the runs are the same, the finished places, the places
waiting and the places asked are kept (`KeepsR`). -/
theorem ghost_of_stp {T : List Key} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {rs : Runs} {eg : Place → List Place}
    (h : GhostInv nodes Λ.SD w heap W ps rs eg (fun _ => False))
    (hr : WorldRep nodes heap W w wid ps T) (hs : Stp nodes w wid T W heap ps W' heap' ps') :
    GhostInv nodes Λ.SD w heap' W' ps' rs eg (fun _ => False) :=
  ghost_keep h hr hs.rep hs.ext hs.pre hs.keeps.1.1.1 hs.keeps.1.1.2.2.1
    (askedKeep_sub hs.keeps.1.2 fun _ _ => trivial) (fun _ h => h) (fun _ _ => rfl)
    (fun _ _ => rfl)

/-- The machine part of a walk step depends on the physical table and its indices. -/
theorem mstep_of_stp {T W W' heap heap' ps out} (state : MWorld nodes ctx w wid G W heap ps T)
    (step : Stp nodes w wid T W heap ps W' heap' out) (small : CellsSmall heap') :
    MStep nodes ctx w wid G W heap ps T W' heap' out T := by
  have keep := step.keeps.1.1
  exact ⟨step.ext,step.pre,List.prefix_refl _,keepsW_of_keeps keep,step.keeps.2.1,
    ⟨step.ctx.trans state.hctx,Lemma.Machine.requestRep_mono step.ext state.wf.2.1 state.req state.wfReq,
      Lemma.Machine.wfRequest_mono step.ext state.wfReq,step.wf,small,step.rep,state.run,
      idle_of_keeps state.idle keep.2.2.1,by rw [keep.2.2.2]; exact state.wanted⟩⟩

/-- The current table supplies the initial physical charge, including at the empty table. -/
theorem MWorldL.physical {account W heap ps T} (state : MWorldL nodes Λ ctx w wid G W heap ps T account) :
    MWorldL nodes Λ ctx w wid G W heap ps T .physical := by
  cases account with
  | physical => exact state
  | indexed =>
    obtain ⟨rs,ob,eg,h,ghost⟩ := state.led
    exact ⟨state.toMWorld,⟨⟨rs,ob,eg,h.withSlots (fun _ mem => List.mem_toFinset.mpr mem),ghost⟩,
      (RoomLedger.length_le_card h.rep.table.2.1 h.ledger.places).trans (state.ok.bound T)⟩,state.ok⟩

/-- The slot lookup preserves the run ghost and yields a physical machine step
once the cardinal charge for its new table has been established. -/
theorem MWorldL.paddedStep {account W heap ps T W1 out rs ob eg}
    (state : MWorldL nodes Λ ctx w wid G W heap ps T account)
    (ghost : GhostInv nodes Λ.SD w heap W ps rs eg (fun _ => False))
    (ledger : WorldLedger nodes Λ.P Λ.A Λ.N (Λ.U.current T) Λ.heapB heap W1 w wid out T rs ob out.toFinset)
    (pad : Padded W W1 (out.length - ps.length)) (pre : ps <+: out)
    (size : out.length ≤ Room.Pid Λ.P Λ.A Λ.N) :
    MStepL nodes Λ ctx w wid G W heap ps T W1 heap out T .physical := by
  have move : Stp nodes w wid T W heap ps W1 heap out := by
    obtain ⟨_,_,_,_,_,_,eq,_⟩ := id pad
    subst W1
    exact ⟨heapExtends_refl _,state.wf,rfl,keepsR_padded pad,rfl,rfl,pre,ledger.rep⟩
  exact ⟨mstep_of_stp state.toMWorld move state.small,
    ⟨⟨rs,ob,eg,ledger,ghost_of_stp ghost state.rep move⟩,size⟩,state.ok⟩

/-- An intern returns a composable machine step at its occupied table. A hit needs no new
charge. At a miss the caller pays for this one additional physical slot. -/
theorem MWorldL.intern {account W heap ps T raw π}
    (state : MWorldL nodes Λ ctx w wid G W heap ps T account) (wf : WfExprs nodes)
    (place : PlaceRep nodes heap raw π) (freshRoom : π ∉ ps → ps.length < Room.Pid Λ.P Λ.A Λ.N) :
    W.id raw ⦃ r => ∃ out, (out = ps ∨ (π ∉ ps ∧ out = ps ++ [π])) ∧ out[r.1.val]? = some π ∧
      Padded W r.2 (out.length - ps.length) ∧ MStepL nodes Λ ctx w wid G W heap ps T r.2 heap out T .physical ⦄ := by
  obtain ⟨⟨rs,ob,eg,h,ghost⟩,count⟩ := state.physical.led
  let paid := insert π ps.toFinset
  have cap : paid.card ≤ Room.Pid Λ.P Λ.A Λ.N := by
    by_cases hit : π ∈ ps
    · simpa [paid,hit,List.toFinset_card_of_nodup h.rep.table.2.1] using count
    · have room := freshRoom hit
      simpa [paid,Finset.card_insert_of_notMem (by simpa using hit : π ∉ ps.toFinset),
        List.toFinset_card_of_nodup h.rep.table.2.1] using room
  have old : PrefixSlots (fun _ => True) (fun _ p => p ∈ paid) T ps :=
    fun _ _ _ _ mem => Finset.mem_insert_of_mem (List.mem_toFinset.mpr mem)
  have room := state.ok.room
  unfold S at room
  refine spec_mono (world_id_physical_at wf state.wf h place old trivial
    (fun _ _ _ _ => Finset.mem_insert_self ..) (fun _ inside => inside) (by omega)) ?_
  rintro ⟨j,W1⟩ ⟨out,change,atId,ledger,pad,pre,origins⟩
  dsimp only at atId ledger pad ⊢
  have size : out.length ≤ Room.Pid Λ.P Λ.A Λ.N := (RoomLedger.length_le_card ledger.rep.table.2.1 (origins T (List.prefix_refl _) trivial)).trans cap
  exact ⟨out,change,atId,pad,state.paddedStep ghost ledger pad pre size⟩

/-- **A step of the walk is a step of the run.** -/
theorem mstepL_of_WS {T : List Key} {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} {rs : Runs} {eg : Place → List Place}
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T)
    (hgh : GhostInv nodes Λ.SD w heap W ps rs eg (fun _ => False))
    (hs : WS nodes Λ.P Λ.A Λ.N (Λ.U.current T) Λ.heapB w wid T rs W heap ps W' heap' ps') :
    MStepL nodes Λ ctx w wid G W heap ps T W' heap' ps' T := by
  obtain ⟨ob, hl⟩ := hs.wl.1
  exact ⟨mstep_of_stp hM.toMWorld hs.stp hs.small,
    ⟨rs,ob,eg,hl,ghost_of_stp hgh hM.rep hs.stp⟩,hM.ok⟩

/-! ## `ensure` from a world of the run -/

/-- The state handed back to a caller that retries a walk. Ensuring a leaf
whose path is already fixed keeps the caller's representative table. -/
structure EnsuredStepL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (G : List Key → Prop) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (T : List Key) (W' : eval.query.world.World) (heap' : eval.heap.Heap)
    (ps' : List Place) (T' : List Key) (id : Usize) (operand : Place)
    (account : SlotAccount := .indexed) : Prop
    extends MStepL nodes Λ ctx w wid G W heap ps T W' heap' ps' T' account where
  trail : PrivateKeep W heap W' heap'
  control : EnsureControl w ps ps' T T' id operand
  allocations : EnsureProduction nodes W.ctx w wid G ps ps' T T' id operand

theorem EnsuredStepL.indexed {W heap ps T W' heap' out final id π}
    (step : EnsuredStepL nodes Λ ctx w wid G W heap ps T W' heap' out final id π .physical)
    (paid : PrefixSlots G (fun t p => p ∈ Λ.U.slots t) final out) :
    EnsuredStepL nodes Λ ctx w wid G W heap ps T W' heap' out final id π :=
  ⟨⟨step.toMStep,(indexedState step.stateL (paid _ (List.prefix_refl _) step.state.run)).led,
    step.ok⟩,step.trail,step.control,step.allocations⟩

theorem globalClassOperand {w d l T R π A L} (E : Env w A L)
    (root : GlobalRootAt w d l T R) (operand : WalkDem w (ToRoot R) π) :
    LeafW w π ∧ RootsFirst w T (Place.path π) := by
  obtain ⟨f,k,I,rs,n,_,_,site,root,_,earlier,rfl⟩ := root
  have sited : Sited w (k.take n) := sited_prefix (b := k.drop n) (by rwa [List.take_append_drop])
    (boundary_root root)
  obtain ⟨leaf,pre,short⟩ := walk_leaf_prefix E sited operand
  refine ⟨leaf,?_⟩
  have bound := root.le_length
  rw [List.length_take,Nat.min_eq_left bound] at short
  have sub := pre.trans (List.take_prefix n k)
  intro m hit
  have hm := hit.le_length
  rw [← ElemProvP.take_pre sub hm]
  exact earlier m ((ElemProvP.rootAt_pre sub hm).2 hit) (by omega)

/-- A class-root error of the global tour returns a leaf strictly before
the root being tested. The tour has already fixed its shorter roots, so
the ensure between this error and the next tour keeps the same table. -/
theorem EnsuredStepL.globalClassRetry {account W W' heap heap' ps ps' T T' id π A L d l R}
    (step : EnsuredStepL nodes Λ ctx w wid G W heap ps T W' heap' ps' T' id π account) (E : Env w A L)
    (root : GlobalRootAt w d l T R) (operand : WalkDem w (ToRoot R) π) : T' = T := by
  obtain ⟨leaf,fixed⟩ := globalClassOperand E root operand
  exact step.control.fixedLeaf leaf fixed

instance {W W' heap heap' ps ps' T T' id π} :
    CoeOut (EnsuredStepL nodes Λ ctx w wid G W heap ps T W' heap' ps' T' id π)
      (MStepL nodes Λ ctx w wid G W heap ps T W' heap' ps' T') :=
  ⟨EnsuredStepL.toMStepL⟩

/-- **`ensure` of a place asked for from a world of the run** (`EnsureAtL`): in a step of the
world, the id of the place, finished. -/
theorem ensure_runL {Ask : List Key → Place → Prop} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {p : eval.outcome.Place} {π : Place}
    (hens : EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask π)
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T .physical)
    (slots : PrefixSlots G (fun t p => p ∈ Λ.U.slots t) T ps) (hp : PlaceRep nodes heap p π) (hA : Ask T π) :
    eval.query.world.World.ensure W heap p ⦃ r => ∃ ps' T',
      EnsuredStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' r.1 π .physical ∧
      Recorded W heap p r.1 r.2.1 r.2.2 ∧ PrefixSlots G (fun t p => p ∈ Λ.U.slots t) T' ps' ∧ ps'[r.1.val]? = some π ∧
      r.2.1.finished.val[r.1.val]? = some true ⦄ := by
  obtain ⟨⟨rs0, ob0, eg0, hl0, hgh0⟩,-⟩ := hM.led
  refine spec_mono (with_call (hens W heap ps T rs0 ob0 eg0 p hM.hctx hM.req hM.wf hM.small hl0 slots hgh0 hM.run hp
    hA (fun i σ hi _ => absurd hi (hM.idle i)) hM.wanted hM.ok.room)) ?_
  rintro ⟨id, W1, heap1⟩ ⟨call,hext, hwf1, hsm1, hctx1, ⟨memo,trace⟩, hkw, hrk, hwant1, ps1, T1, rs1, ob1, eg1, hpre,
    htpre, hG1, control, allocations, hl1, paid, hgh1, hid, hfin⟩
  dsimp only at *
  exact ⟨ps1, T1, ⟨⟨⟨hext, hpre, htpre, hkw, hrk, ⟨hctx1.trans hM.hctx,
    Lemma.Machine.requestRep_mono hext hM.wf.2.1 hM.req hM.wfReq,
    Lemma.Machine.wfRequest_mono hext hM.wfReq, hwf1, hsm1, hl1.rep, hG1,
    idle_of_keeps hM.idle hkw.2.2.1, hwant1⟩⟩, ⟨⟨rs1, ob1, eg1, hl1, hgh1⟩,
      (RoomLedger.length_le_card hl1.rep.table.2.1 (paid _ (List.prefix_refl _) hG1)).trans
        (hM.ok.bound T1)⟩, hM.ok⟩, ⟨memo,.call call ⟨Λ.P,Λ.A,Λ.N,hM.ok.plan,trace⟩⟩, control, allocations⟩, ⟨Λ.P,Λ.A,Λ.N,hM.ok.plan,trace⟩, paid, hid, hfin⟩

/-! ## `canonical_of` -/

/-- **`canonical_of`** of a place asked for, in the ledger, with a post `Q` of its `ensure`
carried: the id of its canonical place, decided as its own, in a step of the world, and `Q` of the
result of `ensure` (an id whose canonical place is the result). -/
theorem canonical_of_specLQ {Ask : List Key → Place → Prop} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {p : eval.outcome.Place} {π : Place}
    (hwe : WfExprs nodes)
    (hens : EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask π)
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (hp : PlaceRep nodes heap p π) (hA : Ask T π)
    {Q : Usize × eval.query.world.World × eval.heap.Heap → Prop}
    (hQ : eval.query.world.World.ensure W heap p ⦃ Q ⦄) :
    eval.query.machine.canonical_of W heap p ⦃ r => ∃ ps' T' π',
      MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧ ps'[r.1.val]? = some π' ∧
      Done w T' π π' ∧ r.2.1.canon.val[r.1.val]? = some (some r.1) ∧
      PrivateKeep W heap r.2.1 r.2.2 ∧ ∃ id : Usize, Q (id, r.2.1, r.2.2) ∧ r.2.1.canon.val[id.val]? = some (some r.1) ∧
        EnsureProduction nodes W.ctx w wid G ps ps' T T' id π ∧
        W.ensure heap p = ok (id,r.2.1,r.2.2) ∧ Recorded W heap p id r.2.1 r.2.2 ⦄ := by
  unfold eval.query.machine.canonical_of
  refine spec_bind (Lemma.Link.QueryWorld.spec_and (with_call (ensure_runL hens hM.physical hM.prefixSlots hp hA)) hQ) ?_
  rintro ⟨id, W1, heap1⟩ ⟨⟨call, ps1, T1, phys, run, paid, hid, hfin⟩, hq⟩
  have hst1 := phys.indexed paid
  dsimp only at hst1 hid hfin hq
  have hM1 := hst1.stateL
  have hp1 : PlaceRep nodes heap1 p π := placeRep_mono (nodesMono_refl nodes) hst1.ext hp
  have hπ1 : π ∈ ps1 := List.mem_of_getElem? hid
  refine spec_bind (hM1.intern hwe hp1 (fun absent => (absent hπ1).elim)) ?_
  rintro ⟨id2, W2⟩ ⟨ps2, hps2, hid2, hpad, physical⟩
  have hps2e : ps2 = ps1 := by
    rcases hps2 with e | ⟨hn, -⟩
    · exact e
    · exact absurd hπ1 hn
  subst hps2e
  have hW2 : W2 = W1 := padded_zero (by simpa using hpad)
  subst hW2
  have hnd := hM1.rep.table.2.1
  have hide : id2 = id := by
    have h1 : id2.val < ps2.length := (List.getElem?_eq_some_iff.mp hid2).1
    exact usize_ext ((List.Nodup.getElem?_inj h1 hnd).mp (hid2.trans hid.symm))
  subst hide
  obtain ⟨j, hj⟩ := hM1.rep.finCanon id2.val hfin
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
  obtain ⟨π0, π', v, ks, h0, h1, -, -, -, -, hjj, hdone⟩ := hM1.rep.canon id2.val j hj
  rw [hid] at h0
  cases h0
  exact ⟨ps2, T1, π', hst1, h1, hdone, hjj, hst1.trail, ⟨_, hq, hj, hst1.allocations, call, run⟩⟩

/-- **`canonical_of`** of a place asked for, in the ledger. -/
theorem canonical_of_specL {Ask : List Key → Place → Prop} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {p : eval.outcome.Place} {π : Place}
    (hwe : WfExprs nodes)
    (hens : EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask π)
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (hp : PlaceRep nodes heap p π) (hA : Ask T π) :
    eval.query.machine.canonical_of W heap p ⦃ r => ∃ ps' T' π',
      MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧ ps'[r.1.val]? = some π' ∧
      Done w T' π π' ∧ r.2.1.canon.val[r.1.val]? = some (some r.1) ⦄ := by
  refine spec_mono (canonical_of_specLQ (Q := fun _ => True) hwe hens hM hp hA ?_) ?_
  · exact spec_mono (ensure_runL hens hM.physical hM.prefixSlots hp hA) fun _ _ => trivial
  · rintro r ⟨ps', T', π', h1, h2, h3, h4, -⟩
    exact ⟨ps', T', π', h1, h2, h3, h4⟩

/-- **`canonical_of`** of a place asked for, in the ledger, its canonical place finished (the post
of `ensure` in the ledger gives it: `ensureAtL_finCanon`). -/
theorem canonical_of_allocationsLF {Ask : List Key → Place → Prop} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {p : eval.outcome.Place} {π : Place}
    (hwe : WfExprs nodes)
    (hens : EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask π)
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (hp : PlaceRep nodes heap p π) (hA : Ask T π) :
    eval.query.machine.canonical_of W heap p ⦃ r => ∃ ps' T' π',
      MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧ ps'[r.1.val]? = some π' ∧
      Done w T' π π' ∧ r.2.1.canon.val[r.1.val]? = some (some r.1) ∧
      r.2.1.finished.val[r.1.val]? = some true ∧
      PrivateKeep W heap r.2.1 r.2.2 ∧ ∃ id, EnsureProduction nodes W.ctx w wid G ps ps' T T' id π ∧
        W.ensure heap p = ok (id,r.2.1,r.2.2) ∧ Recorded W heap p id r.2.1 r.2.2 ⦄ := by
  obtain ⟨rs0, ob0, eg0, hl0, hgh0⟩ := hM.led
  have hF := ensureAtL_finCanon hens W heap ps T rs0 ob0 eg0 p hM.hctx hM.req hM.wf hM.small hl0
    hgh0 hM.run hp hA (fun i σ hi _ => absurd hi (hM.idle i)) hM.wanted hM.ok.room
  refine spec_mono (canonical_of_specLQ hwe hens hM hp hA hF) ?_
  rintro r ⟨ps', T', π', h1, h2, h3, h4, memo, id, hq, hid, produced⟩
  exact ⟨ps', T', π', h1, h2, h3, h4, hq r.1 hid,memo,id,produced⟩

/-- The accepting machine changes the world only through recorded ensures and
finished reads. Member-frame construction can extend the heap between them. -/
structure MustStepL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (G : List Key → Prop) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (T : List Key) (V : eval.query.world.World) (hv : eval.heap.Heap)
    (out : List Place) (final : List Key) : Prop
    extends MStepL nodes Λ ctx w wid G W heap ps T V hv out final where
  trail : PrivateKeep W heap V hv

theorem MustStepL.refl {W h ps T} (state : MWorldL nodes Λ ctx w wid G W h ps T) :
    MustStepL nodes Λ ctx w wid G W h ps T W h ps T :=
  ⟨MStepL.refl state, .refl W h⟩

theorem MustStepL.trans {W h ps T V v qs U X x rs R}
    (a : MustStepL nodes Λ ctx w wid G W h ps T V v qs U)
    (b : MustStepL nodes Λ ctx w wid G V v qs U X x rs R) :
    MustStepL nodes Λ ctx w wid G W h ps T X x rs R :=
  ⟨a.toMStepL.trans b.toMStepL, a.trail.trans b.trail⟩

def AtEnsure (check : EnsureCheck) (W : eval.query.world.World) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (V : eval.query.world.World) (hv : eval.heap.Heap) : Prop :=
  ∃ id, W.ensure h p = ok (id,V,hv) ∧ check W h p id V hv

theorem canonical_of_specLF {Ask : List Key → Place → Prop} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {p : eval.outcome.Place} {π : Place}
    (hwe : WfExprs nodes)
    (hens : EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask π)
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (hp : PlaceRep nodes heap p π) (hA : Ask T π) :
    eval.query.machine.canonical_of W heap p ⦃ r => ∃ ps' T' π',
      MustStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧ ps'[r.1.val]? = some π' ∧
      Done w T' π π' ∧ r.2.1.canon.val[r.1.val]? = some (some r.1) ∧
      r.2.1.finished.val[r.1.val]? = some true ∧ AtEnsure Recorded W heap p r.2.1 r.2.2 ⦄ := by
  refine spec_mono (canonical_of_allocationsLF hwe hens hM hp hA) ?_
  rintro r ⟨ps1,T1,π1,step,slot,done,canon,finished,trail,id,_,ensured⟩
  exact ⟨ps1,T1,π1,⟨step,trail⟩,slot,done,canon,finished,id,ensured⟩

/-- A stack id is its own canonical representative and has finished evaluation. -/
def FinishedCanon (W : eval.query.world.World) (c : Usize) : Prop :=
  W.canon.val[c.val]? = some (some c) ∧ W.finished.val[c.val]? = some true

theorem FinishedCanon.keep {W W' : eval.query.world.World} {c : Usize} (h : FinishedCanon W c)
    (hk : KeepsW W W') : FinishedCanon W' c :=
  ⟨hk.2.1 _ _ h.1, hk.1 _ h.2⟩

/-! ## `Musts::get` -/

/-- **`Musts::get`** of a place asked for, in the ledger: in a step of the world, its canonical
place `π'`, and the set of `π'` when it is computed, else the place `π'`, with no entry in the
index. -/
theorem musts_get_specL {Ask : List Key → Place → Prop} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {ms : eval.query.machine.Musts}
    {q : eval.outcome.Place} {π : Place} (hwe : WfExprs nodes)
    (hens : EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask π)
    (hM : MWorldL nodes Λ ctx w false G W heap ps T) (hms : MustsRep heap w A ps ms)
    (hp : PlaceRep nodes heap q π) (hA : Ask T π) :
    eval.query.machine.Musts.get ms W heap q ⦃ r => ∃ ps' T' π',
      MustStepL nodes Λ ctx w false G W heap ps T r.2.1 r.2.2 ps' T' ∧ AtEnsure Recorded W heap q r.2.1 r.2.2 ∧ Done w T' π π' ∧
      MustsRep r.2.2 w A ps' ms ∧
      (∀ s, r.1 = .Ok s → KSet r.2.2 s (mustSet w A π')) ∧
      (∀ x, r.1 = .Err x → ∃ c : Usize, PlaceRep nodes r.2.2 x π' ∧ ps'[c.val]? = some π' ∧
        keyGet ms.index c.val 0 0 = none ∧ FinishedCanon r.2.1 c) ⦄ := by
  unfold eval.query.machine.Musts.get
  refine spec_bind (canonical_of_specLF hwe hens hM hp hA) ?_
  rintro ⟨c, W1, heap1⟩ ⟨ps1, T1, π', hst, hc, hdone, hcc, hfin, ensured⟩
  dsimp only at hst hc hdone hcc
  have hms1 := mustsRep_mono hst.ext hst.pre hms
  have hcells : heap1.cells.val.length + 2 ≤ Usize.max := by
    have := hst.stateL.small_le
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
    refine ⟨ps1, T1, π', hst, ensured, hdone, hms1, ?_, ?_⟩
    · intro s h
      simp at h
    · intro x hx
      have hx' : p = x := by simpa using hx
      subst hx'
      refine ⟨c, hpr, hc, ?_, hcc, hfin⟩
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
    refine ⟨ps1, T1, π', hst, ensured, hdone, hms1, ?_, ?_⟩
    · intro s' h
      have h' : s1 = s' := by simpa using h
      subst h'
      exact hs1r
    · intro x hx
      simp at hx

/-! ## `World::record` -/

theorem MWorldL.copySource {account : SlotAccount} {W h ps T r π a}
    (state : MWorldL nodes Λ ctx w wid G W h ps T account)
    (rep : RecordRep nodes h ps r a) (stored : StoredCopy nodes W h ps π r a) :
    ChildRecord W h r := by
  obtain ⟨⟨rs,ob,eg,ledger,-⟩,slots⟩ := state.physical.led
  have cells := ledger_cells ledger.ledger state.wf (Dr := Λ.Dr) {state.ok.fits with}
  have bounds := recordCounts state.ok.plan cells slots
  exact ⟨bounds.1,nodes,ps,a,bounds.2,rep,π,stored⟩

/-- The record call keeps the actual ensure history and its physical index.
The subsequent finished recall copies the record at that same index. -/
theorem record_allocationsL
    {Ask : List Key → Place → Prop} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} {p : eval.outcome.Place} {π : Place} (hwe : WfExprs nodes)
    (hens : EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask π)
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (hp : PlaceRep nodes heap p π) (hA : Ask T π) :
    eval.query.world.World.record W heap p ⦃ r => ∃ ps' T' a id,
      EnsuredStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' id π ∧ ps'[id.val]? = some π ∧
      RecordRep nodes r.2.2 ps' r.1 a ∧ ARec.Rep w π a ∧ FinRec nodes r.2.1 r.2.2 ps' π a ⦄ := by
  unfold eval.query.world.World.record
  refine spec_bind (ensure_runL hens hM.physical hM.prefixSlots hp hA) ?_
  rintro ⟨id,W1,heap1⟩ ⟨out,T',physical,-,paid,slot,finished⟩
  have step := physical.indexed paid
  dsimp only at step slot finished
  have state := step.stateL
  have room := state.small_le
  refine spec_bind (with_call (recall_finished_slot hwe state.wf state.rep
    (placeRep_mono (nodesMono_refl nodes) step.ext hp) slot finished (by omega))) ?_
  rintro q ⟨call,copy,a,rfl,rep,exactRecord,fin,stored⟩
  have read : PrivateKeep W1 heap1 W1 heap1 :=
    ⟨.refl _,.copy call (state.copySource rep stored)⟩
  exact (spec_ok _).mpr ⟨out,T',a,id,{step with trail := step.trail.trans read},slot,rep,exactRecord,fin⟩

theorem record_specL
    {Ask : List Key → Place → Prop} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} {p : eval.outcome.Place} {π : Place} (hwe : WfExprs nodes)
    (hens : EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask π)
    (hM : MWorldL nodes Λ ctx w wid G W heap ps T) (hp : PlaceRep nodes heap p π) (hA : Ask T π) :
    eval.query.world.World.record W heap p ⦃ r => ∃ ps' T' a,
      MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' ∧ π ∈ ps' ∧
      RecordRep nodes r.2.2 ps' r.1 a ∧ ARec.Rep w π a ∧ FinRec nodes r.2.1 r.2.2 ps' π a ⦄ := by
  refine spec_mono (record_allocationsL hwe hens hM hp hA) ?_
  rintro r ⟨out,T',a,id,step,slot,rep,exactRecord,fin⟩
  exact ⟨out,T',a,step.toMStepL,List.mem_of_getElem? slot,rep,exactRecord,fin⟩

end Lemma.Link.QueryMust
