module
public import Proofs.Query.PrivateAdvance
public import Proofs.Query.RoomLedgerOperand
public import Proofs.Query.RoomLedgerClassControl
public import Proofs.Query.RoomLedgerReadSlots
public import Proofs.Query.RoomLedgerGhost
public import Proofs.Query.RustWorldRulesComputeSpec
public import Proofs.Query.RustWorldAdvance

/-! The room of `World::advance`, route B, layer 3 (rd-run-7): `advance` in the ledger form. It takes
the ledger of the world (`WorldLedger`), the static count of its universes (`UnivFits`) and
`4 * S + 2 ≤ Usize.max`, and gives the ledger back (`APostL`): `APost` with the ledger for the bounds
on the load, the roots met and the table `reached`. `compute` is a premise in the ledger form
(`ComputeLedger`, part C9b). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room

/-- The ghost places of `π` are finished (`Fact2` at the top of the stack of `ensure`). -/
def EgFin (W : eval.query.world.World) (ps : List Place) (eg : Place → List Place) (π : Place) :
    Prop :=
  ∀ x ∈ eg π, ∃ j : Nat, ps[j]? = some x ∧ W.finished.val[j]? = some true

/-- **Premise (part C9b): `compute` in the ledger** (rd-run-16). `ComputeSpec` with the ledger of
the world for the load and its room `18 * S + 2 ^ 34 ≤ Usize.max`: the world keeps its ledger, with
more places, under the same representative table of `G`; the rest as `ComputeSpec`, the record has its families
from its element sources (`FamSrc`) and the record of the size of a unit has the place alone as
family (`compOk_sizeFams`; LC's `SizeFams`, lc-run-10), and the keys `given_rules` interned at
`π` are held (`GivenHeld`, rd-run-24). `compute` finishes only places it materializes (`FinMat`)
and decides no place (`NoDec`, rd-run-26): in the Rust only `canonicalize` decides a place and
only `materialize` (at an id whose canonical place is another, finished place) and `advance` set
`finished`; `compute` calls neither `canonicalize` nor `advance` nor `ensure`. The runs of the
step are counted by the
ghost (`GhostInv`, with the determinism `SD` of the step): from a ghost whose places at `π` are
finished, `compute` gives a ghost back, exempt at `π` when it ends `Ok` (`advance` then finishes
`π`), and grown at `π` by at most the place it stops at when it ends `Err`. No premise on the
number of runs. -/
def ComputeLedger (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heap1 : eval.heap.Heap) (ctx : eval.context.Ctx) (w : World) (A' : Annotations) (wid : Bool)
    (SD : Place → List Place → Prop) (G : List Key → Prop) (Pc : List Key → Place → Prop) : Prop :=
  ∀ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (rs : Runs) (ob : List SObj) (eg : Place → List Place)
    (p : eval.outcome.Place) (π : Place), W.ctx = ctx → RequestRep heap ctx.request w.ctx.req →
    WfHeap nodes heap → CellsSmall heap → WorldLedger nodes P A N (U.current T) heap1 heap W w wid ps T rs ob →
    GhostInv nodes SD w heap W ps rs eg (fun _ => False) → EgFin W ps eg π →
    G T → PlaceRep nodes heap p π → π ∈ ps → Done w T π π → Pc T π → WaitLe w A' W ps π →
    W.wanted.val = [] → (∀ i : Nat, ps[i]? = some π → W.waiting.val[i]? = some true) →
    (∀ i : Nat, ps[i]? = some π → W.finished.val[i]? = some false) →
    (∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), ps[i]? = some π →
      W.asked.val[i]? = some v → AllFin nodes heap W ps v.val) →
    18 * S P A N + 2 ^ 34 ≤ Usize.max →
    eval.query.world.World.compute W heap p ⦃ r =>
      HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧ CellsSmall r.2.2 ∧ r.2.1.ctx = W.ctx ∧
      MemoKeep W r.2.1 ∧ KeepsW W r.2.1 ∧ FinMat W r.2.1 ∧ NoDec W r.2.1 ∧
      RecKeep W r.2.1 ∧ AskedKeep W r.2.1 (fun i => ps[i]? ≠ some π) ∧
      ∃ ps' rs' ob', ps <+: ps' ∧
        WorldLedger nodes P A N (U.current T) heap1 r.2.2 r.2.1 w wid ps' T rs' ob' ∧
        (∃ raw, PlaceRep nodes heap raw π ∧ ComputeReadPrefix nodes w wid T W heap raw π ps ps' ∧
          FundReads P A N (fun cost => ComputeWork cost W heap raw)) ∧
        RecallChain P A N (indices W) (indices r.2.1) ∧
        (∀ j : Nat, ps'[j]? = some π → ∃ v : alloc.vec.Vec eval.outcome.Place,
          r.2.1.asked.val[j]? = some v ∧ r.2.1.wanted.val.length ≤ v.val.length ∧ v.val.length ≤ Pid P A N) ∧
        match r.1 with
        | .Ok rc => (LeafW w π → ps' = ps) ∧ GhostInv nodes SD w r.2.2 r.2.1 ps' rs' eg (· = π) ∧
            r.2.1.wanted = W.wanted ∧ GivenHeld r.2.2 π ∧ FormFrames nodes r.2.2 w π ∧
            ∃ a, RecordRep nodes r.2.2 ps' rc a ∧ ARec.Rep w π a ∧
            FamSrc w (recOf nodes r.2.1 r.2.2 ps') π a ∧
            ∀ (Φ : Frame) (m u : Nat), π = ⟨Φ, .sizeOf m u⟩ → ∀ σ ∈ a.families, σ = π
        | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ (DemE w π σ ∧ OperandNeed w π σ) ∧ Unfin r.2.1 ps' σ ∧
            (∀ x ∈ r.2.1.wanted.val, x ∈ W.wanted.val ∨
              ∃ σ', PlaceRep nodes r.2.2 x σ' ∧ MayReadOwn w π σ' ∧ σ' ∈ ps') ∧
            (∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), ps'[i]? = some π →
              r.2.1.asked.val[i]? = some v →
              FinOr nodes r.2.2 r.2.1 ps' v.val (q :: r.2.1.wanted.val)) ∧
            ∃ eg', GhostInv nodes SD w r.2.2 r.2.1 ps' rs' eg' (fun _ => False) ∧
              (∀ ρ, ρ ≠ π → eg' ρ = eg ρ) ∧ ∀ x ∈ eg' π, x ∈ eg π ∨ x = σ ⦄

/-- Physical growth by canonicalization is either a lookup at one of the
class cursors or the final intern of its decided endpoint. -/
def CanonDestination (w : World) (T : List Key) (raw p : Place) : Prop :=
  CursorOrigin w T raw p ∨ Done w T raw p

/-- The state after the optional canonicalization of this stack slot. The
intermediate table is fixed by the translated call and its physical representation. -/
def CanonAllocation (nodes : List ir.program.Node) (w : World) (wid : Bool) (id : Usize)
    (raw : Place) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (old : List Place) (T0 : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (before : List Place) (T : List Key) : Prop :=
  (W = W0 ∧ heap = heap0 ∧ before = old ∧ T = T0) ∨
    ∃ r, W0.canon.val[id.val]? = some none ∧ W0.canonicalize heap0 id = ok (r,W,heap) ∧ WorldRep nodes heap W w wid before T ∧
      ∀ p ∈ before, p ∈ old ∨ CanonDestination w T raw p

/-- Slot growth on one real advance. The canonicalization, abstract-step
reads and inverse materialization use their own allocating tables. -/
inductive DecidedAllocation (nodes : List ir.program.Node) (w : World) (wid : Bool)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (before : List Place)
    (T : List Key) (src : Place) (id : Usize) : List Place → Prop where
  | unchanged : DecidedAllocation nodes w wid W heap before T src id before
  | compute {raw out} (done : Done w T src src) (place : PlaceRep nodes heap raw src)
      (reads : ComputeReadPrefix nodes w wid T W heap raw src before out) :
      DecidedAllocation nodes w wid W heap before T src id out
  | image {out a W' heap' c} (target : W.canon.val[id.val]? = some (some c)) (different : c.val ≠ id.val) (call : W.materialize heap id c = ok (W',heap'))
      (slot : before[id.val]? = some src) (input : WorldRep nodes heap W w wid before T)
      (kept : before <+: out) (world : WorldRep nodes heap' W' w wid out T)
      (wf : WfHeap nodes heap') (fam : FamInv nodes w W' heap' out) (ctx : W'.ctx = W.ctx)
      (record : FinRec nodes W' heap' out src a)
      (images : out.toFinset = before.toFinset ∪ (a.families ++ a.reads).toFinset) :
      DecidedAllocation nodes w wid W heap before T src id out

def AdvanceAllocation (nodes : List ir.program.Node) (w : World) (wid : Bool) (id : Usize)
    (src : Place) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (old : List Place) (T0 : List Key) (out : List Place) (T : List Key) : Prop :=
  ∃ W heap before, CanonAllocation nodes w wid id src W0 heap0 old T0 W heap before T ∧
    W.ctx = W0.ctx ∧ before <+: out ∧ DecidedAllocation nodes w wid W heap before T src id out

/-- Two remaining stages after removing ordinary reads and inverse images
from the fresh-slot obligation. Both retain the actual call and the boundary
at which the physical index was still absent. -/
def OtherAdvanceSlot (nodes : List ir.program.Node) (w : World) (wid : Bool)
    (id : Usize) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (T : List Key) (src p : Place) (out : List Place) : Prop :=
  (∃ r W heap slots, W0.canonicalize heap0 id = ok (r,W,heap) ∧
    WorldRep nodes heap W w wid slots T ∧ p ∈ slots ∧ W0.canon.val[id.val]? = some none ∧ CanonDestination w T src p) ∨
  Done w T src src ∧ ∃ (W : eval.query.world.World), ∃ heap raw res W1 heap1 initial W2 reads slots,
    W.ctx = W0.ctx ∧ PlaceRep nodes heap raw src ∧
    W.astep heap raw = ok (.Ok res,W1,heap1) ∧ IdSetRep initial [] ∧
    W1.compute_loop res.reads initial 0#usize = ok (worldFields W2 reads) ∧
    WorldRep nodes heap1 W2 w wid slots T ∧ p ∉ slots ∧ ∃ afterGiven,
      W2.ctx = W0.ctx ∧ GivenPass nodes w wid T src W2 heap1 raw res.rep reads initial slots afterGiven ∧ afterGiven <+: out ∧
      ((p ∈ afterGiven ∧ (∃ l fb, src.expr = .given l fb) ∧ ¬ LeafW w src) ∨ (p ∉ afterGiven ∧ RuleDestination nodes W0.ctx w wid T src p))

theorem advance_slot_destination {nodes w wid id src W0 heap0 old T0 out T p}
    (turn : AdvanceAllocation nodes w wid id src W0 heap0 old T0 out T)
    (fresh : p ∉ old) (inside : p ∈ out) :
    (W0.canon.val[id.val]? ≠ some (some id) ∧ ReadDestination nodes W0.ctx w wid T src p) ∨
      (∃ τ, Done w T src src ∧ MayReadOwn w src τ ∧ ReadDestination nodes W0.ctx w wid T τ p) ∨
      OtherAdvanceSlot nodes w wid id W0 heap0 T src p out := by
  obtain ⟨W,heap,before,canon,context,pre,stage⟩ := turn
  by_cases was : p ∈ before
  · rcases canon with ⟨_,_,rfl,_⟩ | ⟨r,undecided,call,world,effects⟩
    · exact (fresh was).elim
    · exact Or.inr (Or.inr (Or.inl ⟨r,W,heap,before,call,world,was,undecided,(effects p was).resolve_left fresh⟩))
  cases stage with
  | unchanged => exact (was inside).elim
  | image target different call slot input kept world wf fam ctx fin union =>
    have mem := List.mem_toFinset.mpr inside
    rw [union] at mem
    have img := List.mem_toFinset.mp ((Finset.mem_union.mp mem).resolve_left (fun h => was (List.mem_toFinset.mp h)))
    have raw : W0.canon.val[id.val]? ≠ some (some id) := by
      rcases canon with ⟨rfl,_⟩ | ⟨_,uncached,_⟩
      · rw [target]; exact fun eq => different (congrArg (fun x : Usize => x.val) (Option.some.inj (Option.some.inj eq)))
      · simp [uncached]
    exact Or.inl ⟨raw,Or.inr ⟨_,_,_,_,ctx.trans context,wf,world,fam,⟨_,_,_,_,_,input,slot,call,kept,was,target,different,fresh_slot_index kept was inside⟩,fin,List.mem_append.mpr (List.mem_append.mp img).symm⟩⟩
  | compute done place reads =>
    have paid {slots} (covers : ReadSlots nodes W.ctx w wid T (MayReadOwn w src) before slots) (mem : p ∈ slots) :
        ∃ τ, Done w T src src ∧ MayReadOwn w src τ ∧ ReadDestination nodes W0.ctx w wid T τ p := by
      obtain ⟨τ,own,dest⟩ := (covers p mem).resolve_left was
      exact ⟨τ,done,own,context ▸ dest⟩
    cases reads with
    | suspended call world covers => exact Or.inr (Or.inl (paid covers inside))
    | @rules res W1 heap1 initial W2 reads slots afterGiven out call empty loop world covers ctx2 pass kept tail =>
      by_cases read : p ∈ slots
      · exact Or.inr (Or.inl (paid covers read))
      · refine Or.inr (Or.inr (Or.inr ⟨done,_,_,_,_,_,_,_,_,_,_,context,place,call,empty,loop,world,read,afterGiven,ctx2.trans context,pass,kept,?_⟩))
        by_cases present : p ∈ afterGiven
        · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,changed⟩ := pass
          exact .inl ⟨present,changed (fun eq => read (eq ▸ present))⟩
        · exact .inr ⟨present,context ▸ (tail p inside).resolve_left present⟩

/-- **What `advance` gives in the ledger**: `APost` with the ledger of the world in place of the
bounds on the load, the roots met and the table `reached`, and of the bound on the places wanted. -/
def APostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heap1 : eval.heap.Heap) (w : World) (wid : Bool) (SD : Place → List Place → Prop)
    (eg : Place → List Place) (G : List Key → Prop)
    (ρ : Place) (id : Usize) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (T0 : List Key)
    (y : core.result.Result Unit eval.outcome.Place × eval.query.world.World × eval.heap.Heap) :
    Prop :=
  AdvanceRun (ledgerCheck P A N) W0 heap0 id y ∧ y.2.1.wanted.val.length ≤ Pid P A N ∧
  HeapExtends heap0 y.2.2 ∧ WfHeap nodes y.2.2 ∧ CellsSmall y.2.2 ∧ y.2.1.ctx = W0.ctx ∧
  MemoKeep W0 y.2.1 ∧ KeepsW W0 y.2.1 ∧
  RecKeep W0 y.2.1 ∧ AskedKeep W0 y.2.1 (fun i => i ≠ id.val) ∧
  ∃ ps T rs ob, ps0 <+: ps ∧ T0 <+: T ∧ (RootsFirst w T0 (Place.path ρ) → T = T0) ∧ G T ∧
    AdvanceAllocation nodes w wid id ρ W0 heap0 ps0 T0 ps T ∧
    WorldLedger nodes P A N (U.current T) heap1 y.2.2 y.2.1 w wid ps T rs ob ∧
    ∃ eg', GhostInv nodes SD w y.2.2 y.2.1 ps rs eg' (fun _ => False) ∧
    (∀ ρ', ρ' ≠ ρ → eg' ρ' = eg ρ') ∧
    match y.1 with
    | .Ok _ => y.2.1.wanted = W0.wanted ∧ y.2.1.finished.val[id.val]? = some true ∧
        (LeafW w ρ → RootsFirst w T0 (Place.path ρ) →
          ∀ p ∈ ps, p ∈ ps0 ∨ FixedWalkSlot w T0 p)
    | .Err q => ∃ σ, PlaceRep nodes y.2.2 q σ ∧ Unfin y.2.1 ps σ ∧
        (∀ x ∈ eg' ρ, x ∈ eg ρ ∨ x = σ) ∧
        (∀ v : alloc.vec.Vec eval.outcome.Place, y.2.1.asked.val[id.val]? = some v →
          FinOr nodes y.2.2 y.2.1 ps v.val (q :: y.2.1.wanted.val)) ∧
        ((y.2.1.wanted = W0.wanted ∧ W0.canon.val[id.val]? = some none ∧
            ∃ π s n before, CanonPrefix w T0 ps0 id ρ T before s π ∧ before <+: ps ∧ (∀ retrySlots, ps <+: retrySlots → retrySlots[id.val]? = some ρ) ∧
            FirstRoot (Place.path π) s n ∧
            ClassWait nodes w wid T ((Place.path π).take n) before ps y.2.1 y.2.2 q σ) ∨
         (y.2.1.wanted = W0.wanted ∧ Done w T ρ σ ∧ σ ≠ ρ ∧ ∃ j : Usize, ps[j.val]? = some σ ∧
            y.2.1.canon.val[id.val]? = some (some j) ∧ y.2.1.canon.val[j.val]? = some (some j)) ∨
         (Done w T ρ ρ ∧ (DemE w ρ σ ∧ OperandNeed w ρ σ) ∧
            ∀ x ∈ y.2.1.wanted.val, x ∈ W0.wanted.val ∨
            ∃ σ', PlaceRep nodes y.2.2 x σ' ∧ MayReadOwn w ρ σ' ∧ σ' ∈ ps))

section Advance

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heap1 : eval.heap.Heap}

/-- **The families of a computed record step to finished records** (rd-run-17): `FamSrc` over the
records of the world gives `FamOk`; a source with no record has no families (`noRec`). -/
theorem famOk_of_famSrc {w : World} {wid : Bool} {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hr : WorldRep nodes heap W w wid ps T) {π : Place}
    {a : ARec} (ha : ARec.Rep w π a) (hfs : FamSrc w (recOf nodes W heap ps) π a) :
    FamOk nodes w W heap ps π a := by
  intro σ hσ
  rcases hfs σ hσ with e | ⟨ρ, hρ, hσ'⟩
  · exact Or.inl e
  · right
    by_cases hx : ∃ b, FinRec nodes W heap ps ρ b
    · refine ⟨ρ, Classical.choose hx,
        famStep_of_srcs (fun x => (recOf_cases hr x).symm) ha hρ, Classical.choose_spec hx, ?_⟩
      unfold recOf at hσ'
      simp only [hx, ↓reduceDIte] at hσ'
      exact hσ'
    · unfold recOf at hσ'
      simp [hx, noRec] at hσ'

/-- **The decided part of `advance` in the ledger**: `decided_spec` with the ledger of the world
for its bounds. -/
theorem decided_ledger_spec {w : World} {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {wid : Bool} {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : StaticFits P A N U Dr heap1) (bound : SlotBound P A N U) (hn : WfExprs nodes) {G : List Key → Prop}
    {Pc : List Key → Place → Prop} {ρ : Place}
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {rs : Runs} {ob : List SObj} {SD : Place → List Place → Prop} {eg : Place → List Place}
    {id c : Usize} (hC : ComputeLedger nodes P A N U heap1 W0.ctx w A' wid SD G Pc)
    (hP : Done w T ρ ρ → Pc T ρ)
    (hext : HeapExtends heap0 heap) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (hctx : W.ctx = W0.ctx)
    (hreq : RequestRep heap W0.ctx.request w.ctx.req)
    (hkp : KeepsR W0 W) (hfm : FinMat W0 W) (hps : ps0 <+: ps) (hpre : T0 <+: T) (stable : RootsFirst w T0 (Place.path ρ) → T = T0)
    (ready : ReadyAt (ledgerCheck P A N) W0 heap0 id W heap)
    (canonical : CanonAllocation nodes w wid id ρ W0 heap0 ps0 T0 W heap ps T)
    (origins : RootsFirst w T0 (Place.path ρ) → ∀ p ∈ ps, p ∈ ps0 ∨ FixedWalkSlot w T0 p) (hG : G T)
    (h : WorldLedger nodes P A N (U.current T) heap1 heap W w wid ps T rs ob)
    (hgh : GhostInv nodes SD w heap W ps rs eg (fun _ => False)) (heg : EgFin W ps eg ρ)
    (hid : ps[id.val]? = some ρ)
    (hfin0 : W0.finished.val[id.val]? = some false) (hfid : W.finished.val[id.val]? ≠ some true)
    (hc : W.canon.val[id.val]? = some (some c))
    (hwait : WaitLe w A' W ps ρ)
    (hwant0 : W0.wanted.val = []) (hwt : W.waiting.val[id.val]? = some true)
    (hask : ∀ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[id.val]? = some v →
      AllFin nodes heap W ps v.val)
    (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max) :
    (if c != id
      then do
        let b2 ← alloc.vec.Vec.index_usize W.finished c
        if b2
        then do
          let (self1, heap1) ← eval.query.world.World.materialize W heap id c
          ok (core.result.Result.Ok (), self1, heap1)
        else do
          let p ← eval.query.table.PlaceTable.place W.table c
          ok (core.result.Result.Err p, W, heap)
      else do
        let p ← eval.query.table.PlaceTable.place W.table id
        let (r, self1, heap1) ← eval.query.world.World.compute W heap p
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val => do
          let pt ← eval.query.table.PlaceTable.set self1.table id val
          let (_, index_mut_back) ← alloc.vec.Vec.index_mut_usize self1.finished id
          let (_, index_mut_back1) ← alloc.vec.Vec.index_mut_usize self1.asked id
          let v := index_mut_back true
          let v1 := index_mut_back1 (alloc.vec.Vec.new eval.outcome.Place)
          ok (core.result.Result.Ok (),
            { self1 with table := pt, finished := v, asked := v1 }, heap1)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame eval.outcome.Place) residual
          ok (r1, self1, heap1)) ⦃ APostL nodes P A N U heap1 w wid SD eg G ρ id W0 heap0 ps0 T0 ⦄ := by
  have hroom4 : 4 * S P A N + 2 ≤ Usize.max := by omega
  have checkpoint := ledgerHeap h.ledger hw hcs (hf.current bound T).toStaticFits
  have hnd := h.rep.table.2.1
  obtain ⟨π, π', v, ks, hπ, hπ', hv, hks, -, -, hcc, hd⟩ := h.rep.canon id.val c hc
  rw [hid] at hπ
  cases hπ
  by_cases hne : c = id
  · -- its own canonical place: computed
    have hne' := hne.symm
    subst hne'
    rw [hid] at hπ'
    cases hπ'
    have hunf : ∀ i : Nat, ps[i]? = some ρ → W.finished.val[i]? = some false := by
      intro i hi
      rw [idx_eq hnd hi hid]
      have hfl : id.val < W.finished.val.length := by
        rw [h.rep.finishedLen]; exact (List.getElem?_eq_some_iff.mp hid).1
      obtain ⟨b, hb⟩ : ∃ b, W.finished.val[id.val]? = some b := ⟨_, List.getElem?_eq_getElem hfl⟩
      cases b
      · exact hb
      · exfalso
        rcases hfm id.val hb with h0 | ⟨c', hc', hne⟩
        · rw [hfin0] at h0; cases h0
        · rw [hc] at hc'
          cases hc'
          exact hne rfl
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    refine spec_bind (with_call (placeTable_place_spec h.rep.table hid)) ?_
    rintro p ⟨place,hp, -⟩
    have computeSpec := hC W heap ps T rs ob eg p ρ hctx hreq hw hcs h hgh heg hG hp
      (List.mem_of_getElem? hid) hd (hP hd) hwait
      (by rw [hkp.1.1.2.2.2]; exact hwant0) (fun i hi => by rw [idx_eq hnd hi hid]; exact hwt) hunf
      (fun i v hi hv => by rw [idx_eq hnd hi hid] at hv; exact hask v hv) hroom
    obtain ⟨⟨r,W1,heap1'⟩,computed,hext1,hw1,hcs1,hctx1,memo1,hkw1,hfm1,hnd1,hrk1,hak1,ps1,rs1,ob1,hps1,h1,readPrefix,chain,batch,hres⟩ := spec_imp_exists computeSpec
    simp only [computed,bind_ok,Std.uncurry_apply_pair]
    dsimp only at hres
    obtain ⟨raw,atRaw,reads,work⟩ := readPrefix
    obtain ⟨frame,expr⟩ := Lemma.Machine.placeRep_inj hn hw atRaw hp
    have same : raw = p := place_ext (by rw [frame]) (by rw [expr])
    subst raw
    have charged := ledgerHeap h1.ledger hw1 hcs1 (hf.current bound T).toStaticFits
    obtain ⟨asked,atAsked,wantedSize,askedSize⟩ := batch id.val (getElem?_of_prefix hps1 hid)
    have produced : AdvanceAllocation nodes w wid id ρ W0 heap0 ps0 T0 ps1 T :=
      ⟨W,heap,ps,canonical,hctx,hps1,.compute hd atRaw reads⟩
    -- `compute` leaves `id` unfinished: it finishes only places whose canonical place is another
    have hfW1 : W1.finished.val[id.val]? = some false := by
      have hid1 : ps1[id.val]? = some ρ := getElem?_of_prefix hps1 hid
      have hfl : id.val < W1.finished.val.length := by
        rw [h1.rep.finishedLen]; exact (List.getElem?_eq_some_iff.mp hid1).1
      obtain ⟨b, hb⟩ : ∃ b, W1.finished.val[id.val]? = some b := ⟨_, List.getElem?_eq_getElem hfl⟩
      cases b
      · exact hb
      · exfalso
        rcases hfm1 id.val hb with h0 | ⟨c', hc', hne⟩
        · rw [hunf id.val hid] at h0; cases h0
        · have hc1 : W1.canon.val[id.val]? = some (some id) := hkw1.2.1 id.val id hc
          rw [hc1] at hc'
          cases hc'
          exact hne rfl
    have hrk : RecKeep W0 W1 := recKeep_trans hkp.2.1 hkp.1.1.1 hrk1
    have hak : AskedKeep W0 W1 (fun i => i ≠ id.val) :=
      askedKeep_trans (askedKeep_sub hkp.1.2 fun _ _ => trivial)
        (askedKeep_sub hak1 fun i hi he => hi (idx_eq hnd he hid))
    cases r with
    | Err q =>
      obtain ⟨σ, hσ, hdem, hun, hwant, hfo, eg', hgh', heq', hsub'⟩ := hres
      simp only [branch_err', bind_ok, from_residual_err', spec_ok]
      refine ⟨.decide hfin0 ready checkpoint (.compute hc place computed charged asked atAsked wantedSize askedSize reads work chain rfl),wantedSize.trans askedSize,
        heapExtends_trans hext hext1, hw1, hcs1, hctx1.trans hctx, hkp.2.2.trans memo1, keepsW_trans hkp.1.1 hkw1,
        hrk, hak, ps1, T, rs1, ob1, hps.trans hps1, hpre, stable, hG, produced, h1, eg', hgh', heq', σ,
        hσ, hun, hsub',
        fun v hv => hfo id.val v (getElem?_of_prefix hps1 hid) hv,
        Or.inr (Or.inr ⟨hd, hdem, fun x hx => ?_⟩)⟩
      rcases hwant x hx with hx' | hx'
      · left
        rw [← hkp.1.1.2.2.2]
        exact hx'
      · right
        exact hx'
    | Ok rc =>
      obtain ⟨leafSlots, hgh1, hwant, hgiven, hframes, a, hra, har, hfs, -⟩ := hres
      simp only [branch_ok', bind_ok]
      have hid1 : ps1[id.val]? = some ρ := getElem?_of_prefix hps1 hid
      have hidl1 : id.val < ps1.length := (List.getElem?_eq_some_iff.mp hid1).1
      refine spec_bind (with_call (placeTable_set_spec h1.rep.table hidl1 rc)) ?_
      rintro t ⟨write,ht, htp, hti, htr⟩
      have hfl : id.val < W1.finished.val.length := by rw [h1.rep.finishedLen]; exact hidl1
      have hal : id.val < W1.asked.val.length := by rw [h1.rep.askedLen]; exact hidl1
      simp only [index_mut_usize_ok (List.getElem?_eq_getElem hfl),
        index_mut_usize_ok (List.getElem?_eq_getElem hal), bind_ok]
      have hrl : id.val < W1.table.records.val.length := by rw [h1.rep.table.2.2.1]; exact hidl1
      have htid : t.records.val[id.val]? = some rc := by
        rw [htr, List.getElem?_set_self hrl]
      have hfin1 : (alloc.vec.Vec.set W1.finished id true).val[id.val]? = some true := by
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self hfl]
      obtain ⟨k1, k2, k3, -⟩ := hkw1
      have hfk : ∀ i : Nat, W1.finished.val[i]? = some true →
          (alloc.vec.Vec.set W1.finished id true).val[i]? = some true := fun i hi => by
        rw [alloc.vec.Vec.set_val_eq]; exact set_true_of _ hi
      have hav : (alloc.vec.Vec.set W1.asked id (alloc.vec.Vec.new eval.outcome.Place)).val =
          W1.asked.val.set id.val (alloc.vec.Vec.new eval.outcome.Place) :=
        alloc.vec.Vec.set_val_eq _ _ _
      have small (plan : P.queryRoom A N ≤ roomCap) : SmallRecord heap1' rc := by
        have counts := recordCounts plan (ledger_cells h1.ledger hw1 (hf.current bound T).toStaticFits)
          ((length_le_card h1.ledger.psNodup h1.ledger.places).trans (bound T))
        exact ⟨counts.1,nodes,ps1,a,counts.2,hra⟩
      refine (spec_ok _).mpr ⟨.decide hfin0 ready checkpoint (.compute hc place computed charged asked atAsked wantedSize askedSize reads work chain ⟨t,write,small,htr,rfl⟩),wantedSize.trans askedSize,
        heapExtends_trans hext hext1, hw1, hcs1, hctx1.trans hctx, hkp.2.2.trans memo1,
        keepsW_trans hkp.1.1 ⟨fun i hi => hfk i (k1 i hi), k2, k3, rfl⟩, recKeep_set hrk hfin0 htr,
        fun i v hi hv => ?_, ps1, T, rs1, ob1,
        hps.trans hps1, hpre, stable, hG, produced,
        ⟨?_, ledger_world h1.ledger rfl rfl h1.ledger.places h1.ledger.psNodup,
          fun i j hij hne => h1.mat i j hij hne,
          famInv_finish h1.fams hid1 hfW1 (alloc.vec.Vec.set_val_eq _ _ _) rfl htr hrl hra
            fun c' hc' => ⟨fun _ => ⟨famOk_of_famSrc h1.rep har hfs, hgiven, hframes⟩, fun hne' => absurd
              (by have := k2 _ _ hc; rw [this] at hc'; cases hc'; rfl) hne'⟩⟩, eg,
        ghost_finish hgh1 h1.rep.table.2.1 hid1 (alloc.vec.Vec.set_val_eq _ _ _)
          (fun i hi => by
            show (alloc.vec.Vec.set W1.asked id (alloc.vec.Vec.new eval.outcome.Place)).val[i]? = _
            rw [hav, List.getElem?_set_ne (Ne.symm hi)]) rfl,
        fun _ _ => rfl, by rw [hwant, hkp.1.1.2.2.2], hfin1, ?_⟩
      · show (alloc.vec.Vec.set W1.asked id (alloc.vec.Vec.new eval.outcome.Place)).val[i]? = some v
        rw [hav, List.getElem?_set_ne (Ne.symm hi)]
        exact hak i v hi hv
      · have h1 := h1.rep
        refine ⟨h1.kind, ht, h1.canonLen, h1.swapsLen, ?_, h1.waitingLen, ?_, h1.undecided,
          h1.canon, ?_, h1.classes, h1.reached, h1.renamer, h1.swapsLe, ?_, ?_, h1.depths,
          h1.rowsLimit, h1.depthLimit, ?_, h1.globals, ?_, ?_⟩
        · rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact h1.finishedLen
        · rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact h1.askedLen
        · intro i π0 r0 hπ0 hfi hri
          by_cases hi : i = id.val
          · subst hi
            rw [hid1] at hπ0
            cases hπ0
            rw [htid] at hri
            cases hri
            exact ⟨a, hra, har⟩
          · have hfi' : W1.finished.val[i]? = some true := by
              rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hi)] at hfi
              exact hfi
            have hri' : W1.table.records.val[i]? = some r0 := by
              rw [htr, List.getElem?_set_ne (Ne.symm hi)] at hri
              exact hri
            exact h1.finished i π0 r0 hπ0 hfi' hri'
        · intro i π0 v hπ0 hv
          change (alloc.vec.Vec.set W1.asked id (alloc.vec.Vec.new eval.outcome.Place)).val[i]? =
            some v at hv
          rw [hav] at hv
          by_cases hi : i = id.val
          · subst hi
            rw [List.getElem?_set_self hal] at hv
            cases hv
            intro x hx
            simp [alloc.vec.Vec.new] at hx
          · rw [List.getElem?_set_ne (Ne.symm hi)] at hv
            exact h1.askedDem i π0 v hπ0 hv
        · intro i v hwi hfi hv
          change (alloc.vec.Vec.set W1.asked id (alloc.vec.Vec.new eval.outcome.Place)).val[i]? =
            some v at hv
          rw [hav] at hv
          by_cases hi : i = id.val
          · subst hi
            rw [List.getElem?_set_self hal] at hv
            cases hv
            intro x hx
            simp [alloc.vec.Vec.new] at hx
          · rw [List.getElem?_set_ne (Ne.symm hi)] at hv
            replace hfi : (W1.finished.val.set id.val true)[i]? = some false := by
              rw [← alloc.vec.Vec.set_val_eq]; exact hfi
            have hil : i < W1.finished.val.length := by
              have := (List.getElem?_eq_some_iff.mp hfi).1
              rw [List.length_set] at this; exact this
            exact allFin_mono (heapExtends_refl _) (List.prefix_refl _) hfk
              (h1.askedFin i v hwi (of_set_true hfi (List.getElem?_eq_getElem hil)) hv)
        · intro i v hv
          change (alloc.vec.Vec.set W1.asked id (alloc.vec.Vec.new eval.outcome.Place)).val[i]? =
            some v at hv
          rw [hav] at hv
          by_cases hi : i = id.val
          · subst hi
            rw [List.getElem?_set_self hal] at hv
            cases hv
            simp [alloc.vec.Vec.new]
          · rw [List.getElem?_set_ne (Ne.symm hi)] at hv
            exact h1.askedNodup i v hv
        · intro i hfi
          show ∃ j : Usize, W1.canon.val[i]? = some (some j)
          by_cases hi : i = id.val
          · subst hi; exact ⟨_, k2 _ _ hc⟩
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hi)] at hfi
            exact h1.finCanon i hfi
        · intro i j hfi hcj
          change W1.canon.val[i]? = some (some j) at hcj
          show (alloc.vec.Vec.set W1.finished id true).val[j.val]? = some true
          by_cases hi : i = id.val
          · subst hi
            rw [k2 _ _ hc] at hcj
            cases hcj
            exact hfin1
          · rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hi)] at hfi
            exact hfk _ (h1.canonFin i j hfi hcj)
      · intro leaf fixed p' mem
        exact origins fixed p' (leafSlots leaf ▸ mem)
  · -- another place
    have hne' : (c != id) = true := bne_iff_ne.mpr hne
    simp only [hne', ↓reduceIte]
    have hcl : c.val < W.finished.val.length := by
      rw [h.rep.finishedLen]; exact (List.getElem?_eq_some_iff.mp hπ').1
    obtain ⟨b, hb⟩ : ∃ b, W.finished.val[c.val]? = some b := ⟨_, List.getElem?_eq_getElem hcl⟩
    rw [index_usize_ok hb, bind_ok]
    have hρc : π' ≠ ρ := by
      intro e
      subst e
      exact hne (id_eq_of_place hnd hπ' hid)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine spec_bind (with_call (placeTable_place_spec h.rep.table hπ')) ?_
      rintro p ⟨place,hp, -⟩
      refine (spec_ok _).mpr ⟨.decide hfin0 ready checkpoint (.wait hc hne hb place),
        by change W.wanted.val.length ≤ _; rw [hkp.1.1.2.2.2,hwant0]; exact Nat.zero_le _,
        hext, hw, hcs, hctx, hkp.2.2, keepsW_of_keeps hkp.1.1, hkp.2.1,
        askedKeep_sub hkp.1.2 fun _ _ => trivial, ps, T, rs, ob, hps, hpre, stable, hG, ⟨W,heap,ps,canonical,hctx,List.prefix_refl _,.unchanged⟩, h, eg, hgh,
        fun _ _ => rfl, π', hp, unfin_of hnd hπ' hb, fun x hx => Or.inl hx,
        fun v hv => finOr_of_allFin (hask v hv) _,
        Or.inr (Or.inl ⟨hkp.1.1.2.2.2, hd, hρc, c, hπ', hc, hcc⟩)⟩
    · simp only [↓reduceIte]
      have hfidW : W.finished.val[id.val]? = some false := by
        have hil : id.val < W.finished.val.length := by
          rw [h.rep.finishedLen]; exact (List.getElem?_eq_some_iff.mp hid).1
        obtain ⟨b', hb'⟩ : ∃ b', W.finished.val[id.val]? = some b' :=
          ⟨_, List.getElem?_eq_getElem hil⟩
        cases b'
        · exact hb'
        · exact absurd hb' hfid
      obtain ⟨⟨W2,heap2⟩,materialized,inverse,he2,hw2,hcs2,⟨W',t,hGr,hW2,htp,hti,r',htr⟩,
          ps2,hps2,h2,hf2,src,a,atSrc,record,images⟩ := spec_imp_exists
        (materialize_ledger_slots E h64 (hf.current bound T) hn hw hcs h hc hfidW hb hv
          (matCover_of_inv h hc hb (fun e => hne (usize_ext e)) hv) hroom4)
      simp only [materialized,bind_ok,Std.uncurry_apply_pair,spec_ok]
      dsimp only at h2 hf2 hW2 record
      cases Option.some.inj (atSrc.symm.trans hid)
      have ctx2 : W2.ctx = W.ctx := by
        rw [hW2]
        obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := hGr
        rfl
      have produced : AdvanceAllocation nodes w wid id ρ W0 heap0 ps0 T0 ps2 T :=
        ⟨W,heap,ps,canonical,hctx,hps2,.image hc (fun eq => hne (usize_ext eq)) materialized hid h.rep hps2 h2.rep hw2 h2.fams ctx2 record images⟩
      have hkW2 : Keeps W W2 := by
        obtain ⟨k1, k2, k3, k4⟩ := keeps_grown hGr
        refine ⟨fun i hi => ?_, fun i j hi => ?_, ?_, ?_⟩
        · show W2.finished.val[i]? = some true
          rw [hW2]
          show (W'.finished.set id true).val[i]? = some true
          rw [alloc.vec.Vec.set_val_eq]
          exact set_true_of _ (k1 i hi)
        · rw [hW2]; exact k2 i j hi
        · rw [hW2]; exact k3
        · rw [hW2]; exact k4
      have hakW2 : AskedKeep W W2 (fun _ => True) := by
        rw [hW2]; exact askedKeep_grown hGr _
      refine ⟨.decide hfin0 ready checkpoint (.inverse hc hne hb materialized inverse),
        by
          change W2.wanted.val.length ≤ _
          rw [hkW2.2.2.2,hkp.1.1.2.2.2,hwant0]
          exact Nat.zero_le _,
        heapExtends_trans hext he2, hw2, hcs2, ?_, ?_, ?_, ?_, ?_, ps2, T, rs, ob, hps.trans hps2,
        hpre, stable, hG, produced, h2, eg, ghost_keep hgh h.rep h2.rep he2 hps2 hkW2.1 hkW2.2.2.1
          (askedKeep_sub hakW2 fun _ _ => trivial) (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl),
        fun _ _ => rfl, ?_, hf2, ?_⟩
      · rw [hW2]
        obtain ⟨t', c', s', f', wt', a', r', rfl, -⟩ := hGr
        exact hctx
      · rw [hW2]; exact hkp.2.2.trans (keepsR_grown hGr).2.2
      · apply keepsW_of_keeps
        unfold Keeps
        obtain ⟨k1, k2, k3, k4⟩ := keeps_trans hkp.1.1 (keeps_grown hGr)
        refine ⟨fun i hi => ?_, fun i j hi => ?_, ?_, ?_⟩
        · show W2.finished.val[i]? = some true
          rw [hW2]
          show (W'.finished.set id true).val[i]? = some true
          rw [alloc.vec.Vec.set_val_eq]
          by_cases e : i = id.val
          · subst e
            have hl' : id.val < W'.finished.val.length := by
              by_contra hc'
              have := (List.getElem?_eq_some_iff.mp (k1 _ hi)).1
              omega
            rw [List.getElem?_set_self hl']
          · rw [List.getElem?_set_ne (Ne.symm e)]
            exact k1 i hi
        · show W2.canon.val[i]? = some (some j)
          rw [hW2]
          exact k2 i j hi
        · rw [hW2]
          exact k3
        · rw [hW2]
          exact k4
      · rw [hW2]
        exact recKeep_set (recKeep_trans hkp.2.1 hkp.1.1.1 (keepsR_grown hGr).2.1) hfin0 htr
      · rw [hW2]
        exact askedKeep_trans (askedKeep_sub hkp.1.2 fun _ _ => trivial) (askedKeep_grown hGr _)
      · rw [hW2]
        obtain ⟨t', c', s', f', wt', a', r', rfl, -⟩ := hGr
        exact hkp.1.1.2.2.2

      · intro _ fixed
        exact (hρc (loop_fixed hd.choose_spec.1 (fun n hr _ =>
          firstMet_find ((rootsFirst_prefix hpre fixed) n hr)))).elim

/-- **`World::advance` in the ledger** of the place `ρ` of `id`: one move of the demand for it
(`APostL`). With `ComputeLedger` (part C9b), the walk in the ledger (`WalkLedger`, layer 5) and, when
the place is not decided, the model and the cover of its canonicalization (`CanonModel`,
`CanonCover`); the room is `4 * S + 2 ≤ Usize.max`. The place waits and the places asked for by it
are finished (`ensure` gives both). -/
theorem advance_ledger_spec (hn : WfExprs nodes) {w : World} {A' : Annotations} {L : Limits}
    (E : Demand.Env w A' L) {wid : Bool} {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : StaticFits P A N U Dr heap1) (bound : SlotBound P A N U) {Wk : Key → Prop}
    {G : List Key → Prop} {Pc : List Key → Place → Prop}
    {ρ : Place} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {SD : Place → List Place → Prop} {eg : Place → List Place}
    (hC : ComputeLedger nodes P A N U heap1 W.ctx w A' wid SD G Pc)
    {ps : List Place} {T : List Key} {rs : Runs} {ob : List SObj}
    (hP : ∀ T', T <+: T' → Done w T' ρ ρ → Pc T' ρ)
    (hwalk : CurrentWalk nodes P A N U heap1 W.ctx w wid Wk)
    (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hsite : SiteSpec nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WorldLedger nodes P A N (U.current T) heap1 heap W w wid ps T rs ob)
    (hgh : GhostInv nodes SD w heap W ps rs eg (fun _ => False)) (heg : EgFin W ps eg ρ)
    (hG : G T) (tables : ∀ t, G t → GoodMet w t) {id : Usize}
    (hid : ps[id.val]? = some ρ)
    (hM : W.canon.val[id.val]? = some none →
      ∃ H : List Key → Prop, CanonModel w wid H ρ ∧ CanonCover nodes P A N U w Wk H ρ ∧ H T ∧
        (∀ T', H T' → G T') ∧ ∀ t, T <+: t → H t → CanonFunds U w t ρ)
    (hwait : WaitLe w A' W ps ρ) (hwant0 : W.wanted.val = [])
    (hwt : W.waiting.val[id.val]? = some true)
    (hask : ∀ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[id.val]? = some v →
      AllFin nodes heap W ps v.val)
    (hroom : 18 * S P A N + 2 ^ 34 ≤ Usize.max) :
    eval.query.world.World.advance W heap id
      ⦃ APostL nodes P A N U heap1 w wid SD eg G ρ id W heap ps T ⦄ := by
  have hroom4 : 4 * S P A N + 2 ≤ Usize.max := by omega
  have hidl : id.val < W.finished.val.length := by
    rw [h.rep.finishedLen]; exact (List.getElem?_eq_some_iff.mp hid).1
  unfold eval.query.world.World.advance
  obtain ⟨b, hb⟩ : ∃ b, W.finished.val[id.val]? = some b := ⟨_, List.getElem?_eq_getElem hidl⟩
  rw [vec_index_ok hb, bind_ok]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcl' : id.val < W.canon.val.length := by
      rw [h.rep.canonLen]; exact (List.getElem?_eq_some_iff.mp hid).1
    obtain ⟨o, ho⟩ : ∃ o, W.canon.val[id.val]? = some o := ⟨_, List.getElem?_eq_getElem hcl'⟩
    rw [vec_index_ok ho, bind_ok]
    cases o with
    | none =>
      obtain ⟨H, hMH, hCH, hHT, hHG, funds⟩ := hM ho
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      obtain ⟨⟨r,W1,heap1'⟩,canonCall,visit,hpost⟩ := spec_imp_exists
        (canonicalize_ledger_spec hn E h64 hf hMH hCH bound funds hwalk hreq hsite hw hcs h hHT hid hroom4)
      simp only [canonCall,bind_ok,Std.uncurry_apply_pair]
      obtain ⟨hext1, hw1, hcs1, hctx1, ⟨hkp1, hfm1, hfi1⟩, ps1, T1, ob1, hps1, hpre1, hH1, h1, hres⟩ :=
        hpost
      have canonical : CanonAllocation nodes w wid id ρ W heap ps T W1 heap1' ps1 T1 := by
        refine .inr ⟨r,ho,canonCall,h1.rep,?_⟩
        have met := fun t ht => tables t (hHG t ht)
        cases r with
        | Err q =>
          obtain ⟨cur,s,n,need,before,trace,_,first,wait⟩ := hres
          exact fun p hp => (wait.cursorOrigins trace first E hMH hHT met p hp).imp_right Or.inl
        | Ok u =>
          obtain ⟨c,j,before,s,trace,_,change,stop,_,_⟩ := hres
          have earlier := (trace.cursorOrigins E hMH hHT met).2
          intro p hp
          by_cases prior : p ∈ before
          · exact (earlier p prior).imp_right Or.inl
          · rcases change with rfl | ⟨_,rfl⟩
            · exact (prior hp).elim
            · obtain rfl := List.mem_singleton.mp ((List.mem_append.mp hp).resolve_left prior)
              exact .inr (.inr ⟨_,trace.loop,stop⟩)
      have hgh1 : GhostInv nodes SD w heap1' W1 ps1 rs eg (fun _ => False) :=
        ghost_keep hgh h.rep h1.rep hext1 hps1 hkp1.1.1.1 hkp1.1.1.2.2.1
          (askedKeep_sub hkp1.1.2 fun _ _ => trivial)
          (fun _ h => h) (fun _ _ => rfl) (fun _ _ => rfl)
      have heg1 : EgFin W1 ps1 eg ρ := egFin_keep heg hkp1.1.1.1 hps1
      have hG1 := hHG _ hH1
      have hask1 := allFin_keep hext1 hps1 hkp1.1.1 hkp1.1.2 trivial
        (by rw [h.rep.askedLen]; exact (List.getElem?_eq_some_iff.mp hid).1) hask
      have hwt1 : W1.waiting.val[id.val]? = some true := by
        obtain ⟨k, hk⟩ := hkp1.1.1.2.2.1
        rw [hk]; exact getElem?_append_of hwt
      cases r with
      | Err q =>
        simp only [branch_err', bind_ok, from_residual_err', spec_ok]
        obtain ⟨π, s, n, σ, before, trace, grown, hf', suspended⟩ := hres
        exact ⟨.suspend hb ho canonCall visit,by change W1.wanted.val.length ≤ _; rw [hkp1.1.1.2.2.2,hwant0]; exact Nat.zero_le _,
          hext1, hw1, hcs1, hctx1, hkp1.2.2, keepsW_of_keeps hkp1.1.1, hkp1.2.1,
          askedKeep_sub hkp1.1.2 fun _ _ => trivial,
          ps1, T1, rs, ob1, hps1, hpre1, fun fixed => (trace.of_rootsFirst fixed).1, hG1, ⟨W1,heap1',ps1,canonical,hctx1,List.prefix_refl _,.unchanged⟩, h1, eg, hgh1, fun _ _ => rfl, σ, suspended.operand, suspended.waiting,
          fun x hx => Or.inl hx, fun v hv => finOr_of_allFin (hask1 v hv) _,
          Or.inl ⟨hkp1.1.1.2.2.2, ho, π, s, n, before, trace, grown, fun _ => trace.retrySlot grown, hf', suspended⟩⟩
      | Ok u =>
        simp only [branch_ok', bind_ok]
        obtain ⟨c, j, before, s, trace, grown, hit, stop, hj, hcj⟩ := hres
        dsimp only at hj
        simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_mut_slice_index,index_usize_ok hj,bind_ok]
        exact decided_ledger_spec (W := W1) (heap := heap1') E h64 hf bound hn hC (hP T1 hpre1) hext1 hw1
          hcs1 hctx1 (gv_requestRep_ext hext1 hreq) hkp1 hfm1 hps1 hpre1 (fun fixed => (trace.of_rootsFirst fixed).1)
          (.inr ⟨u,ho,canonCall,visit⟩) canonical
          (fun fixed => by
            have eq := (trace.of_rootsFirst fixed).2
            rw [hit.resolve_right (fun added => added.1 (eq ▸ List.mem_of_getElem? trace.slots.2))]
            exact trace.fixedSlots E fixed) hG1 h1 hgh1 heg1
          (getElem?_of_prefix grown trace.slots.2) hb (hfi1 hb ho) hj
          (waitLe_keeps hkp1.1.1 hps1 h.rep.waitingLen hwait) hwant0 hwt1 hask1 hroom
    | some c =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
      exact decided_ledger_spec E h64 hf bound hn hC (hP T (List.prefix_refl T)) (heapExtends_refl heap)
        hw hcs rfl hreq (keepsR_refl W) (fun _ h => Or.inl h) (List.prefix_refl ps) (List.prefix_refl T) (fun _ => rfl) (.inl ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl,rfl,rfl⟩) (fun _ _ mem => .inl mem) hG h hgh heg hid hb (by rw [hb]; simp) ho
        hwait hwant0 hwt hask hroom
  · simp only [↓reduceIte]
    exact (spec_ok _).mpr ⟨.hit hb,by change W.wanted.val.length ≤ _; rw [hwant0]; exact Nat.zero_le _,heapExtends_refl heap, hw, hcs, rfl, MemoKeep.refl W, keepsW_of_keeps (keeps_refl W),
      recKeep_same rfl, askedKeep_refl W _, ps, T, rs, ob,
      List.prefix_refl ps, List.prefix_refl T, fun _ => rfl, hG, ⟨W,heap,ps,.inl ⟨rfl,rfl,rfl,rfl⟩,rfl,List.prefix_refl _,.unchanged⟩, h, eg, hgh, fun _ _ => rfl, rfl, hb, fun _ _ _ mem => .inl mem⟩

end Advance

end Lemma.Link.QueryWorld
