module
public import Proofs.Query.RustWorldRulesRec
public import Proofs.Query.RustWorldGlobalRecall
public import Proofs.QueryRecordElems
public import Proofs.Query.RustSearchLoopAcc
public import Proofs.Query.RustWorldGlobalStep
public import Proofs.Query.RustAStepSpec
public import Proofs.Query.RustWorldGlobalReq
public import Proofs.QueryOutcomeReach
public import Proofs.Query.OutcomeDemand

/-! Part C9b of goal 5: **the named premises of the rule functions of `compute`** (`world.rs`), each
defined once, each naming the part that discharges it. Only specs that do not exist yet are
premises; the specs that exist (C7a, C7b, C9d) are used as they are. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

/-- What a function of the world keeps (`Stp`), and the records of the finished places
(`RecKeep`). -/
def StpR (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (W' : eval.query.world.World) (heap' : eval.heap.Heap) (ps' : List Place) : Prop :=
  Stp nodes w wid T W heap ps W' heap' ps' ∧ RecKeep W W'

theorem StpR.refl {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) :
    StpR nodes w wid T W heap ps W heap ps :=
  ⟨Stp.refl hw h, recKeep_same rfl⟩

theorem StpR.trans {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    {W W1 W2 : eval.query.world.World} {heap heap1 heap2 : eval.heap.Heap}
    {ps ps1 ps2 : List Place} (a : StpR nodes w wid T W heap ps W1 heap1 ps1)
    (b : StpR nodes w wid T W1 heap1 ps1 W2 heap2 ps2) :
    StpR nodes w wid T W heap ps W2 heap2 ps2 :=
  ⟨a.1.trans b.1, recKeep_trans a.2 a.1.keeps.1.1.1 b.2⟩

theorem StpR.keepsR {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    (h : StpR nodes w wid T W heap ps W' heap' ps') : KeepsR W W' :=
  ⟨h.1.keeps.1, h.2, h.1.keeps.2.2⟩

/-- **`StpR` with the flags of the places decided and finished** (rd-run-26): what a function of the
world keeps (`Stp`), the records of the finished places (`RecKeep`), every place finished on the
way was materialized (`FinMat`) and no place is decided (`NoDec`). `World::compute` is such a
function: in the Rust only `canonicalize` decides a place (`canon[id] = Some(c)`), and only
`materialize` (at an id whose canonical place is another, finished place) and `advance` set
`finished`; `compute` calls neither `canonicalize` nor `advance` nor `ensure`. The fields `1` and
`2` are those of `StpR`. -/
structure StpF (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (W' : eval.query.world.World) (heap' : eval.heap.Heap) (ps' : List Place) : Prop
    extends Stp nodes w wid T W heap ps W' heap' ps' where
  rk : RecKeep W W'
  fm : FinMat W W'
  nd : NoDec W W'

section StpF

variable {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}

/-- An `StpF` is an `StpR`: the compute chain passes its steps to the lemmas over `StpR`. -/
theorem StpF.toR {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (h : StpF nodes w wid T W heap ps W' heap' ps') :
    StpR nodes w wid T W heap ps W' heap' ps' :=
  ⟨h.toStp, h.rk⟩

theorem StpF.keepsF {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (h : StpF nodes w wid T W heap ps W' heap' ps') : KeepsF W W' :=
  ⟨h.toR.keepsR, h.fm, h.nd⟩

theorem StpF.keepsR {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (h : StpF nodes w wid T W heap ps W' heap' ps') : KeepsR W W' :=
  h.toR.keepsR

theorem StpF.of_R {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (h : StpR nodes w wid T W heap ps W' heap' ps') (hf : FinMat W W')
    (hd : NoDec W W') : StpF nodes w wid T W heap ps W' heap' ps' :=
  ⟨h.1, h.2, hf, hd⟩

theorem StpF.refl {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) :
    StpF nodes w wid T W heap ps W heap ps :=
  ⟨Stp.refl hw h, recKeep_same rfl, (keepsF_refl W).2.1, (keepsF_refl W).2.2⟩

theorem StpF.trans {W W1 W2 : eval.query.world.World} {heap heap1 heap2 : eval.heap.Heap}
    {ps ps1 ps2 : List Place} (a : StpF nodes w wid T W heap ps W1 heap1 ps1)
    (b : StpF nodes w wid T W1 heap1 ps1 W2 heap2 ps2) :
    StpF nodes w wid T W heap ps W2 heap2 ps2 :=
  have k := keepsF_trans a.keepsF b.keepsF
  StpF.of_R (a.toR.trans b.toR) k.2.1 k.2.2

/-- A step that keeps the world (`W' = W`) and grows the heap. -/
theorem StpF.of_stp_same {W : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (h : Stp nodes w wid T W heap ps W heap' ps') :
    StpF nodes w wid T W heap ps W heap' ps' :=
  ⟨h, recKeep_same rfl, (keepsF_refl W).2.1, (keepsF_refl W).2.2⟩

end StpF

/-- **Premise (part C9d, `recall_walk` of RustWorldGlobalRecall.lean): `World::recall` keeps the
records of the finished places, and its record is that of the place, finished.** `recall_walk`
with `StpR` for `Stp` (the padding of `World::id`: `keepsR_padded`; `materialize`: `keepsR_grown`
then `keepsR_finish`, the id not finished before) and, for an `Ok`, the record of the place in the
world after it (`FinRec`: the place is finished there and its record in the table stands for the
same Lean record as the copy returned; `ARec.Rep` follows by `finRec_of`). -/
def RecallRSpec (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) : Prop :=
  ∀ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (p : eval.outcome.Place) (π : Place), WfHeap nodes heap → WorldRep nodes heap W w wid ps T →
    PlaceRep nodes heap p π → recF g (load W heap ps) + 2 ≤ Usize.max →
    eval.query.world.World.recall W heap p ⦃ q => ∃ ps',
      StpR nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ π ∈ ps' ∧
      load q.2.1 q.2.2 ps' ≤ recF g (load W heap ps) ∧
      (∀ r, q.1 = .Ok r → ∃ a, RecordRep nodes q.2.2 ps' r a ∧ FinRec nodes q.2.1 q.2.2 ps' π a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ⦄

/-- **Premise (part C9d, from `recall_walk`): `World::recall` as `World::astep` needs it.**
`RecallRSpec`, and: the only id that it finishes is that of the place (`materialize` sets
`finished[id]` of the place only; `World::astep` needs it so that a place missing in one round
stays not finished after the places after it are recalled), and it keeps `CellsSmall` (the
renamer of `materialize` makes list cells of the lengths of cells of the heap). -/
def RecallFSpec (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat) : Prop :=
  ∀ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (p : eval.outcome.Place) (π : Place), WfHeap nodes heap → WorldRep nodes heap W w wid ps T →
    PlaceRep nodes heap p π → recF g (load W heap ps) + 2 ≤ Usize.max →
    eval.query.world.World.recall W heap p ⦃ q => ∃ ps',
      StpR nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ π ∈ ps' ∧
      load q.2.1 q.2.2 ps' ≤ recF g (load W heap ps) ∧
      (∀ r, q.1 = .Ok r → ∃ a, RecordRep nodes q.2.2 ps' r a ∧ FinRec nodes q.2.1 q.2.2 ps' π a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ∧
      (∀ i : Nat, W.finished.val[i]? = some false → q.2.1.finished.val[i]? = some true →
        ps'[i]? = some π) ∧
      (CellsSmall heap → CellsSmall q.2.2) ⦄

theorem recallRSpec_of_F {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}
    (h : RecallFSpec nodes w wid g) : RecallRSpec nodes w wid g := by
  intro W heap ps T p π hw hr hp hroom
  refine spec_mono (h W heap ps T p π hw hr hp hroom) ?_
  rintro q ⟨ps', a1, a2, a3, a4, a5, -, -⟩
  exact ⟨ps', a1, a2, a3, a4, a5⟩

/-- **Premise (part C7c, RustAStep*.lean): `abstract_step`** (`astep.rs`) as `World::astep` calls
it. The context `ctx` is that of the world (the request of `w` on the heap); `depths` and `limit`
are the world's (`WorldRep.depths`, `WorldRep.depthLimit`); the sets given (`reps`) are the reps of
the records `R` of the places `gs`, each finished in the world, so exact (`ARec.Rep`), each a place
that `π` demands (`WorldRep.askedDem`, or an earlier `Err` of this premise); `π` is a place the
query reaches (`OutcomeReach.Reached`: a good place need not have an outcome, `QueryOutcomeCex`). The room
is `ga` of the heap and the places given, with the places `more` (`World::astep` passes none).

The post is `AStepPost` (C7c's shape), with the heap and `more` grown by at most `ga` of that, and,
on `Err q`, OE's post of an error per place (`AStepErrPost`, `ErrPost`: the place `q` and each
place added to `more` is demanded at once or is a read the rule reports, `AStepReadIf`). At a
reached place under `ReachedThrough` they are places that `π` demands, no two equal
(`astepErr_demanded`): `World::astep` gives each to `ReadReps::give`, which panics on a place given
twice, and adds each to `asked`, which `WorldRep.askedDem` keeps as places `π` demands. The whole-world facts that do
not change between calls (`QWorld w`, `WCtx`, `Demand.Env`, ...) are the premises of the theorem
that proves this, not of this definition. -/
def AbstractStepSpec (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (ga : Nat → Nat) : Prop :=
  ∀ (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable) (limit : Usize)
    (reps : eval.query.astep.ReadReps) (gs : List Place) (R : Place → ARec)
    (p : eval.outcome.Place) (π : Place) (more : alloc.vec.Vec eval.outcome.Place),
    RequestRep heap ctx.request w.ctx.req → WfHeap nodes heap → CellsSmall heap →
    DepthRep nodes heap depths → limit.val = w.depthLimit →
    QuerySearch.ReadRepsRep nodes heap reps gs R → (∀ ρ ∈ gs, ARec.Rep w ρ (R ρ)) →
    (∀ ρ ∈ gs, Demands w π ρ) → PlaceRep nodes heap p π → OutcomeReach.Reached w A π →
    ga (heap.cells.val.length + kidsSum heap heap.cells.val.length + gs.length) +
      more.val.length + 2 ≤ Usize.max →
    eval.query.astep.abstract_step ctx heap depths limit reps p more ⦃ r =>
      QueryAStep.AStepPost nodes w gs π heap more r ∧
      r.2.1.cells.val.length + kidsSum r.2.1 r.2.1.cells.val.length ≤
        ga (heap.cells.val.length + kidsSum heap heap.cells.val.length + gs.length) ∧
      r.2.2.2.val.length ≤ more.val.length +
        ga (heap.cells.val.length + kidsSum heap heap.cells.val.length + gs.length) ∧
      ∀ q, r.1 = .Err q → QueryAStep.AStepErrPost nodes w π r.2.1 more r.2.2.2 q ⦄

/-- **Premise (part C9d, beside `supplies_spec` of RustWorldGlobalReq.lean):
`World::unsettled_given`**, as the given rules call it: the member `l` of the definition `d` of the
instance of the frame (`D.member l = some m`), and whether its value may still change
(`World.Unsettled` at the type of the member). The world is kept, the heap grows by `gu` of its
cells at most (`supplies` and the key of the member, the `unsettled` loop over the names of the
value), and `CellsSmall` holds after it. The context is that of `w` against the heap (`WHeap`:
what the rules of `shape_of_member` and `classify` read of it, `StepEnvCore`). -/
def UnsettledSpec (nodes : List ir.program.Node) (w : World) (wid : Bool) (gu : Nat → Nat) :
    Prop :=
  ∀ (W : eval.query.world.World) (heap : eval.heap.Heap) (frame d l : Usize) (Φ : Frame)
    (D : Definition) (m : MemberDecl),
    Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann → WHeap nodes W.ctx heap w → WfHeap nodes heap →
    CellsSmall heap →
    RequestRep heap W.ctx.request w.ctx.req → (W.kind = .Widening ↔ wid = true) → OpenOf w wid →
    FrameRep nodes heap frame.val Φ → d.val = Φ.instance.definition →
    w.ctx.prog.definitions[Φ.instance.definition]? = some D → D.member l.val = some m →
    l.val < nameLimit → gu heap.cells.val.length + 2 ≤ Usize.max →
    eval.query.world.World.unsettled_given W heap frame d l ⦃ r => r.2.1 = W ∧
      HeapGrow nodes (gu heap.cells.val.length) heap r.2.2 ∧ CellsSmall r.2.2 ∧
      (r.1 = true ↔ w.Unsettled Φ l.val m.ty) ⦄

end Lemma.Link.QueryWorld
