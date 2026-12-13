module
public import Proofs.Query.RoomLedgerReadSlots
public import Proofs.Query.RoomLedgerKey
public import Proofs.Query.RoomLedgerWalkRaw
public import Proofs.Query.RoomLedgerWalkAllocation
public import Proofs.Query.RoomLedgerCanonPrefix
public import Proofs.Query.RustWorldRulesGivenAll

/-! Cell charges shared by the unit walk and its caller. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.RoomLedger Lemma.Ir.Room

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {rs : Runs}

/-! ## The room of the open run -/

/-- **The cells the open run may still make fit below `S`**: a ledger whose open run at `π` has made
`u` cells, with `u + c ≤ U.dr π`, has room for `c` more cells within `Hcells`. -/
theorem ledger_room {Dr : Place → Nat} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} {T : List Key} {G : List SObj} {π : Place} {u c : Nat}
    (hl : LedgerInv nodes P A N U heapB W heap ps T (rs ++ [(π, u)]) G) (hw : WfHeap nodes heap)
    (hf : UnivFits P A N U Dr heapB) (hu : u + c ≤ U.dr π) :
    heap.cells.val.length + c ≤ S P A N := by
  have hl' := ledger_bump hl (heapExtends_refl heap) (Nat.le_add_right _ c) hu
  have h1 := hl.cells
  have h2 := (Nat.add_le_add_right (runs_le hl'.runs hl'.runCount hf.step) _).trans (hf.runs T)
  have h3 := Nat.mul_le_mul_right (Bren P A N) (ledger_memo hl hw hf.toStaticFits)
  have h4 := objs_req_le (nodes := nodes) (heap := heap) hl.objNodup hl.obj hl.reqSub
  have h4' := hf.obj
  have h4'' := hl.robj
  have h5 := hf.base
  simp only [runCells, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil] at h1 h2
  have union : (U.paidObjs T).card ≤ (U.robj T).card + (normObjs (U.activeRuns T)).card :=
    Finset.card_union_le _ _
  unfold objectRoom at h4''
  unfold S Hcells
  omega

/-- `ledger_room` in the world ledger. -/
theorem wl_room {Dr : Place → Nat} {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {π : Place} {u c : Nat}
    (h : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps) (hw : WfHeap nodes heap)
    (hf : UnivFits P A N U Dr heapB) (hu : u + c ≤ U.dr π) :
    heap.cells.val.length + c ≤ S P A N := by
  obtain ⟨ob, h⟩ := h
  exact ledger_room h.ledger hw hf hu

/-! ## New hash-consed objects in the world ledger -/

/-- **New objects of the universe in the world ledger**: a grown heap whose new cells stand for
new objects of `U.obj` keeps the world ledger, the objects added to `G`. -/
theorem wl_newObjs {T : List Key} {W : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps : List Place} {X : SObj → Prop} (h : WL nodes P A N U heapB w wid T rs W heap ps)
    (he : HeapExtends heap heap') (hn : NewObjs nodes X heap heap') (hX : ∀ o, X o → o ∈ U.obj) :
    WL nodes P A N U heapB w wid T rs W heap' ps := by
  obtain ⟨ob, h⟩ := h
  obtain ⟨os, hnd, hXo, hheld, hnew, hc⟩ := hn
  exact ⟨ob ++ os, worldRep_mono he h.rep,
    ledger_grow h.ledger he hnd (fun o ho => hX o (hXo o ho)) hheld hnew hc,
    decCover_grown h.mat he (List.prefix_refl _) (grown_refl W),
    famInv_mono h.fams h.rep.finishedLen he (List.prefix_refl _)⟩

/-- **`make_frame`, one object**: the root frame of an instance; its cell is new only for a frame
with no cell before. -/
theorem make_frame_new (hwe : WfExprs nodes) {heap : eval.heap.Heap} {i : Usize}
    {o : Option Usize} {I : Instance} {ol : Option Nat} (hw : WfHeap nodes heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hi : InstanceRep nodes heap i.val I)
    (ho : OptNatRep o ol) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.make_frame heap i o = ok (id, heap') ∧
      HeapStep nodes heap heap' ∧ FrameRep nodes heap' id.val (.mk I [] ol) ∧
      NewObjs nodes (· = .frame (.mk I [] ol)) heap heap' := by
  obtain ⟨id, heap', e1, hst, hfr⟩ := make_frame_step hwe hw hroom hi ho
  obtain ⟨id', heap'', e2, -, hw'', hcase⟩ := intern_case (d := .FrameRoot i o) hw (fun _ => hwe)
    hroom (by simp [DraftValid]) (by simp [draftParts]; exact Lists.instance_lt hi)
    (by simp [DraftInRange]) (by simp [KeysFit])
  have e3 : eval.cells.make_frame heap i o = eval.heap.Heap.intern heap (.FrameRoot i o) := rfl
  rw [e3, e2] at e1
  simp only [Result.ok.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  exact ⟨_, _, by rw [e3, e2], hst, hfr, newObjs_one hw'' hst.1 hcase hfr⟩

/-! ## The walk of a unit, a premise of layer 5 -/

/-- **Premise (layer 5): the walk of a unit in the ledger** (`wild`). From a world with its ledger
and a key `R` of `Wu` (the keys of units named by supplied values) with no position `0`, `walk`
gives the states at the keys that match `R` and the lists of rows read on the way (as
`walk_spec`'s `WalkOut`), or a place on the way that is not finished; the heap stays small and the
world keeps its ledger with more places and objects and the same runs (the walk makes no cell of a
run: its cells are hash-consed objects of `U.obj` and places of `U.places`). -/
def WalkWildL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (ctx : eval.context.Ctx) (w : World) (wid : Bool) (T : List Key)
    (Wu : Key → Prop) : Prop :=
  ∀ (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (rs : Runs)
    (root : Usize) (R : Key), W.ctx = ctx → RequestRep heap ctx.request w.ctx.req →
    WfHeap nodes heap → CellsSmall heap → WL nodes P A N U heapB w wid T rs W heap ps →
    PathRep heap root.val R → Segment.position 0 ∉ R → Wu R →
    eval.query.world.World.walk W heap root true ⦃ r => CellsSmall r.2.2 ∧
      ∃ ps', Stp nodes w wid T W heap ps r.2.1 r.2.2 ps' ∧
        WL nodes P A N U heapB w wid T rs r.2.1 r.2.2 ps' ∧
        match r.1 with
        | .Ok x => AtKeyW nodes w r.2.2 ps' true R x.1.val ∧ ReadsOk ps' x.2 ∧
            (∀ ρ, Holds ps' x.2 ρ ↔ LRd w true R R.length ρ)
        | .Err q => ∃ σ, PlaceRep nodes r.2.2 q σ ∧ WalkDem w (WTo true R) σ ∧ Unfin r.2.1 ps' σ ⦄

end Lemma.Link.QueryWorld
