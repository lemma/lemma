module
public import Proofs.Query.RoomLedgerGivenBase
public import Proofs.Query.RoomLedgerCanonPrefix
public import Proofs.Query.RustWorldGlobalWalk
public import Proofs.Query.RustWorldGlobalComplete

/-! The room of the walks, route B, layer 5 (rd-run-18): what the functions of `World::walk` keep
in the ledger, and the leaves of the walk.

A function of the walk keeps the world of the model (`Stp`), finishes only places it materializes
(`FinMat`), decides no place (`NoDec`), keeps the world ledger with the same runs (`WL`: the walk
makes no cell of a run) and keeps the heap small: `WS`. Its cells are hash-consed objects of the
universe (the root instance, the frames and keys of the instances on the way, `WalkCover`), the
cells of the renamer (`recall` materializes a decided place), and the places it gives ids are
places of the universe. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.Lists

/-- The caller can identify which direct lookups a particular walk performs.
Other users of the same walk keep its ordinary place membership contract. -/
structure WalkBudget extends Univ where
  reserve : Option (Finset Place)
  origin : Option (Place → Prop)

instance : Coe Univ WalkBudget := ⟨fun U => ⟨U, none, none⟩⟩
instance : CoeOut WalkBudget Univ := ⟨WalkBudget.toUniv⟩

def WalkSlot (B : WalkBudget) (π : Place) : Prop :=
  match B.origin with
  | none => π ∈ B.places
  | some origin => π ∈ B.places ∧ origin π

theorem WalkSlot.paid {B π} (slot : WalkSlot B π) : π ∈ B.places := by
  rcases B with ⟨U, mode, _ | origin⟩
  · exact slot
  · exact slot.1

/-- At fixed roots recall cannot materialize a distinct canonical record. -/
def WalkGrowth (B : WalkBudget) (w : World) (T : List Key) (before after : List Place) : Prop :=
  match B.origin with
  | none => True
  | some origin =>
    (∀ π, origin π → RootsFirst w T (Place.path π)) → ∀ π ∈ after, π ∈ before ∨ origin π

theorem WalkGrowth.refl (B) (w : World) (T : List Key) (ps : List Place) : WalkGrowth B w T ps ps := by
  rcases B with ⟨U, mode, _ | origin⟩
  · trivial
  · exact fun _ _ mem => .inl mem

theorem WalkGrowth.trans {B w T ps mid out} (a : WalkGrowth B w T ps mid) (b : WalkGrowth B w T mid out) :
    WalkGrowth B w T ps out := by
  rcases B with ⟨U, mode, _ | origin⟩
  · trivial
  · intro fixed π mem
    exact (b fixed π mem).elim (a fixed π) Or.inr

theorem WalkSlot.lookup {B w T ps out π} (slot : WalkSlot B π)
    (change : out = ps ∨ (π ∉ ps ∧ out = ps ++ [π])) : WalkGrowth B w T ps out := by
  rcases B with ⟨U, mode, _ | origin⟩
  · trivial
  · intro _ q mem
    rcases change with rfl | ⟨_, rfl⟩
    · exact .inl mem
    · rcases List.mem_append.mp mem with old | added
      · exact .inl old
      · obtain rfl := List.mem_singleton.mp added
        exact .inr slot.2

/-- The current slot budget can change while the cover of earlier inverse
materializations stays in its original universe. Such a walk only recalls
places with fixed roots, so it never consumes that separate cover. -/
def WalkBudget.images (B : WalkBudget) := B.reserve.getD B.places

def WalkFunds (B : WalkBudget) (w : World) (T : List Key) : Prop :=
  match B.reserve with
  | none => True
  | some _ => ∀ p, WalkSlot B p → RootsFirst w T (Place.path p)

def WalkState (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (B : WalkBudget) (base : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key)
    (rs : Runs) (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) : Prop :=
  WL nodes P A N B.toUniv base w wid T rs W heap ps B.images ∧ WalkFunds B w T

theorem WalkState.fixed {nodes P A N B base w wid T rs W heap ps π}
    (state : WalkState nodes P A N B base w wid T rs W heap ps)
    (slot : WalkSlot B π) (different : B.images ≠ B.places)
    {V : eval.query.world.World} {out} {i c : Usize}
    (rep : WorldRep nodes heap V w wid out T) (atI : out[i.val]? = some π)
    (canon : V.canon.val[i.val]? = some (some c)) : c.val = i.val := by
  have fixed : RootsFirst w T (Place.path π) := by
    rcases B with ⟨U, _ | images, opt⟩
    · exact (different rfl).elim
    · exact state.2 π slot
  obtain ⟨src,dst,_,_,srcAt,dstAt,_,_,_,_,_,_,loop,_⟩ := rep.canon i.val c canon
  cases Option.some.inj (srcAt.symm.trans atI)
  obtain rfl := loop_fixed loop (fun n root _ => firstMet_find (fixed n root))
  exact (rep.table.2.1.getElem?_inj ((List.getElem?_eq_some_iff.mp dstAt).1)).mp (dstAt.trans atI.symm)

/-! ## What the ledger needs of a walk -/

/-- **What the ledger needs of the application `n` of an instance `I` a walk reaches** under the
table `T`: the frame of the application and the key of its instances are objects of the universe or
charged against the table (rd-run-22), its place a place of the universe (`app_children`:
`make_frame`, `path_push`, `World::id`). -/
def AppCover (U : WalkBudget) (w : World) (T : List Key) (I : Instance) (n : Nat) : Prop :=
  ∀ l e, w.ctx.evidence.application I.definition n = some (l, e) →
    (SObj.frame (I.frameOf l) ∈ U.obj ∨ SObj.frame (I.frameOf l) ∈ U.robj T) ∧
    WalkSlot U ⟨I.frameOf l, e⟩ ∧
    (SObj.key (I.path ++ [.application n]) ∈ U.obj ∨
      SObj.key (I.path ++ [.application n]) ∈ U.robj T)

/-- **What the ledger needs of the list of rows `l` of an instance `I` a walk reaches** under the
table `T`: the key of the member (when no argument binds it) and the frame of the list are objects
of the universe or charged against the table (rd-run-22), the place of the list a place of the
universe (`rows_read`, `rows_place`, `row_children`). -/
def RowsCover (U : WalkBudget) (w : World) (T : List Key) (I : Instance) (l : Nat) : Prop :=
  (I.argument l = none → SObj.key (I.path ++ [.label l]) ∈ U.obj ∨
    SObj.key (I.path ++ [.label l]) ∈ U.robj T) ∧
  ∀ D m, w.ctx.prog.definitions[I.definition]? = some D → D.member l = some m →
    w.RowsRead I l m → (SObj.frame (I.frame l) ∈ U.obj ∨ SObj.frame (I.frame l) ∈ U.robj T) ∧
      WalkSlot U ⟨I.frame l, m.expr⟩

/-- **The elements of a list a walk reads are ready.** A list that reading a unit along a path reads
(`World.RowsRead`) at an instance `AInstanceAt` reaches is the `given` of its label with no fallback,
or one whose key the request gives (`rowsRead_given`: an accepted request gives only keys of members
with a `given`, `Ctx.Intake`, as the Rust's `intake` checks with `key_of_member`); its elements are
the rows the request makes or the row at the position `0` (`Supplied.rows`), each a ready instance,
or ready values (`given_elem`). `row_children` forces each element once, so a ready element gives at
most one state: the states it makes are at most the elements. -/
def ReadReady (w : World) : Prop :=
  ∀ κ rs I l D m, AInstanceAt w κ I rs → w.ctx.prog.definitions[I.definition]? = some D →
    D.member l = some m → w.RowsRead I l m → ∀ a, ARec.Rep w ⟨I.frame l, m.expr⟩ a →
      ∀ τ ∈ a.elems, ∃ v, τ = .ready v

/-- **`ReadReady` holds in every world of the demand** (rw-run-1): the request is accepted
(`Setup.intake`), so a list read at an instance that `AInstanceAt` reaches is a `given` that reads
neither a fallback nor an argument, whose elements are ready. -/
theorem readReady_of {w : World} {A : Annotations} {L : Limits} (E : Demand.Env w A L) :
    ReadReady w := by
  intro κ rs I l D m hi hD hm hr a ha τ hτ
  obtain ⟨fb, hfb, hor⟩ := Ren.rowsRead_given E.hyp hi hD hm hr
  have hE : ElemFrom w ⟨I.frame l, m.expr⟩ τ := (ha.elems τ).mpr (Or.inl hτ)
  rw [hfb] at hE
  rcases Ren.given_elem (Φ := I.frame l) hE hr.1 hor with h | ⟨d, j, rfl, -⟩
  · cases τ with
    | ready v => exact ⟨v, rfl⟩
    | pending e Φ => exact absurd ((Ren.oT_pending _ _ _).1 h) (Ren.oF_false Φ)
  · exact ⟨_, rfl⟩

/-- **What the ledger needs of a walk along `R`** (`wild` or not): the root instance is charged at each table, and at every part of `R` every instance a state may be of (`WAt`) is covered for the
application (`AppCover`) or the list of rows (`RowsCover`) that the part names, under every table. -/
def WalkCover (U : WalkBudget) (w : World) (wild : Bool) (R : Key) : Prop :=
  (∀ T, SObj.inst (.mk w.ctx.prog.root [] []) ∈ U.obj ∨
    SObj.inst (.mk w.ctx.prog.root [] []) ∈ U.robj T) ∧
  ∀ i I, i < R.length → WAt w wild (R.take i) I →
    (∀ n, R[i]? = some (.application n) → ∀ T, AppCover U w T I n) ∧
    (∀ l, R[i]? = some (.label l) → ∀ T, RowsCover U w T I l)

/-! ## What a function of the walk keeps -/

/-- `FinMat` from `NoDec`: a place finished after a step that decides no place had its canonical
place before, so it had a flag; if the flag was `false`, the step finished it (`hnew`). -/
theorem finMat_of_dec {W W' : eval.query.world.World} (hdec : NoDec W W')
    (hfc : ∀ i : Nat, W'.finished.val[i]? = some true → ∃ j : Usize, W'.canon.val[i]? = some (some j))
    (hlen : W.canon.val.length = W.finished.val.length)
    (hnew : ∀ i : Nat, W.finished.val[i]? = some false → W'.finished.val[i]? = some true →
      ∃ c : Usize, W'.canon.val[i]? = some (some c) ∧ c.val ≠ i) : FinMat W W' := by
  intro i hi
  obtain ⟨j, hj⟩ := hfc i hi
  have hj0 := hdec i j hj
  have hil : i < W.finished.val.length := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hj0).1
  obtain ⟨b, hb⟩ : ∃ b, W.finished.val[i]? = some b := ⟨_, List.getElem?_eq_getElem hil⟩
  cases b
  · exact Or.inr (hnew i hb hi)
  · exact Or.inl hb

section WS

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : WalkBudget}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {T : List Key} {rs : Runs}

/-- Physical receipts and the fixed-root projection used by canonicalization. -/
structure WalkAllocations (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (T : List Key) (U : WalkBudget) (old out : List Place) : Prop where
  fixed : WalkGrowth U w T old out
  reads : ReadSlots nodes ctx w wid T (WalkSlot U) old out

theorem WalkAllocations.refl (nodes ctx w wid T U ps) : WalkAllocations nodes ctx w wid T U ps ps :=
  ⟨.refl .., fun _ mem => .inl mem⟩

/-- **What a function of the walk keeps, in the ledger**: the world of the model (`Stp`), the
places finished were materialized (`FinMat`), no place is decided (`NoDec`), the world ledger with
the same runs (`WL`), and a small heap. -/
structure WS (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : WalkBudget)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (W' : eval.query.world.World) (heap' : eval.heap.Heap) (ps' : List Place) : Prop where
  stp : Stp nodes w wid T W heap ps W' heap' ps'
  fin : FinMat W W'
  dec : NoDec W W'
  wl : WalkState nodes P A N U heapB w wid T rs W' heap' ps'
  small : CellsSmall heap'
  reads : RecallChain P A N (indices W) (indices W')
  allocations : WalkAllocations nodes W.ctx w wid T U ps ps'

theorem WS.growth {W heap ps V h out} (step : WS nodes P A N U heapB w wid T rs W heap ps V h out) :
    WalkGrowth U w T ps out := step.allocations.fixed

theorem WS.refl {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    (hs : CellsSmall heap) : WS nodes P A N U heapB w wid T rs W heap ps W heap ps :=
  ⟨Stp.refl hw h.1.rep, fun _ h => Or.inl h, fun _ _ h => h, h, hs, .refl, .refl ..⟩

theorem WS.trans {W W1 W2 : eval.query.world.World} {heap heap1 heap2 : eval.heap.Heap}
    {ps ps1 ps2 : List Place} (a : WS nodes P A N U heapB w wid T rs W heap ps W1 heap1 ps1)
    (b : WS nodes P A N U heapB w wid T rs W1 heap1 ps1 W2 heap2 ps2) :
    WS nodes P A N U heapB w wid T rs W heap ps W2 heap2 ps2 :=
  ⟨a.stp.trans b.stp, (keepsF_trans ⟨a.stp.keeps, a.fin, a.dec⟩ ⟨b.stp.keeps, b.fin, b.dec⟩).2.1,
    fun i c hc => a.dec i c (b.dec i c hc), b.wl, b.small, a.reads.trans b.reads, ⟨a.growth.trans b.growth,
    a.allocations.reads.trans (a.stp.ctx ▸ b.allocations.reads)⟩⟩

/-- The keeping of a walk function gives `KeepsF`. -/
theorem WS.keepsF {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap}
    {ps ps' : List Place} (h : WS nodes P A N U heapB w wid T rs W heap ps W' heap' ps') :
    KeepsF W W' :=
  ⟨h.stp.keeps, h.fin, h.dec⟩

/-- **The room of the walk**: the cells and the places of a world in the ledger are at most `S`. -/
theorem wl_cells_places {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (h : WalkState nodes P A N U heapB w wid T rs W heap ps) (hw : WfHeap nodes heap) :
    heap.cells.val.length + ps.length ≤ S P A N := by
  have := wl_load h.1 hw hf
  unfold wlR at this
  omega

/-- **New objects in the world ledger**, of the universe or charged against the table
(`ledger_growR`). -/
theorem wl_newObjsR {W : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps : List Place}
    {X : SObj → Prop} (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    (he : HeapExtends heap heap') (hn : NewObjs nodes X heap heap')
    (hX : ∀ o, X o → o ∈ U.obj ∨ o ∈ U.robj T) :
    WalkState nodes P A N U heapB w wid T rs W heap' ps := by
  obtain ⟨⟨ob, h⟩, fund⟩ := h
  obtain ⟨os, hnd, hXo, hheld, hnew, hc⟩ := hn
  exact ⟨⟨ob ++ os, worldRep_mono he h.rep,
    ledger_growR h.ledger he hnd (fun o ho => hX o (hXo o ho)) hheld hnew hc,
    decCover_grown h.mat he (List.prefix_refl _) (grown_refl W),
    famInv_mono h.fams h.rep.finishedLen he (List.prefix_refl _)⟩,fund⟩

/-- **New objects**: a heap grown by new objects of `U.obj` or charged against the table, nothing
else changed. -/
theorem ws_newR {W : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps : List Place}
    {X : SObj → Prop} (h : WalkState nodes P A N U heapB w wid T rs W heap ps) (hw' : WfHeap nodes heap')
    (he : HeapExtends heap heap') (hn : NewObjs nodes X heap heap')
    (hX : ∀ o, X o → o ∈ U.obj ∨ o ∈ U.robj T)
    (hs' : CellsSmall heap') : WS nodes P A N U heapB w wid T rs W heap ps W heap' ps :=
  ⟨⟨he, hw', rfl, keepsR_refl W, rfl, rfl, List.prefix_refl _, worldRep_mono he h.1.rep⟩,
    fun _ h => Or.inl h, fun _ _ h => h, wl_newObjsR h he hn hX, hs', .refl, .refl ..⟩

/-- **New objects of the universe**: a heap grown by new objects of `U.obj`, nothing else changed. -/
theorem ws_new {W : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps : List Place}
    {X : SObj → Prop} (h : WalkState nodes P A N U heapB w wid T rs W heap ps) (hw' : WfHeap nodes heap')
    (he : HeapExtends heap heap') (hn : NewObjs nodes X heap heap') (hX : ∀ o, X o → o ∈ U.obj)
    (hs' : CellsSmall heap') : WS nodes P A N U heapB w wid T rs W heap ps W heap' ps :=
  ws_newR h hw' he hn (fun o ho => Or.inl (hX o ho)) hs'

end WS

/-! ## The leaves of the walk -/

section Leaves

variable {nodes : List ir.program.Node}

/-- **`path_push`, one object**: the key; its cell is new only for a key with no cell before. -/
theorem path_push_new (hwe : WfExprs nodes) {heap : eval.heap.Heap} {p : Usize}
    {s : eval.heap.Seg} {k : Key} {g : Segment} (hw : WfHeap nodes heap)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max) (hp : PathRep heap p.val k) (hs : SegRep s g) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.path_push heap p s = ok (id, heap') ∧
      HeapExtends heap heap' ∧ WfHeap nodes heap' ∧ PathRep heap' id.val (k ++ [g]) ∧
      NewObjs nodes (· = .key (k ++ [g])) heap heap' := by
  obtain ⟨id, heap', e, -, -, -, hpr, -⟩ :=
    gv_path_push (Lemma.Machine.gvInternAt_of hwe) hw hroom hp hs
  obtain ⟨id', heap'', e2, he, hw'', hcase⟩ := intern_case (d := .PathPush p s) hw (fun _ => hwe)
    hroom (by simp [DraftValid]) (by simp [draftParts]; exact Lists.path_lt hp)
    (by simp [DraftInRange])
    (by simp [KeysFit])
  have e3 : eval.cells.path_push heap p s = eval.heap.Heap.intern heap (.PathPush p s) := rfl
  rw [e3, e2] at e
  simp only [Result.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨_, _, by rw [e3, e2], he, hw'', hpr, newObjs_one (o := .key (k ++ [g])) hw'' he hcase hpr⟩

/-- **`make_instance` with no arguments, one object**: the instance. -/
theorem make_instance_new (hwe : WfExprs nodes) {heap : eval.heap.Heap} {d p : Usize} {dl : Nat}
    {k : Key} (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : NatRep d dl) (hp : PathRep heap p.val k) :
    ∃ (id : Usize) (heap' : eval.heap.Heap),
      eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) = ok (id, heap') ∧
      HeapExtends heap heap' ∧ WfHeap nodes heap' ∧ InstanceRep nodes heap' id.val (.mk dl k []) ∧
      (CellsSmall heap → CellsSmall heap') ∧
      NewObjs nodes (· = .inst (.mk dl k [])) heap heap' := by
  obtain ⟨id, heap', e, -, -, -, hir, hsm, -⟩ :=
    gv_make_instance (Lemma.Machine.gvInternAt_of hwe) hw hroom hd hp
  obtain ⟨id', heap'', e2, he, hw'', hcase⟩ :=
    intern_case (d := .Instance d p (alloc.vec.Vec.new eval.heap.Arg).deref) hw (fun _ => hwe)
      hroom (by simp [DraftValid]) (by simp [draftParts, alloc.vec.Vec.deref]; exact Lists.path_lt hp)
      (by simp [DraftInRange]) (by simp [KeysFit])
  have e3 : eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) =
      eval.heap.Heap.intern heap (.Instance d p (alloc.vec.Vec.new eval.heap.Arg).deref) := rfl
  rw [e3, e2] at e
  simp only [Result.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨_, _, by rw [e3, e2], he, hw'', hir, hsm,
    newObjs_one (o := .inst (.mk dl k [])) hw'' he hcase hir⟩

end Leaves

section Ledger

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : WalkBudget}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {T : List Key} {rs : Runs}

/-- **`path_push` in the walk**: a key of the universe or charged against the table. -/
theorem ws_path_pushR {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) {p : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment}
    (hp : PathRep heap p.val k) (hs : SegRep s g)
    (hU : SObj.key (k ++ [g]) ∈ U.obj ∨ SObj.key (k ++ [g]) ∈ U.robj T) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.path_push heap p s = ok (id, heap') ∧
      PathRep heap' id.val (k ++ [g]) ∧ WS nodes P A N U heapB w wid T rs W heap ps W heap' ps := by
  have hL := wl_cells_places hf h hw
  obtain ⟨id, heap', e, he, hw', hpr, hn⟩ := path_push_new hwe hw (by omega) hp hs
  exact ⟨id, heap', e, hpr, ws_newR h hw' he hn (fun o ho => ho ▸ hU)
    (path_push_small hw (by omega) hp e hcs)⟩

/-- **`path_push` in the walk**: a key of the universe. -/
theorem ws_path_push {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) {p : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment}
    (hp : PathRep heap p.val k) (hs : SegRep s g) (hU : SObj.key (k ++ [g]) ∈ U.obj) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.path_push heap p s = ok (id, heap') ∧
      PathRep heap' id.val (k ++ [g]) ∧ WS nodes P A N U heapB w wid T rs W heap ps W heap' ps :=
  ws_path_pushR hf hwe hw hcs h hroom hp hs (Or.inl hU)

/-- **`make_frame` in the walk**: a frame of the universe or charged against the table. -/
theorem ws_make_frameR {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) {i : Usize} {o : Option Usize} {I : Instance}
    {ol : Option Nat} (hi : InstanceRep nodes heap i.val I) (ho : OptNatRep o ol)
    (hU : SObj.frame (.mk I [] ol) ∈ U.obj ∨ SObj.frame (.mk I [] ol) ∈ U.robj T) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.make_frame heap i o = ok (id, heap') ∧
      FrameRep nodes heap' id.val (.mk I [] ol) ∧
      WS nodes P A N U heapB w wid T rs W heap ps W heap' ps := by
  have hL := wl_cells_places hf h hw
  obtain ⟨id, heap', e, hst, hfr, hn⟩ := make_frame_new hwe hw (by omega) hi ho
  exact ⟨id, heap', e, hfr, ws_newR h hst.2.1 hst.1 hn (fun o' ho' => ho' ▸ hU)
    (make_frame_small hwe hw (by omega) hi ho e hcs)⟩

/-- **`make_frame` in the walk**: a frame of the universe. -/
theorem ws_make_frame {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) {i : Usize} {o : Option Usize} {I : Instance}
    {ol : Option Nat} (hi : InstanceRep nodes heap i.val I) (ho : OptNatRep o ol)
    (hU : SObj.frame (.mk I [] ol) ∈ U.obj) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.make_frame heap i o = ok (id, heap') ∧
      FrameRep nodes heap' id.val (.mk I [] ol) ∧
      WS nodes P A N U heapB w wid T rs W heap ps W heap' ps :=
  ws_make_frameR hf hwe hw hcs h hroom hi ho (Or.inl hU)

/-- **`make_instance` with no arguments in the walk**: charge the instance at the current table. -/
theorem ws_make_instance {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) {d p : Usize} {dl : Nat} {k : Key}
    (hd : NatRep d dl) (hp : PathRep heap p.val k) (hU : SObj.inst (.mk dl k []) ∈ U.obj ∨
      SObj.inst (.mk dl k []) ∈ U.robj T) :
    ∃ (id : Usize) (heap' : eval.heap.Heap),
      eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) = ok (id, heap') ∧
      InstanceRep nodes heap' id.val (.mk dl k []) ∧
      WS nodes P A N U heapB w wid T rs W heap ps W heap' ps := by
  have hL := wl_cells_places hf h hw
  obtain ⟨id, heap', e, he, hw', hir, hsm, hn⟩ := make_instance_new hwe hw (by omega) hd hp
  exact ⟨id, heap', e, hir, ws_newR h hw' he hn (fun o ho => ho ▸ hU) (hsm hcs)⟩

/-- **`World::id` in the walk**: the id of a place of the universe. -/
theorem id_W {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : WalkSlot U π)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.id W p ⦃ r => ∃ ps', ps'[r.1.val]? = some π ∧
      WS nodes P A N U heapB w wid T rs W heap ps r.2 heap ps' ⦄ := by
  refine spec_mono (with_call (id_slots_L hf hwe hw h.1 hp hπ.paid (by omega))) ?_
  rintro ⟨i,V⟩ ⟨call,out,change,step,slot,ledger⟩
  exact ⟨out,slot,step.toStp,step.fm,step.nd,⟨ledger,h.2⟩,hcs,step.reads,hπ.lookup change,
    ReadSlots.ofLookup hπ h.1.rep hp call change slot step.rep⟩

/-- **`World::insert_id` in the walk**: the id of a place of the universe, added to a set. -/
theorem insert_id_W {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : WalkSlot U π)
    {s : eval.query.table.IdSet} (hs : ReadsOk ps s) (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.insert_id W p s ⦃ r => ∃ ps',
      WS nodes P A N U heapB w wid T rs W heap ps r.1 heap ps' ∧ ReadsOk ps' r.2 ∧
      ∃ i xs xs', IdSetRep s xs ∧ IdSetRep r.2 xs' ∧ ps'[i]? = some π ∧
        (∀ x, x ∈ xs' ↔ x ∈ xs ∨ x = i) ⦄ := by
  have hL := wl_cells_places hf h hw
  obtain ⟨xs, hxs, hxl⟩ := hs
  have hxlen := readsOk_length hxs hxl
  unfold eval.query.world.World.insert_id
  step with id_W hf hwe hw hcs h hp hπ hroom as ⟨id, W1, ps1, hid, hst⟩
  have hL1 := wl_cells_places hf hst.wl hw
  have hidl : id.val < ps1.length := (List.getElem?_eq_some_iff.mp hid).1
  refine spec_bind (idSet_insert_spec hxs id (by have := hst.stp.pre.length_le; omega)) ?_
  rintro ⟨b, s1⟩ ⟨-, hs1⟩
  refine (spec_ok _).mpr ⟨ps1, hst, ⟨_, hs1, fun x hx => ?_⟩, id.val, xs, _, hxs, hs1, hid,
    fun x => ?_⟩
  · split at hx
    · exact lt_of_lt_of_le (hxl x hx) hst.stp.pre.length_le
    · rcases List.mem_append.mp hx with hx | hx
      · exact lt_of_lt_of_le (hxl x hx) hst.stp.pre.length_le
      · simp at hx; omega
  · split
    · rename_i hm
      constructor
      · exact Or.inl
      · rintro (hx | rfl)
        · exact hx
        · exact hm
    · simp

/-- **`World::recall` in the walk** (`recall_L` with what the walk keeps): the record of the place,
or the place when it is not finished; the only place it finishes is the place itself, materialized. -/
theorem recall_W {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : WalkSlot U π)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.recall W heap p ⦃ q => ∃ ps',
      WS nodes P A N U heapB w wid T rs W heap ps q.2.1 q.2.2 ps' ∧ π ∈ ps' ∧
      (∀ r, q.1 = .Ok r → ∃ a, RecordRep nodes q.2.2 ps' r a ∧ ARec.Rep w π a ∧
        FinRec nodes q.2.1 q.2.2 ps' π a ∧ StoredCopy nodes q.2.1 q.2.2 ps' π r a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ⦄ := by
  refine spec_mono (with_call (recall_copy_slots_L E h64 hf hwe hw hcs h.1 hp hπ.paid hroom (fixed := h.fixed hπ))) ?_
  rintro ⟨r,V,h'⟩ ⟨call,run,small,out,slots,step,mem,ledger,success,suspend,_⟩
  have reads := slots.readSlots hπ step.ctx step.wf step.rep ledger.choose_spec.fams
  have source (plan : P.queryRoom A N ≤ roomCap) (s) (eq : r = .Ok s) : ChildRecord V h' s := by
    obtain ⟨a,rep,_,_,stored⟩ := success s eq
    have led := ledger.choose_spec.ledger
    have bounds := recordCounts plan (ledger_cells led step.wf hf.toStaticFits)
      ((length_le_card led.psNodup led.places).trans hf.places)
    exact ⟨bounds.1,nodes,out,a,bounds.2,rep,π,stored⟩
  suffices growth : WalkGrowth U w T ps out from
    ⟨out,⟨step.1,step.fm,step.nd,⟨ledger,h.2⟩,small,.read call run source,growth,reads⟩,mem,success,suspend⟩
  rcases U with ⟨U, mode, _ | origin⟩
  · trivial
  · intro fixed q inside
    rcases slots.2 q inside with old | ⟨rfl,_⟩ | ⟨_,image,_⟩
    · exact .inl old
    · exact .inr hπ.2
    · obtain ⟨X,hx,b,i,c,rep,atI,_,_,_,canon,distinct,_⟩ := image
      obtain ⟨src,dst,_,_,srcAt,dstAt,_,_,_,_,_,_,loop,_⟩ := rep.canon i.val c canon
      cases Option.some.inj (srcAt.symm.trans atI)
      obtain rfl := loop_fixed loop (fun n root _ => firstMet_find (fixed π hπ.2 n root))
      exact (distinct ((rep.table.2.1.getElem?_inj ((List.getElem?_eq_some_iff.mp dstAt).1)).mp
        (dstAt.trans atI.symm))).elim

/-- **`World::rep` in the walk** (`rep_L` with what the walk keeps). -/
theorem rep_W {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : WalkSlot U π)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.rep W heap p ⦃ q => ∃ ps',
      WS nodes P A N U heapB w wid T rs W heap ps q.2.1 q.2.2 ps' ∧ π ∈ ps' ∧
      (∀ r, q.1 = .Ok r → ∃ a, RepRep nodes q.2.2 r a.rep ∧ ARec.Rep w π a ∧
        FinRec nodes q.2.1 q.2.2 ps' π a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ⦄ := by
  unfold eval.query.world.World.rep
  step with recall_W E h64 hf hwe hw hcs h hp hπ hroom as ⟨r, W1, heap1, ps1, hst, hmem, hok, herr⟩
  cases r with
  | Ok v =>
    rw [branch_ok', bind_ok]
    obtain ⟨a, hra, har, haF, -⟩ := hok v rfl
    refine (spec_ok _).mpr ⟨ps1, hst, hmem, fun r e => ?_, fun e he => ?_⟩
    · injection e with e
      subst e
      exact ⟨a, hra.1, har, haF⟩
    · cases he
  | Err e =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok]
    refine (spec_ok _).mpr ⟨ps1, hst, hmem, fun r e => ?_, fun e' he => ?_⟩
    · cases e
    · injection he with he
      subst he
      exact herr e rfl

end Ledger

end Lemma.Link.QueryWorld
