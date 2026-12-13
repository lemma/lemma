module
public import Proofs.Query.RecallChain
public import Proofs.Query.RustWorldRulesBodyRule
public import Proofs.Steps.ListsWf

/-! The room of `compute`, route B, layer 4 (rd-run-9, rd-run-10): the cells a run makes.

A run of `compute` at a place `π` interns cells of three kinds: the cells of the abstract step and of
the rules at `π`, the cells of the renamer (`recall` materializes a decided place; counted by its
memo), and the places of the table (`World::id`). The ledger charges the first kind by count
(option A of sl-run-2, decided 2026-12-10): a run opens at `π` (`ledger_open`, at most `U.mult π`
runs at `π`) and every cell it makes is charged to it (`ledger_bump`, `wl_bump`), at most `U.dr π`.

This file gives that bookkeeping, the leaves that intern one object with the count of their new
cells (`thunk_pending_new`, `frame_extend_new`: a cell is new only when its object had no cell,
`NewObjs`, so at most one), and `World::recall`, `World::rep` and `World::id` in the ledger with the
facts the rules read (`recall_L`, `rep_L`, `id_L`); these keep the runs charged (`WL` at one `rs`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.Lists

/-! ## New objects -/

section New

variable {nodes : List ir.program.Node}

/-- A cell that stands for an object is a cell of the heap. -/
theorem objRep_lt {heap : eval.heap.Heap} {i : Nat} {o : SObj} (h : ObjRep nodes heap i o) :
    i < heap.cells.val.length := by
  cases o with
  | key k => exact path_lt h
  | val v => exact value_lt h
  | thunk t => exact thunk_lt h
  | inst I => exact instance_lt h
  | frame Φ => exact frame_lt h
  | subj s => exact subject_lt h
  | src s => exact source_lt h
  | srcs ss =>
    obtain ⟨s, hs, -⟩ := h
    exact (List.getElem?_eq_some_iff.mp hs).1

/-- **The new cells of `heap'` over `heap`**: as many as a list of distinct objects that satisfy
`X`, each held by a cell of `heap'` and by none of `heap`. -/
def NewObjs (nodes : List ir.program.Node) (X : SObj → Prop) (heap heap' : eval.heap.Heap) : Prop :=
  ∃ os : List SObj, os.Nodup ∧ (∀ o ∈ os, X o) ∧ (∀ o ∈ os, ∃ i, ObjRep nodes heap' i o) ∧
    (∀ o ∈ os, ∀ i, ¬ ObjRep nodes heap i o) ∧
    heap'.cells.val.length = heap.cells.val.length + os.length

theorem newObjs_refl (X : SObj → Prop) (heap : eval.heap.Heap) : NewObjs nodes X heap heap :=
  ⟨[], List.nodup_nil, by simp, by simp, by simp, by simp⟩

/-- **Interning one object**: the heap is the same, or its one new cell, at the id given, stands
for the object, which no cell of the heap before stood for. -/
theorem newObjs_one {heap heap' : eval.heap.Heap} (hw' : WfHeap nodes heap')
    (he : HeapExtends heap heap') {id : Nat}
    (hcase : heap' = heap ∨
      ∃ c, heap'.cells.val = heap.cells.val ++ [c] ∧ id = heap.cells.val.length)
    {o : SObj} (ho : ObjRep nodes heap' id o) : NewObjs nodes (· = o) heap heap' := by
  rcases hcase with rfl | ⟨c, hc, rfl⟩
  · exact newObjs_refl _ _
  · refine ⟨[o], List.nodup_singleton o, by simp, by simp; exact ⟨_, ho⟩, ?_, by rw [hc]; simp⟩
    simp only [List.mem_singleton, forall_eq]
    intro i hi
    have h1 := objRep_lt hi
    have h2 := objRep_inj hw' (objRep_mono he hi) ho
    omega

end New

/-! ## The cells of a run in the ledger -/

section Run

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap}

/-- **A run opens**: a run at a place `π` of `U.runs` with fewer than `U.mult π` runs charged so far
is charged with no cell yet. -/
theorem ledger_open {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} {rs : Runs} {G : List SObj}
    (hl : LedgerInv nodes P A N U heapB W heap ps T rs G) {π : Place} (hπ : π ∈ U.activeRuns T)
    (hm : (rs.map Prod.fst).count π < U.mult π) :
    LedgerInv nodes P A N U heapB W heap ps T (rs ++ [(π, 0)]) G :=
  { cells := by have := hl.cells; simp only [runCells, List.map_append, List.sum_append] at this ⊢
                simp; omega
    reqSub := hl.reqSub
    obj := hl.obj, robj := hl.robj, objNodup := hl.objNodup, objHeld := hl.objHeld
    runs := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hl.runs x hx
      · simp only [List.mem_singleton] at hx; subst hx; exact ⟨hπ, Nat.zero_le _⟩
    runCount := fun σ => by
      rw [List.map_append, List.count_append]
      by_cases e : σ = π
      · subst e; simp; omega
      · have := hl.runCount σ
        rw [List.map_cons, List.map_nil, List.count_singleton]
        simp [Ne.symm e, this]
    memo := hl.memo, memoNodup := hl.memoNodup, places := hl.places, psNodup := hl.psNodup
    roots := hl.roots, reached := hl.reached, reachedNodup := hl.reachedNodup
    reachedCard := hl.reachedCard }

/-- **The cells of the open run**: a heap grown by at most `c` cells, charged to the run at `π` that
made `u` cells so far, keeps the ledger while the run stays within `U.dr π`. -/
theorem ledger_bump {W : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps : List Place}
    {T : List Key} {rs : Runs} {G : List SObj} {π : Place} {u c : Nat}
    (hl : LedgerInv nodes P A N U heapB W heap ps T (rs ++ [(π, u)]) G)
    (he : HeapExtends heap heap') (hc : heap'.cells.val.length ≤ heap.cells.val.length + c)
    (hu : u + c ≤ U.dr π) :
    LedgerInv nodes P A N U heapB W heap' ps T (rs ++ [(π, u + c)]) G :=
  { cells := by
      have h1 := hl.cells
      have := ledger_held_mono (nodes := nodes) he (reqOut U G)
      simp only [runCells, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at h1 ⊢
      omega
    reqSub := hl.reqSub
    obj := hl.obj, robj := hl.robj, objNodup := hl.objNodup
    objHeld := fun o ho => by
      obtain ⟨i, hi⟩ := hl.objHeld o ho
      exact ⟨i, objRep_mono he hi⟩
    runs := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact hl.runs x (List.mem_append_left _ hx)
      · simp only [List.mem_singleton] at hx; subst hx
        exact ⟨(hl.runs (π, u) (by simp)).1, hu⟩
    runCount := fun σ => by
      have := hl.runCount σ
      simpa only [List.map_append, List.map_cons, List.map_nil] using this
    memo := fun x hx => by
      obtain ⟨o, ho, hr⟩ := hl.memo x hx
      exact ⟨o, ho, memoRel_mono he hr⟩
    memoNodup := hl.memoNodup, places := hl.places, psNodup := hl.psNodup, roots := hl.roots
    reached := fun x hx => by
      obtain ⟨R, hR, hr⟩ := hl.reached x hx
      exact ⟨R, hR, reachRel_mono he hr⟩
    reachedNodup := hl.reachedNodup
    reachedCard := hl.reachedCard }

/-- **The world ledger of the world `W` with the runs `rs`**, the form the rules carry: the rules
keep the runs charged before them, and charge the cells they make to the open run, the last of
`rs`. -/
def WL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (images : Finset Place := U.places) : Prop :=
  ∃ ob : List SObj, WorldLedger nodes P A N U heapB heap W w wid ps T rs ob U.places images

/-- **A heap grown by cells of the open run, in the world ledger.** -/
theorem wl_bump {w : World} {wid : Bool} {T : List Key} {W : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps : List Place} {rs : Runs} {π : Place} {u c : Nat}
    (h : WL nodes P A N U heapB w wid T (rs ++ [(π, u)]) W heap ps) (he : HeapExtends heap heap')
    (hc : heap'.cells.val.length ≤ heap.cells.val.length + c) (hu : u + c ≤ U.dr π) :
    WL nodes P A N U heapB w wid T (rs ++ [(π, u + c)]) W heap' ps := by
  obtain ⟨ob, h⟩ := h
  exact ⟨ob, worldRep_mono he h.rep, ledger_bump h.ledger he hc hu,
    decCover_grown h.mat he (List.prefix_refl _) (grown_refl W),
    famInv_mono h.fams h.rep.finishedLen he (List.prefix_refl _)⟩

/-- The world ledger bounds the measure of the world by `S`. -/
theorem wl_load {images : Finset Place} {w : World} {wid : Bool} {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {rs : Runs} {Dr : Place → Nat}
    (h : WL nodes P A N U heapB w wid T rs W heap ps images) (hw : WfHeap nodes heap)
    (hf : UnivFits P A N U Dr heapB) : wlR W heap ps T ≤ S P A N := by
  obtain ⟨ob, h⟩ := h
  exact ledger_load h.ledger hw hf

/-- The world ledger has the world of the model. -/
theorem WL.rep {images : Finset Place} {w : World} {wid : Bool} {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {rs : Runs}
    (h : WL nodes P A N U heapB w wid T rs W heap ps images) : WorldRep nodes heap W w wid ps T :=
  h.choose_spec.rep

end Run

/-! ## Leaves that intern one object -/

section Leaves

variable {nodes : List ir.program.Node}

/-- `Heap::intern` with the case of its cells: the same heap, or one cell more at the id given. -/
theorem intern_case {heap : eval.heap.Heap} {d : eval.heap.Draft}
    (hw : WfHeap nodes heap) (hwe : NeedsExprs d → WfExprs nodes)
    (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : DraftValid heap d) (hp : ∀ j ∈ draftParts d, j < heap.cells.val.length)
    (hr : DraftInRange nodes.length d) (hk : KeysFit d) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.heap.Heap.intern heap d = ok (id, heap') ∧
      HeapExtends heap heap' ∧ WfHeap nodes heap' ∧
      (heap' = heap ∨ ∃ c, heap'.cells.val = heap.cells.val ++ [c] ∧
        id.val = heap.cells.val.length) := by
  obtain ⟨id, heap', hint, hext, hw', -, -, -, hcase⟩ :=
    heap_intern_spec heap d hw hwe hroom hd hp hr hk
  exact ⟨id, heap', hint, hext, hw', hcase⟩

/-- **`thunk_pending`, one object**: the pending thunk of an expression in a frame; its cell is new
only for a thunk with no cell before. -/
theorem thunk_pending_new (hwe : WfExprs nodes) {heap : eval.heap.Heap} {e f : Usize} {x : Expr}
    {Φ : Frame} (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (he : ExprRep nodes e.val x) (hf : FrameRep nodes heap f.val Φ) :
    ∃ (t : Usize) (heap' : eval.heap.Heap), eval.cells.thunk_pending heap e f = ok (t, heap') ∧
      HeapGrow nodes 2 heap heap' ∧ (CellsSmall heap → CellsSmall heap') ∧
      ThunkRep nodes heap' t.val (.pending x Φ) ∧
      NewObjs nodes (· = .thunk (.pending x Φ)) heap heap' := by
  obtain ⟨t, heap', e1, hg, hcs, hT⟩ := thunk_pending_grow hwe hw hroom he hf
  obtain ⟨t', heap'', e2, -, hw'', hcase⟩ := intern_case (d := .Pending e f) hw (fun _ => hwe) hroom
    trivial (by simpa [draftParts] using frame_lt hf) (expr_lt he) trivial
  have e0 : eval.cells.thunk_pending heap e f = eval.heap.Heap.intern heap (.Pending e f) := rfl
  rw [e0, e2] at e1
  simp only [Result.ok.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  exact ⟨_, _, by rw [e0, e2], hg, hcs, hT, newObjs_one hw'' hg.1 hcase hT⟩

/-- **`frame_extend`, one object**: the frame with one binder more; its cell is new only for a
frame with no cell before. -/
theorem frame_extend_new (hwe : WfExprs nodes) {heap : eval.heap.Heap}
    {frame operator thunk j : Usize} {Φ : Frame} {op : Expr} {t : Ir.Thunk} {jl : Nat}
    (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hΦ : FrameRep nodes heap frame.val Φ) (hop : ExprRep nodes operator.val op)
    (ht : ThunkRep nodes heap thunk.val t) (hj : NatRep j jl) :
    ∃ (f : Usize) (heap' : eval.heap.Heap),
      eval.cells.frame_extend heap frame operator thunk j = ok (f, heap') ∧
      HeapGrow nodes 4 heap heap' ∧ (CellsSmall heap → CellsSmall heap') ∧
      FrameRep nodes heap' f.val (Φ.extend op t jl) ∧
      NewObjs nodes (· = .frame (Φ.extend op t jl)) heap heap' := by
  obtain ⟨f, heap', e1, hg, hcs, hF⟩ := frame_extend_grow hwe hw hroom hΦ hop ht hj
  obtain ⟨I, bl, ol⟩ := Φ
  obtain ⟨i, o, hfi, hfo, hI, -⟩ := frame_instance_owner hΦ
  have e0 : eval.cells.frame_extend heap frame operator thunk j =
      eval.heap.Heap.intern heap (.Frame i o { thunk, position := j, operator } frame) := by
    unfold eval.cells.frame_extend
    rw [hfi, bind_ok, hfo, bind_ok]
  obtain ⟨f', heap'', e2, -, hw'', hcase⟩ := intern_case
    (d := .Frame i o { thunk, position := j, operator } frame) hw (fun _ => hwe) hroom
    trivial (by
      intro x hx
      simp only [draftParts, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact instance_lt hI
      · exact thunk_lt ht
      · exact frame_lt hΦ) (expr_lt hop) trivial
  rw [e0, e2] at e1
  simp only [Result.ok.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  exact ⟨_, _, by rw [e0, e2], hg, hcs, hF, newObjs_one hw'' hg.1 hcase hF⟩

end Leaves

/-! ## `World::recall`, `World::rep` and `World::id` in the ledger, with what the rules read -/

section World

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {rs : Runs}

/-- The semantic step and physical reads have the same endpoints. -/
structure ReadStep (P : Program) (A : Annotations) (N : Nat)
    (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (V : eval.query.world.World) (hv : eval.heap.Heap) (out : List Place) : Prop
    extends StpF nodes w wid T W heap ps V hv out where
  reads : RecallChain P A N (indices W) (indices V)

section Reads
variable {w : World} {wid : Bool} {T : List Key} {W V X : eval.query.world.World}
  {h hv hx : eval.heap.Heap} {ps mid out : List Place}

theorem ReadStep.refl (hw : WfHeap nodes h) (rep : WorldRep nodes h W w wid ps T) :
    ReadStep P A N nodes w wid T W h ps W h ps := ⟨StpF.refl hw rep,.refl⟩

theorem ReadStep.of_stp_same (step : Stp nodes w wid T W h ps W hv out) :
    ReadStep P A N nodes w wid T W h ps W hv out := ⟨.of_stp_same step,.refl⟩

theorem ReadStep.trans (a : ReadStep P A N nodes w wid T W h ps V hv mid)
    (b : ReadStep P A N nodes w wid T V hv mid X hx out) :
    ReadStep P A N nodes w wid T W h ps X hx out :=
  ⟨a.toStpF.trans b.toStpF,a.reads.trans b.reads⟩

end Reads

/-- **`World::id` in the ledger** with `StpF` (`id_R`): the id of a place of the universe of the
places. -/
theorem id_slots_L {images : Finset Place} {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {w : World} {wid : Bool} {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (h : WL nodes P A N U heapB w wid T rs W heap ps images)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : π ∈ U.places)
    (hroom : S P A N + 2 ≤ Usize.max)
    (fund : LookupBudget P A N ps π := h.choose_spec.lookupBudget hf hπ) :
    eval.query.world.World.id W p ⦃ r => ∃ ps', (ps' = ps ∨ (π ∉ ps ∧ ps' = ps ++ [π])) ∧ ReadStep P A N nodes w wid T W heap ps r.2 heap ps' ∧
      ps'[r.1.val]? = some π ∧ WL nodes P A N U heapB w wid T rs r.2 heap ps' images ⦄ := by
  obtain ⟨ob, h⟩ := h
  have hL := ledger_load h.ledger hw hf
  unfold wlR at hL
  refine spec_mono (with_call (world_id_ledger_spec hf hwe hw h hp hπ (by omega) fund)) ?_
  rintro ⟨i, W1⟩ ⟨lookup,ps1, change, hid, h1, hpad, hpre⟩
  have hkr := keepsR_padded hpad
  obtain ⟨t, cc, ss, ff, wt, aa, e, -⟩ := _root_.id hpad
  dsimp only at e
  subst e
  have hkf := keepsF_padded hpad
  exact ⟨ps1, change, ⟨⟨⟨heapExtends_refl _, hw, rfl, hkr, rfl, rfl, hpre, h1.rep⟩, hkr.2.1, hkf.2.1, hkf.2.2⟩,.lookup lookup⟩,
    hid, ob, h1⟩

theorem id_hit_L {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {w : World} {wid : Bool} {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (h : WL nodes P A N U heapB w wid T rs W heap ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : π ∈ U.places)
    (hroom : S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.id W p ⦃ r => ∃ ps', (π ∈ ps → ps' = ps) ∧ ReadStep P A N nodes w wid T W heap ps r.2 heap ps' ∧
      ps'[r.1.val]? = some π ∧ WL nodes P A N U heapB w wid T rs r.2 heap ps' ⦄ := by
  refine spec_mono (id_slots_L hf hwe hw h hp hπ hroom) ?_
  rintro r ⟨out,change,step,slot,ledger⟩
  exact ⟨out,fun mem => change.resolve_right (fun added => added.1 mem),step,slot,ledger⟩

theorem id_L {Dr : Place → Nat} (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {w : World} {wid : Bool} {T : List Key} {W : eval.query.world.World} {heap : eval.heap.Heap}
    {ps : List Place} (hw : WfHeap nodes heap) (h : WL nodes P A N U heapB w wid T rs W heap ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : π ∈ U.places)
    (hroom : S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.id W p ⦃ r => ∃ ps', ReadStep P A N nodes w wid T W heap ps r.2 heap ps' ∧
      ps'[r.1.val]? = some π ∧ WL nodes P A N U heapB w wid T rs r.2 heap ps' ⦄ := by
  refine spec_mono (id_hit_L hf hwe hw h hp hπ hroom) ?_
  rintro r ⟨ps', -, step, slot, ledger⟩
  exact ⟨ps', step, slot, ledger⟩

/-- A recall can intern its raw operand and the actual inverse images of its
finished record. A replay of a finished slot leaves every physical index intact. -/
def RecallSlots (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key) (W W' : eval.query.world.World)
    (heap' : eval.heap.Heap) (old out : List Place) (src : Place) : Prop :=
  (∀ i : Nat, old[i]? = some src → W.finished.val[i]? = some true → out = old) ∧
  ∀ p ∈ out, p ∈ old ∨ (p = src ∧ InternAt nodes W.ctx w wid T src) ∨
    ∃ a, InverseAt nodes w wid T W' heap' out src p ∧ FinRec nodes W' heap' out src a ∧ p ∈ a.reads ++ a.families

/-- **`World::recall` in the ledger**, with what the rules read of it (`recall_walk`): the world
keeps what `ensure` relies on and the records of the finished places (`StpF`), an `Ok` is the exact
record of the place, finished (`FinRec`), an `Err` names the place, not finished, and the only place
it finishes is the place itself. The room is `4 * S + 2 ≤ Usize.max`. -/
theorem recall_copy_slots_L {images : Finset Place} {w : World} {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {wid : Bool} {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) (h : WL nodes P A N U heapB w wid T rs W heap ps images)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : π ∈ U.places)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (fund : LookupBudget P A N ps π := h.choose_spec.lookupBudget hf hπ)
    (fixed : images ≠ U.places → ∀ {V : eval.query.world.World} {out} {i c : Usize},
      WorldRep nodes heap V w wid out T → out[i.val]? = some π →
      V.canon.val[i.val]? = some (some c) → c.val = i.val := by intro ne; exact (ne rfl).elim) :
    eval.query.world.World.recall W heap p ⦃ q => RecallRun P A N W heap p q ∧ CellsSmall q.2.2 ∧ ∃ ps',
      RecallSlots nodes w wid T W q.2.1 q.2.2 ps ps' π ∧
      StpF nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ π ∈ ps' ∧
      WL nodes P A N U heapB w wid T rs q.2.1 q.2.2 ps' images ∧
      (∀ r, q.1 = .Ok r → ∃ a, RecordRep nodes q.2.2 ps' r a ∧ ARec.Rep w π a ∧
        FinRec nodes q.2.1 q.2.2 ps' π a ∧ StoredCopy nodes q.2.1 q.2.2 ps' π r a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ∧
      (∀ i : Nat, W.finished.val[i]? = some false → q.2.1.finished.val[i]? = some true →
        ps'[i]? = some π) ⦄ := by
  obtain ⟨ob, h⟩ := h
  have hL := ledger_load h.ledger hw hf
  unfold wlR at hL
  unfold eval.query.world.World.recall
  obtain ⟨⟨id,W1⟩,lookup,ps1,hps1,hid,h1,hpad,hpre⟩ := spec_imp_exists
    (world_id_ledger_spec hf hwe hw h hp hπ (by omega) fund)
  simp only [lookup,bind_ok,Std.uncurry_apply_pair,alloc.vec.Vec.index_slice_index]
  have kept (i : Nat) (atI : ps[i]? = some π) : ps1 = ps := hps1.resolve_right
    (fun fresh => fresh.1 (List.mem_of_getElem? atI))
  have raw (q : Place) (mem : q ∈ ps1) : q ∈ ps ∨ (q = π ∧ InternAt nodes W.ctx w wid T π) := by
    rcases hps1 with same | ⟨fresh,same⟩
    · exact .inl (same ▸ mem)
    · rw [same] at mem
      exact (List.mem_append.mp mem).imp_right (fun here => ⟨List.mem_singleton.mp here,
        W,heap,ps,p,id,W1,rfl,h.rep,hp,lookup,fresh,same ▸ hid,same ▸ h1.rep⟩)
  have justRaw : RecallSlots nodes w wid T W W1 heap ps ps1 π :=
    ⟨fun i atI _ => kept i atI,fun q mem => (raw q mem).imp_right Or.inl⟩
  have hkf1 := keepsF_padded hpad
  have hst1 : Stp nodes w wid T W heap ps W1 heap ps1 := by
    obtain ⟨t, cc, ss, ff, wt, aa, rfl, -⟩ := _root_.id hpad
    exact ⟨heapExtends_refl _, hw, rfl, keepsR_padded hpad, rfl, rfl, hpre, h1.rep⟩
  have hsf1 : StpF nodes w wid T W heap ps W1 heap ps1 := ⟨hst1, hst1.keeps.2.1, hkf1.2.1, hkf1.2.2⟩
  have hL1 := ledger_load h1.ledger hw hf
  unfold wlR at hL1
  have hidl : id.val < ps1.length := (List.getElem?_eq_some_iff.mp hid).1
  have hmem : π ∈ ps1 := List.mem_of_getElem? hid
  have hnd : ps1.Nodup := h1.rep.table.2.1
  have hfl : id.val < W1.finished.val.length := by rw [h1.rep.finishedLen]; exact hidl
  obtain ⟨b, hb⟩ : ∃ b, W1.finished.val[id.val]? = some b := ⟨_, List.getElem?_eq_getElem hfl⟩
  rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hb, bind_ok]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcl : id.val < W1.canon.val.length := by rw [h1.rep.canonLen]; exact hidl
    obtain ⟨o, ho⟩ : ∃ o, W1.canon.val[id.val]? = some o := ⟨_, List.getElem?_eq_getElem hcl⟩
    rw [(vec_index_usize_eq_ok_iff _ _ _).mpr ho, bind_ok]
    cases o with
    | none =>
      refine (spec_ok _).mpr ⟨⟨id,W1,lookup,.inr (.inl ⟨hb,rfl⟩)⟩,hcs, ps1, justRaw, hsf1, hmem, ⟨ob, h1⟩,
        fun r e => ?_, fun e he => ?_, fun i h0 h1' => ?_⟩
      · cases e
      · injection he with he
        exact ⟨he.symm, unfin_of hnd hid hb⟩
      · rw [finished_padded hpad h0] at h1'
        cases h1'
    | some c =>
      dsimp only
      obtain ⟨π0, π', v, ks, hπ0, hπ', hv, -, -, -, -, -⟩ := h1.rep.canon id.val c ho
      have hcl2 : c.val < W1.finished.val.length := by
        rw [h1.rep.finishedLen]; exact (List.getElem?_eq_some_iff.mp hπ').1
      obtain ⟨b1, hb1⟩ : ∃ b, W1.finished.val[c.val]? = some b :=
        ⟨_, List.getElem?_eq_getElem hcl2⟩
      rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hb1, bind_ok]
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine (spec_ok _).mpr ⟨⟨id,W1,lookup,.inr (.inl ⟨hb,rfl⟩)⟩,hcs, ps1, justRaw, hsf1, hmem, ⟨ob, h1⟩,
          fun r e => ?_, fun e he => ?_, fun i h0 h1' => ?_⟩
        · cases e
        · injection he with he
          exact ⟨he.symm, unfin_of hnd hid hb⟩
        · rw [finished_padded hpad h0] at h1'
          cases h1'
      · simp only [↓reduceIte]
        have compatible : images = U.places := by
          by_contra different
          have same := fixed different (i := id) h1.rep hid ho
          rw [same,hb] at hb1
          cases hb1
        subst images
        obtain ⟨⟨W2,heap2⟩,call,work,he2,hw2,hcs2,⟨W',t,hgr,hW2,-,-,r',hrec⟩,ps2,hps2,h2,hf2,src,image,atSrc,imageRec,images⟩ :=
          spec_imp_exists (materialize_ledger_slots E h64 hf hwe hw hcs h1 ho hb hb1 hv
            (matCover_of_inv h1 ho hb1 (fun e => by rw [e, hb] at hb1; cases hb1) hv) hroom)
        simp only [call,bind_ok,Std.uncurry_apply_pair]
        dsimp only at he2 hw2 hcs2 hps2 h2 hf2 hW2
        have hid2 : ps2[id.val]? = some π := getElem?_of_prefix hps2 hid
        have hidl2 : id.val < ps2.length := (List.getElem?_eq_some_iff.mp hid2).1
        have hfW' : W'.finished.val[id.val]? = some false := by
          obtain ⟨t', c', s', f', wt', a', r'', hW', -, -, hf', -⟩ := hgr
          rw [hW']
          exact getElem?_of_prefix hf' hb
        have hcne : c.val ≠ id.val := fun e => by rw [e, hb] at hb1; cases hb1
        have hcan2 : W2.canon = W'.canon := by rw [hW2]
        have hfin2 : W2.finished = W'.finished.set id true := by rw [hW2]
        have hdec1 : NoDec W1 W2 := fun i c' hc' => by
          rw [hcan2] at hc'
          obtain ⟨t', c'', s', f', wt', a', r'', hW', -, -, -, -, -, -, hgc⟩ := hgr
          exact hgc i c' (by rw [hW'] at hc'; exact hc')
        have hcW' : W'.canon.val[id.val]? = some (some c) := by
          obtain ⟨t', c'', s', f', wt', a', r'', hW', hpc, -⟩ := hgr
          rw [hW']
          exact getElem?_of_prefix hpc ho
        have hfin1 : FinMat W1 W2 := by
          refine finMat_of_noDec hdec1 h2.rep.finCanon
            (by rw [h1.rep.canonLen, h1.rep.finishedLen]) fun i h0 h1' => ?_
          by_cases e : id.val = i
          · subst e
            exact ⟨c, by rw [hcan2]; exact hcW', hcne⟩
          · have h0' := finished_grown hgr h0
            rw [hfin2] at h1'
            simp only [alloc.vec.Vec.set_val_eq] at h1'
            rw [List.getElem?_set_ne e, h0'] at h1'
            cases h1'
        have hst2 : Stp nodes w wid T W1 heap ps1 W2 heap2 ps2 := by
          have hk := keepsR_trans (keepsR_grown hgr) (keepsR_finish hfW' hrec)
          rw [← hW2] at hk
          obtain ⟨t', c', s', f', wt', a', r', rfl, -⟩ := _root_.id hgr
          subst hW2
          exact ⟨he2, hw2, rfl, hk, rfl, rfl, hps2, h2.rep⟩
        have hsf2 : StpF nodes w wid T W1 heap ps1 W2 heap2 ps2 :=
          ⟨hst2, hst2.keeps.2.1, hfin1, hdec1⟩
        have hL2 := ledger_load h2.ledger hw2 hf
        unfold wlR at hL2
        refine spec_bind (placeTable_record_spec h2.rep.table hidl2) ?_
        intro r hr
        obtain ⟨a, hra, har⟩ := h2.rep.finished id.val π r hid2 hf2 hr
        obtain ⟨hsz, hsz'⟩ := recSize_le hra
        obtain ⟨r1,copy,hr1⟩ := spec_imp_exists (record_copy_spec hra (by omega))
        rw [copy,bind_ok]
        cases Option.some.inj (atSrc.symm.trans hid)
        have actual : RecallSlots nodes w wid T W W2 heap2 ps ps2 π := by
          refine ⟨fun i atI fin => ?_,fun q mem => ?_⟩
          · have eq : i = id.val := (hnd.getElem?_inj
                (List.getElem?_eq_some_iff.mp (getElem?_of_prefix hpre atI)).1).mp
              ((getElem?_of_prefix hpre atI).trans hid.symm)
            have finished := finished_padded hpad fin
            rw [eq,hb] at finished
            cases finished
          · have inside := List.mem_toFinset.mpr mem
            rw [images] at inside
            rcases Finset.mem_union.mp inside with before | made
            · exact (raw q (List.mem_toFinset.mp before)).imp_right Or.inl
            · by_cases present : q ∈ ps1
              · exact (raw q present).imp_right Or.inl
              · exact .inr (.inr ⟨image,⟨W1,heap,ps1,id,c,h1.rep,hid,call,hps2,present,ho,hcne,fresh_slot_index hps2 present mem⟩,imageRec,
                  List.mem_append.mpr (List.mem_append.mp (List.mem_toFinset.mp made)).symm⟩)
        refine (spec_ok _).mpr ⟨⟨id,W1,lookup,.inr (.inr ⟨c,hb,ho,hb1,call,work⟩)⟩,hcs2, ps2, actual, hsf1.trans hsf2, List.mem_of_getElem? hid2,
          ⟨ob, h2⟩, fun r' e => ?_, fun e he => ?_, fun i h0 h1' => ?_⟩
        · injection e with e
          subst e
          exact ⟨a, hr1, har, ⟨id.val, r, hid2, hf2, hr, hra⟩,
            id.val,r,hid2,hf2,hr,hra,copy⟩
        · cases he
        · have h0' := finished_grown hgr (finished_padded hpad h0)
          by_cases e : id.val = i
          · subst e
            exact hid2
          · rw [hW2] at h1'
            simp only [alloc.vec.Vec.set_val_eq] at h1'
            rw [List.getElem?_set_ne e, h0'] at h1'
            cases h1'
  · simp only [↓reduceIte]
    refine spec_bind (placeTable_record_spec h1.rep.table hidl) ?_
    intro r hr
    obtain ⟨a, hra, har⟩ := h1.rep.finished id.val π r hid hb hr
    obtain ⟨hsz, hsz'⟩ := recSize_le hra
    obtain ⟨r1,copy,hr1⟩ := spec_imp_exists (record_copy_spec hra (by omega))
    rw [copy,bind_ok]
    refine (spec_ok _).mpr ⟨⟨id,W1,lookup,.inl ⟨hb,rfl⟩⟩,hcs, ps1, justRaw, hsf1, hmem, ⟨ob, h1⟩,
      fun r' e => ?_, fun e he => ?_, fun i h0 h1' => ?_⟩
    · injection e with e
      subst e
      exact ⟨a, hr1, har, ⟨id.val, r, hid, hb, hr, hra⟩,id.val,r,hid,hb,hr,hra,copy⟩
    · cases he
    · rw [finished_padded hpad h0] at h1'
      cases h1'

theorem recall_source_L {images : Finset Place} {w : World} {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {wid : Bool} {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) (h : WL nodes P A N U heapB w wid T rs W heap ps images)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : π ∈ U.places)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (fund : LookupBudget P A N ps π := h.choose_spec.lookupBudget hf hπ)
    (fixed : images ≠ U.places → ∀ {V : eval.query.world.World} {out} {i c : Usize},
      WorldRep nodes heap V w wid out T → out[i.val]? = some π →
      V.canon.val[i.val]? = some (some c) → c.val = i.val := by intro ne; exact (ne rfl).elim) :
    eval.query.world.World.recall W heap p ⦃ q => (P.queryRoom A N ≤ roomCap → ∀ r, q.1 = .Ok r → ChildRecord q.2.1 q.2.2 r) ∧
      CellsSmall q.2.2 ∧ ∃ ps',
      RecallSlots nodes w wid T W q.2.1 q.2.2 ps ps' π ∧
      ReadStep P A N nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ π ∈ ps' ∧
      WL nodes P A N U heapB w wid T rs q.2.1 q.2.2 ps' images ∧
      (∀ r, q.1 = .Ok r → ∃ a, RecordRep nodes q.2.2 ps' r a ∧ ARec.Rep w π a ∧
        FinRec nodes q.2.1 q.2.2 ps' π a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ∧
      (∀ i : Nat, W.finished.val[i]? = some false → q.2.1.finished.val[i]? = some true →
        ps'[i]? = some π) ⦄ := by
  refine spec_mono (with_call (recall_copy_slots_L E h64 hf hwe hw hcs h hp hπ hroom fund fixed)) ?_
  rintro q ⟨call,run,small,out,slots,step,mem,ledger,success,rest⟩
  have source (plan : P.queryRoom A N ≤ roomCap) (r) (eq : q.1 = .Ok r) : ChildRecord q.2.1 q.2.2 r := by
    obtain ⟨a,rep,_,_,stored⟩ := success r eq
    have led := ledger.choose_spec.ledger
    have bounds := recordCounts plan (ledger_cells led step.wf hf.toStaticFits)
      ((length_le_card led.psNodup led.places).trans hf.places)
    exact ⟨bounds.1,nodes,out,a,bounds.2,rep,π,stored⟩
  refine ⟨source,small,out,slots,⟨step,.read call run source⟩,mem,ledger,fun r eq => ?_,rest⟩
  obtain ⟨a,rep,exactRecord,fin,-⟩ := success r eq
  exact ⟨a,rep,exactRecord,fin⟩

theorem recall_slots_L {images : Finset Place} {w : World} {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {wid : Bool} {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) (h : WL nodes P A N U heapB w wid T rs W heap ps images)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : π ∈ U.places)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (fund : LookupBudget P A N ps π := h.choose_spec.lookupBudget hf hπ)
    (fixed : images ≠ U.places → ∀ {V : eval.query.world.World} {out} {i c : Usize},
      WorldRep nodes heap V w wid out T → out[i.val]? = some π →
      V.canon.val[i.val]? = some (some c) → c.val = i.val := by intro ne; exact (ne rfl).elim) :
    eval.query.world.World.recall W heap p ⦃ q => CellsSmall q.2.2 ∧ ∃ ps',
      RecallSlots nodes w wid T W q.2.1 q.2.2 ps ps' π ∧
      ReadStep P A N nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ π ∈ ps' ∧
      WL nodes P A N U heapB w wid T rs q.2.1 q.2.2 ps' images ∧
      (∀ r, q.1 = .Ok r → ∃ a, RecordRep nodes q.2.2 ps' r a ∧ ARec.Rep w π a ∧
        FinRec nodes q.2.1 q.2.2 ps' π a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ∧
      (∀ i : Nat, W.finished.val[i]? = some false → q.2.1.finished.val[i]? = some true →
        ps'[i]? = some π) ⦄ := by
  exact spec_mono (recall_source_L E h64 hf hwe hw hcs h hp hπ hroom fund fixed) fun _ result => result.2

/-- Semantic record and state preservation for callers of recall. -/
theorem recall_L {w : World} {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {wid : Bool} {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) (h : WL nodes P A N U heapB w wid T rs W heap ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : π ∈ U.places)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.recall W heap p ⦃ q => CellsSmall q.2.2 ∧ ∃ ps',
      ReadStep P A N nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ π ∈ ps' ∧
      WL nodes P A N U heapB w wid T rs q.2.1 q.2.2 ps' ∧
      (∀ r, q.1 = .Ok r → ∃ a, RecordRep nodes q.2.2 ps' r a ∧ ARec.Rep w π a ∧
        FinRec nodes q.2.1 q.2.2 ps' π a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ∧
      (∀ i : Nat, W.finished.val[i]? = some false → q.2.1.finished.val[i]? = some true →
        ps'[i]? = some π) ⦄ := by
  apply spec_mono (recall_slots_L E h64 hf hwe hw hcs h hp hπ hroom)
  rintro q ⟨small,out,-,step,rest⟩
  exact ⟨small,out,step,rest⟩

/-- **`World::rep` in the ledger** (`rep_R` with `recall_L`): the rep of the exact record of the
place, finished. -/
theorem rep_L {w : World} {A' : Annotations} {L : Limits} (E : Demand.Env w A' L)
    {wid : Bool} {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} (hw : WfHeap nodes heap)
    (hcs : CellsSmall heap) (h : WL nodes P A N U heapB w wid T rs W heap ps)
    {p : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap p π) (hπ : π ∈ U.places)
    (hroom : 4 * S P A N + 2 ≤ Usize.max) :
    eval.query.world.World.rep W heap p ⦃ q => CellsSmall q.2.2 ∧ ∃ ps',
      ReadStep P A N nodes w wid T W heap ps q.2.1 q.2.2 ps' ∧ π ∈ ps' ∧
      WL nodes P A N U heapB w wid T rs q.2.1 q.2.2 ps' ∧
      (∀ r, q.1 = .Ok r → ∃ a, RepRep nodes q.2.2 r a.rep ∧ FinRec nodes q.2.1 q.2.2 ps' π a) ∧
      (∀ e, q.1 = .Err e → e = p ∧ Unfin q.2.1 ps' π) ⦄ := by
  unfold eval.query.world.World.rep
  step with recall_L E h64 hf hwe hw hcs h hp hπ hroom as
    ⟨r, W1, heap1, hcs1, ps1, hst, hmem, hl, hok, herr, hfin⟩
  cases r with
  | Ok v =>
    rw [branch_ok', bind_ok]
    obtain ⟨a, hra, -, haF⟩ := hok v rfl
    refine (spec_ok _).mpr ⟨hcs1, ps1, hst, hmem, hl, fun r e => ?_, fun e he => ?_⟩
    · injection e with e
      subst e
      exact ⟨a, hra.1, haF⟩
    · cases he
  | Err e =>
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok]
    refine (spec_ok _).mpr ⟨hcs1, ps1, hst, hmem, hl, fun r e => ?_, fun e' he => ?_⟩
    · cases e
    · injection he with he
      subst he
      exact herr e rfl

end World

end Lemma.Link.QueryWorld
