module
public import Proofs.Machine.Bytes
public import Proofs.Bytes.Address
public import Proofs.Machine.BytesTables
public import Proofs.Bytes.Reads
public import Proofs.Machine.BytesPlaced
public import Proofs.Machine.BytesStacks
public import Proofs.Machine.RunLoop0

/-! Every state of the loop of `run_total` over the queue fits in bytes.

`total_bytes` bounds what `total` returns; `placedInv_bytes` bounds every state of its loop over the
queue (`PlacedInv`): the heap (`HeapBytes`), the memo (entries and slots), the reads it keeps (one
vector for each entry, each at most `readsCap` places: `placedInv_kept_bytes`), the queue and the
table of the processed places. `total_states_bytes` (in `BytesCalls`) gives it for `total` of every
accepted request of a plan: the answer of reference and the roots that `total` starts from are those of
`reference_total` and `start_roots`, as in `total_run_cells`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- Every vector of a state of the loop of `run_total` over the queue fits in bytes: the heap, the
entries and slots of the memo, the reads kept (the vector and each of its vectors), the queue, and
the entries and slots of the table of processed places. -/
def PlacedFits (st : eval.heap.Heap × eval.outcome.Memo ×
    alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) × alloc.vec.Vec eval.outcome.Place ×
    eval.table.KeyTable × Usize) : Prop :=
  HeapBytes st.1 ∧
    (VecFits st.2.1.entries.val.length entryBytes ∧ VecFits st.2.1.slots.val.length slotBytes) ∧
    (VecFits st.2.2.1.val.length chunkBytes ∧ ChunksFit st.2.2.1.val placeBytes) ∧
    VecFits st.2.2.2.1.val.length placeBytes ∧
    (VecFits st.2.2.2.2.1.entries.val.length keyEntryBytes ∧
      VecFits st.2.2.2.2.1.slots.val.length slotBytes)

/-- Every state of the loop of `run_total` over the queue fits in bytes, for an answer of reference
of the plan within `longest`, at most `2^32` roots and a start heap of at most `2^40 + 2^32 + 1`
cells. -/
theorem placedInv_bytes {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {psR : List Place}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      alloc.vec.Vec eval.outcome.Place × eval.table.KeyTable × Usize}
    (hdet : Determinism c) (hR : c.Representable) (hS : Setup c c.ann L) (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEl : E.length ≤ longest) (hpsR : psR.length ≤ 2 ^ 32)
    (h0 : heap0.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1)
    (h : PlacedInv ctx c L E heap0 psR st) : PlacedFits st := by
  have hq := placedInv_queue_bytes hE hEl hpsR h
  have hp := placedInv_processed_bytes hE hEl h
  have hk := Lemma.Bytes.placedInv_kept_bytes hdet hE (Lemma.Bytes.readsLen_of_plan hR hS hE hall) h
  obtain ⟨-, es, qL, pL, eL, -, hcells, heL, heLE, -, henv, -, hsub, -, -, -, hpnd, -, hpE, -⟩ := h
  simp only [RunRates.native] at hcells
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  have hes := entries_le hE hA hsub
  have heLl : eL.length ≤ E.length := places_le hE heL heLE
  have hpl_le : pL.length ≤ E.length := by
    refine places_le hE hpnd (fun π hπ => ?_)
    obtain ⟨e, he, hep⟩ := (hpE π hπ).1
    obtain ⟨e', he', hp'⟩ := hsub e he
    exact ⟨e', he', hp'.trans hep⟩
  have hSes := supSum_le_of_ref hA hsub (supSum_le hS hR hE hall)
  have hm : pL.length * (2 * E.length) ≤ 2 * (E.length * E.length) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hpl_le)
  refine ⟨heapBytes_of_cells henv.2.1.2.2.1 henv.2.2.2.2.2.2.2.2.1
    (vecFits_of_machine hEl hes (by omega)), memoBytes_env henv (by omega), ⟨hq.2, hk⟩, hq.1, hp⟩

/-! ## The heap inside a call of `placed_from`

A heap of a run of `total` within an answer `es` of places of the answer of reference has at most
the cells of `CallCells`: those of the start heap of the machine (`2^40 + 2^32 + 1`), those of the
entries made (`(2^29 + 2^27 + 2^22 + 28) * es.length + supSum c es`), and `a` times the entries of
the answer of reference, beside `2 * E.length * E.length` for the places that the values give. At
the start of each call of `placed_from` the heap has at most `CallCells` with `a = 3`
(`placedInv_callCells`); each loop of the call adds at most a few times `E.length` cells, and any
`a` up to `128` fits in bytes (`callCells_fits`). -/

/-- The cells of a heap in a run of `total` within the answer `es`. -/
def CallCells (c : Ctx) (E es : List Entry) (a n : Nat) : Prop :=
  n ≤ 2 ^ 40 + 2 ^ 32 + 1 + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length + supSum c es +
    a * E.length + 2 * (E.length * E.length)

/-- Cells within `CallCells` for entries within the answer of reference fit at the bytes of a
`KeyedIndex`, for `a` up to `128`. -/
theorem callCells_fits {x S a n E : Nat} (hE : E ≤ longest) (hx : x ≤ E) (hS : S ≤ 2 ^ 40)
    (ha : a ≤ 128)
    (h : n ≤ 2 ^ 40 + 2 ^ 32 + 1 + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * x + S + a * E +
      2 * (E * E)) :
    VecFits n keyedIndexBytes := by
  have hK : (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * x ≤ (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * longest :=
    Nat.mul_le_mul_left _ (hx.trans hE)
  have haE : a * E ≤ 128 * longest := Nat.mul_le_mul ha hE
  have hEE : E * E ≤ longest * longest := Nat.mul_le_mul hE hE
  unfold longest at hK haE hEE
  unfold VecFits keyedIndexBytes isizeMax
  omega

/-- A well-formed heap with small cells within `CallCells` of an answer of places of the answer of
reference fits in bytes. -/
theorem heapBytes_of_callCells {nodes : List ir.program.Node} {heap : eval.heap.Heap} {c : Ctx}
    {E es : List Entry} {a : Nat} (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (hE : IsAnswer c E) (hEl : E.length ≤ longest) (hSupE : supSum c E ≤ 2 ^ 40)
    (hA : IsAnswer c es) (hsub : ∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) (ha : a ≤ 128)
    (h : CallCells c E es a heap.cells.val.length) : HeapBytes heap :=
  heapBytes_of_cells hw hcs
    (callCells_fits hEl (entries_le hE hA hsub) (supSum_le_of_ref hA hsub hSupE) ha h)

/-- At every state of the loop of `run_total` over the queue, where `placed_from` is called, the
heap has at most `CallCells` with `a = 3` cells: the places of the bodies of list operators are
places of the answer of reference, and so are the processed places. -/
theorem placedInv_callCells {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {psR : List Place}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      alloc.vec.Vec eval.outcome.Place × eval.table.KeyTable × Usize}
    (hE : IsAnswer c E) (h0 : heap0.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1)
    (h : PlacedInv ctx c L E heap0 psR st) :
    ∃ es, AnswerEnv ctx st.1 c L st.2.1 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
      CallCells c E es 3 st.1.cells.val.length := by
  obtain ⟨-, es, qL, pL, eL, -, hcells, heL, heLE, -, henv, -, hsub, -, -, -, hpnd, -, hpE, -⟩ := h
  simp only [RunRates.native] at hcells
  have heLl : eL.length ≤ E.length := places_le hE heL heLE
  have hpl_le : pL.length ≤ E.length := by
    refine places_le hE hpnd (fun π hπ => ?_)
    obtain ⟨e, he, hep⟩ := (hpE π hπ).1
    obtain ⟨e', he', hp'⟩ := hsub e he
    exact ⟨e', he', hp'.trans hep⟩
  have hm : pL.length * (2 * E.length) ≤ 2 * (E.length * E.length) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hpl_le)
  refine ⟨es, henv, hsub, ?_⟩
  unfold CallCells
  omega

/-! ## The runs of `run_place_keeping` -/

/-- The places of a list of places of the answer of reference at increasing indices are distinct. -/
theorem onRef_nodup {E : List Entry} (hn : (E.map (·.place)).Nodup) {ps : List Place}
    {is : List Nat} (h : OnRef E ps is) (hinc : is.Pairwise (· < ·)) : ps.Nodup := by
  unfold OnRef at h
  induction h with
  | nil => exact List.nodup_nil
  | @cons a i ps is hab hr ih =>
    rw [List.pairwise_cons] at hinc
    refine List.nodup_cons.mpr ⟨fun ha => ?_, ih hinc.2⟩
    obtain ⟨j, hj, hbj⟩ := Lemma.Bytes.forall₂_mem_left hr ha
    obtain ⟨e1, he1, hp1⟩ := hab
    obtain ⟨e2, he2, hp2⟩ := hbj
    exact places_ne hn he1 he2 (Nat.ne_of_lt (hinc.1 j hj)) (hp1.trans hp2.symm)

/-- The entries and the places on the stack of a run of the machine are distinct places of the
answer of reference: at most its entries together. -/
theorem abs_len_le {c : Ctx} {E es0 es : List Entry} {π0 : Place} {ps : List Place}
    {is : List Nat} (hE : IsAnswer c E) (h : Abs c E es0 es π0 ps is) :
    es.length + ps.length ≤ E.length := by
  have hnd : (es.map (·.place) ++ ps).Nodup := by
    refine List.nodup_append.mpr ⟨h.ans.1, onRef_nodup hE.1 h.onref h.inc, ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have h1 := Memo.ofEntries_of_mem h.ans.1 he
    rw [h.nostack _ hy] at h1
    cases h1
  have hsubE : ∀ π ∈ es.map (·.place) ++ ps, ∃ e ∈ E, e.place = π := by
    intro π hπ
    rcases List.mem_append.mp hπ with hπ | hπ
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hπ
      exact h.sub e he
    · obtain ⟨i, -, e, hi, hp⟩ := Lemma.Bytes.forall₂_mem_left h.onref hπ
      exact ⟨e, List.mem_of_getElem? hi, hp⟩
  have hl := nodup_places_length_le hnd hsubE
  simpa using hl

/-- Every vector of a state of the loop of `run_place_keeping` fits in bytes: the heap, the entries
and slots of the memo, the reads kept (when it keeps them) and the stack. -/
def RunFits (keep : Bool)
    (st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      eval.stacks.PlaceStack) : Prop :=
  HeapBytes st.1 ∧
    (VecFits st.2.1.entries.val.length entryBytes ∧ VecFits st.2.1.slots.val.length slotBytes) ∧
    (keep = true → VecFits st.2.2.1.val.length chunkBytes ∧ ChunksFit st.2.2.1.val placeBytes) ∧
    VecFits st.2.2.2.items.val.length pendingBytes

/-- Finished entries and pending places occupy disjoint positions of the same
reference answer. Previously paid entries and supplied keys keep their credit. -/
theorem RunInv.heap_le {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {es0 : List Entry} {π0 : Place} {keep : Bool}
    {kept0 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      eval.stacks.PlaceStack}
    {rates : RunRates} (h : RunInv ctx c L E heap0 es0 π0 keep kept0 st rates)
    (hE : IsAnswer c E) (push : rates.push ≤ rates.entry)
    (values : supSum c E ≤ rates.supplied) :
    st.1.cells.val.length + rates.entry * es0.length + supSum c es0 ≤
      heap0.cells.val.length + rates.entry * E.length + rates.supplied := by
  obtain ⟨es, ps, is, -, growth, -, state, -⟩ := h
  have before : es0.length ≤ es.length := by
    obtain ⟨new, eq⟩ := state.ext
    rw [eq]
    simp
  have expanded := supSum_ext (c := c) state.ext
  have total := supSum_le_of_ref state.ans state.sub values
  have entry := Nat.mul_le_mul_left rates.entry (abs_len_le hE state)
  rw [Nat.mul_add] at entry
  have pushed := Nat.mul_le_mul_right ps.length push
  have paid : rates.entry * (es.length - es0.length) + rates.entry * es0.length =
      rates.entry * es.length := by rw [← Nat.mul_add, Nat.sub_add_cancel before]
  omega

theorem RunInv.heap_fits {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {es0 : List Entry} {π0 : Place} {keep : Bool}
    {kept0 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      eval.stacks.PlaceStack}
    {rates : RunRates} (h : RunInv ctx c L E heap0 es0 π0 keep kept0 st rates)
    (hE : IsAnswer c E) (push : rates.push ≤ rates.entry)
    (values : supSum c E ≤ rates.supplied) {w : Lemma.Bytes.AddressWidth} {bytes : Nat}
    (size : bytes < 2 ^ (w.bits - 4))
    (room : (heap0.cells.val.length + rates.entry * E.length + rates.supplied -
      (rates.entry * es0.length + supSum c es0)) * bytes ≤ w.roomLimit) :
    w.fits st.1.cells.val.length bytes := by
  have := h.heap_le hE push values
  exact Lemma.Bytes.AddressWidth.fits_of_room
    ((Nat.mul_le_mul_right bytes (by omega)).trans room) size

/-- Every state of the loop of `run_place_keeping` fits in bytes, when it starts from a heap within
`CallCells` (`a` up to `64`) of the answer it starts from: the cells that the places on the stack
have taken for their needs are at most those of entries of the answer of reference that are not
made yet (`abs_len_le`). -/
theorem runInv_bytes {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {es0 : List Entry} {π0 : Place} {keep : Bool}
    {kept0 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      eval.stacks.PlaceStack}
    (hdet : Determinism c) (hE : IsAnswer c E)
    (hR : ∀ e ∈ E, e.reads.length ≤ Lemma.Bytes.readsCap)
    (hEl : E.length ≤ longest) (hSupE : supSum c E ≤ 2 ^ 40) {a : Nat} (ha : a ≤ 64)
    (h0 : CallCells c E es0 a heap0.cells.val.length)
    (h : RunInv ctx c L E heap0 es0 π0 keep kept0 st) : RunFits keep st := by
  have hst := runInv_stack_bytes h hEl
  have peak := h.heap_le hE (by decide) hSupE
  simp only [RunRates.native] at peak
  obtain ⟨es, ps, is, -, -, henv, hA, -, hkept⟩ := h
  have hes := entries_le hE hA.ans hA.sub
  have hfits : VecFits st.1.cells.val.length keyedIndexBytes := by
    refine callCells_fits (x := E.length) (a := a) hEl le_rfl (le_refl (2 ^ 40)) (by omega) ?_
    unfold CallCells at h0
    omega
  refine ⟨heapBytes_of_cells henv.2.1.2.2.1 henv.2.2.2.2.2.2.2.2.1 hfits,
    memoBytes_env henv (by omega), fun hk => ?_, hst⟩
  have hkr := hkept.1 hk
  refine ⟨?_, fun w hw => ?_⟩
  · rw [hkr.length_eq]
    unfold longest at hEl
    unfold VecFits chunkBytes isizeMax
    omega
  · obtain ⟨e, he, hrep⟩ := Lemma.Bytes.forall₂_mem_left hkr hw
    obtain ⟨e', he', hp⟩ := hA.sub e he
    have hr := (hdet es E hA.ans hE e he e' he' hp.symm).2
    rw [hrep.length_eq, hr]
    exact Lemma.Bytes.readsCap_fits (hR e' he')

/-! ## The loops of `placed_from` that add cells

`add_element_places_loop` adds at most three cells for each element of the list, which has at most
`E.length` elements (`elementLoop_total_len`); the loops over the instances, tables and rows of
units add at most one cell for each place they add, at most `E.length`. -/

section HeapInTotal

variable {c : Ctx} {E es : List Entry} {π0 : Place} {ps0 : List Place}
  (hdet : Determinism c) (hE : IsAnswer c E) (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
  (hEl : E.length ≤ longest) (hSupE : supSum c E ≤ 2 ^ 40) (hat : PlacedAt c E es π0)
  (hps0 : ∀ π ∈ ps0, PlacedStep c es π0 π)

include hdet hE hEP hEl hSupE hat hps0

/-- In a run of `total`, every state of the loop over the elements of the list of the list operator
of `π0` (`add_element_places_loop`), from a heap within `CallCells`, has a heap that fits in bytes,
within `CallCells` with three more. -/
theorem elementLoop_total_heap {heap : eval.heap.Heap} {l B : Expr} {v : Value}
    {ts : List Thunk} (hb : π0.expr.bodyOp? = some (l, B))
    (hv : Memo.ofEntries es ⟨π0.frame, l⟩ = some (.val v)) (hts : v.asList? = some ts)
    {nodes : List ir.program.Node} {a : Nat} (ha : a ≤ 64)
    (h0 : CallCells c E es a heap.cells.val.length) (hcs : CellsSmall heap)
    {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : ElemInv nodes heap π0.frame π0.expr B ts ps0 q) :
    HeapBytes q.1 ∧ CallCells c E es (a + 3) q.1.cells.val.length := by
  have hts' := elementLoop_total_len hdet hE hEP hat hps0 hb hv hts
  obtain ⟨hk, ⟨-, hw, hlen, hcsf⟩, -⟩ := hq
  have hc : CallCells c E es (a + 3) q.1.cells.val.length := by
    unfold CallCells at h0 ⊢
    have hm := Nat.add_mul a 3 E.length
    omega
  exact ⟨heapBytes_of_callCells hw (hcsf hcs) hE hEl hSupE hat.1 hat.2.1 (by omega) hc, hc⟩

/-- In a run of `total`, every state of the loop over the instances inside the value of `π0`
(`add_value_places_loop1`), from a heap within `CallCells`, has a heap that fits in bytes, within
`CallCells` with one more. -/
theorem instancesLoop_total_heap {ctx : eval.context.Ctx} {heap0 : eval.heap.Heap}
    {x : Usize} {w : Value} {scan : eval.machine.Scan} (hw : Memo.ofEntries es π0 = some (.val w))
    (hx : ValueRep ctx.program.exprs.nodes.val heap0 x.val w)
    (himemI : ∀ j, j ∈ scan.instances.val ↔ ∃ y, ReadyReach heap0 x y ∧ j ∈ heldInstsOf heap0 y)
    {a : Nat} (ha : a ≤ 64) (h0 : CallCells c E es a heap0.cells.val.length)
    {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : InstancesInv ctx heap0 c.prog scan ps0 q) :
    HeapBytes q.1 ∧ CallCells c E es (a + 1) q.1.cells.val.length := by
  have hP := instancesLoop_total_places hdet hE hEP hat hps0 hw hx himemI
  obtain ⟨-, -, hwq, hcsq, psk, -, hnd, hmem, hlen⟩ := hq
  have hpl : psk.length ≤ E.length := nodup_places_length_le hnd (fun π hπ => hP π
    (((hmem π).mp hπ).imp id fun ⟨y, hy, hs⟩ => ⟨y, List.mem_of_mem_take hy, hs⟩))
  have hc : CallCells c E es (a + 1) q.1.cells.val.length := by
    unfold CallCells at h0 ⊢
    have hm := Nat.add_mul a 1 E.length
    omega
  exact ⟨heapBytes_of_callCells hwq hcsq hE hEl hSupE hat.1 hat.2.1 (by omega) hc, hc⟩

/-- In a run of `total`, every state of the loop over the tables of units of the definition of an
instance inside the value of `π0` (`add_size_places_loop0`), from a heap within `CallCells`, has a
heap that fits in bytes, within `CallCells` with one more. -/
theorem tablesLoop_total_heap {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {inst : Usize}
    {w : Value} {J : Instance} {D : Definition} (hw : Memo.ofEntries es π0 = some (.val w))
    (hJ : Inside w (.inst J)) (hD : c.prog.definitions[J.definition]? = some D)
    {a : Nat} (ha : a ≤ 64) (h0 : CallCells c E es a heap.cells.val.length)
    {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : TablesInv ctx heap inst J D ps0 q) :
    HeapBytes q.1 ∧ CallCells c E es (a + 1) q.1.cells.val.length := by
  have hP := tablesLoop_total_places hdet hE hEP hat hps0 hw hJ hD
  obtain ⟨-, -, hwq, hcsq, -, psk, -, hnd, hmem, hlen⟩ := hq
  have hpl : psk.length ≤ E.length := nodup_places_length_le hnd (fun π hπ => hP π
    (((hmem π).mp hπ).imp id fun hr => by
      simp only [sizePlacesS, List.mem_flatMap] at hr ⊢
      obtain ⟨T, hT, hr⟩ := hr
      exact ⟨T, List.mem_of_mem_take hT, hr⟩))
  have hc : CallCells c E es (a + 1) q.1.cells.val.length := by
    unfold CallCells at h0 ⊢
    have hm := Nat.add_mul a 1 E.length
    omega
  exact ⟨heapBytes_of_callCells hwq hcsq hE hEl hSupE hat.1 hat.2.1 (by omega) hc, hc⟩

/-- In a run of `total`, every state of the loop over the rows of a table of units of the definition
of an instance inside the value of `π0` (`add_size_places_loop0_loop0`), from a heap within
`CallCells`, has a heap that fits in bytes, within `CallCells` with one more. -/
theorem rowsLoop_total_heap {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {inst : Usize}
    {w : Value} {J : Instance} {D : Definition} {T : Table}
    (hw : Memo.ofEntries es π0 = some (.val w)) (hJ : Inside w (.inst J))
    (hD : c.prog.definitions[J.definition]? = some D) (hT : T ∈ D.tables)
    {a : Nat} (ha : a ≤ 64) (h0 : CallCells c E es a heap.cells.val.length)
    {q : eval.heap.Heap × eval.machine.PlaceSet × Usize}
    (hq : RowsInv ctx heap inst J T ps0 q) :
    HeapBytes q.1 ∧ CallCells c E es (a + 1) q.1.cells.val.length := by
  have hP := rowsLoop_total_places hdet hE hEP hat hps0 hw hJ hD hT
  obtain ⟨-, -, hwq, hcsq, -, psk, -, hnd, hmem, hlen⟩ := hq
  have hpl : psk.length ≤ E.length := nodup_places_length_le hnd (fun π hπ => hP π
    (((hmem π).mp hπ).imp id fun hr => by
      unfold rowPlacesS at hr ⊢
      obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
      exact List.mem_map.mpr ⟨r, List.mem_of_mem_take hr', rfl⟩))
  have hc : CallCells c E es (a + 1) q.1.cells.val.length := by
    unfold CallCells at h0 ⊢
    have hm := Nat.add_mul a 1 E.length
    omega
  exact ⟨heapBytes_of_callCells hwq hcsq hE hEl hSupE hat.1 hat.2.1 (by omega) hc, hc⟩

end HeapInTotal

/-! ## The queue -/

/-- The invariant of the loops that copy the roots on the queue (`run_total_loop0`). -/
abbrev RootsInv (roots : alloc.vec.Vec eval.outcome.Place)
    (q : alloc.vec.Vec eval.outcome.Place × Usize) : Prop :=
  q.2.val ≤ roots.val.length ∧ q.1.val = roots.val.take q.2.val

/-- The invariant of the loops that push the places found on the queue (`run_loop1_loop0`,
`run_total_loop1_loop0`). -/
abbrev PushInv (queue found : alloc.vec.Vec eval.outcome.Place) (k : Usize)
    (q : alloc.vec.Vec eval.outcome.Place × Usize) : Prop :=
  q.2.val ≤ found.val.length ∧ q.1.val.length + (found.val.length - q.2.val) ≤ Usize.max ∧
    q.1.val ++ found.val.drop q.2.val = queue.val ++ found.val.drop k.val

/-- Every state of the copy of at most `2^32` roots on the queue fits in bytes. -/
theorem rootsInv_bytes {roots : alloc.vec.Vec eval.outcome.Place}
    {q : alloc.vec.Vec eval.outcome.Place × Usize} (hr : roots.val.length ≤ 2 ^ 32)
    (hq : RootsInv roots q) : VecFits q.1.val.length placeBytes := by
  have hl : q.1.val.length ≤ roots.val.length := by
    rw [hq.2, List.length_take]; omega
  unfold VecFits placeBytes isizeMax
  omega

/-- A queue that the places found are pushed on has at most its places and those found. -/
theorem pushInv_len {queue found : alloc.vec.Vec eval.outcome.Place} {k : Usize}
    {q : alloc.vec.Vec eval.outcome.Place × Usize} (h : PushInv queue found k q) :
    q.1.val.length ≤ queue.val.length + found.val.length := by
  obtain ⟨hj, -, he⟩ := h
  have := congrArg List.length he
  simp only [List.length_append, List.length_drop] at this
  omega

/-- Every state of the loop that pushes on the queue of a state of `run_total` the places that
`placed_from` gives, at most the entries of the answer of reference, fits in bytes. -/
theorem placedInv_push_bytes {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {psR : List Place}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      alloc.vec.Vec eval.outcome.Place × eval.table.KeyTable × Usize}
    (hE : IsAnswer c E) (hEl : E.length ≤ longest) (hpsR : psR.length ≤ 2 ^ 32)
    (h : PlacedInv ctx c L E heap0 psR st) {found : alloc.vec.Vec eval.outcome.Place} {k : Usize}
    (hf : found.val.length ≤ E.length) {q : alloc.vec.Vec eval.outcome.Place × Usize}
    (hq : PushInv st.2.2.2.1 found k q) : VecFits q.1.val.length placeBytes := by
  have hl := pushInv_len hq
  obtain ⟨-, es, qL, pL, eL, -, -, -, -, -, -, -, hsub, -, -, -, hpnd, -, hpE, -, -, -, hqlen,
    -⟩ := h
  have hpl_le : pL.length ≤ E.length := by
    refine places_le hE hpnd (fun π hπ => ?_)
    obtain ⟨e, he, hep⟩ := (hpE π hπ).1
    obtain ⟨e', he', hp'⟩ := hsub e he
    exact ⟨e', he', hp'.trans hep⟩
  have hm : pL.length * E.length ≤ longest * longest :=
    Nat.mul_le_mul (le_trans hpl_le hEl) hEl
  unfold longest at hm hEl
  unfold VecFits placeBytes isizeMax
  omega

/-! ## Every state of `eval` and `sweep`

`eval` and `sweep` run the machine from the roots (`run_loop0`), and `sweep` then from the swept
places, taken from a queue (`run_loop1`, `run_loop1_loop0`). Their heaps have at most the cells
of `CallCells` with `a = 0`: the start heap, those of the entries made and, for `sweep`, `E.length`
for each processed place. -/

/-- The invariant of the loop of `run` over the roots (`run_loop0`), as its spec writes it. -/
abbrev Loop0Inv (ctx : eval.context.Ctx) (c : Ctx) (L : Limits) (E : List Entry)
    (heap0 : eval.heap.Heap) (roots : Slice eval.outcome.Place) (psR : List Place)
    (q : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place × Usize) : Prop :=
  q.2.2.2.val ≤ roots.val.length ∧ ∃ es : List Entry, HeapExtends heap0 q.1 ∧
    q.1.cells.val.length ≤ heap0.cells.val.length + (2 ^ 29 + 2 ^ 27 + 2 ^ 22 + 28) * es.length +
      supSum c es ∧
    AnswerEnv ctx q.1 c L q.2.1 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
    (∀ j (π : Place), j < q.2.2.2.val → psR[j]? = some π → HasEntry es π) ∧
    Claimed c.RootPlace es ∧
    List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val q.1) q.2.2.1.val (psR.take q.2.2.2.val)

/-- Every state of the loop of `run` over the roots fits in bytes (the heap, the memo and the
queue), for at most `2^32` roots and a start heap of at most `2^40 + 2^32 + 1` cells; its heap is
within `CallCells` with `a = 0`, where it runs the machine. -/
theorem loop0Inv_bytes {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {roots : Slice eval.outcome.Place} {psR : List Place}
    {q : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place × Usize}
    (hE : IsAnswer c E) (hEl : E.length ≤ longest) (hSupE : supSum c E ≤ 2 ^ 40)
    (hpsR : psR.length ≤ 2 ^ 32) (h0 : heap0.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1)
    (h : Loop0Inv ctx c L E heap0 roots psR q) :
    HeapBytes q.1 ∧
      (VecFits q.2.1.entries.val.length entryBytes ∧ VecFits q.2.1.slots.val.length slotBytes) ∧
      VecFits q.2.2.1.val.length placeBytes ∧
      ∃ es, AnswerEnv ctx q.1 c L q.2.1 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
        CallCells c E es 0 q.1.cells.val.length := by
  obtain ⟨-, es, -, hgrow, henv, hsub, -, -, hq⟩ := h
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  have hes := entries_le hE hA hsub
  have hc : CallCells c E es 0 q.1.cells.val.length := by
    unfold CallCells
    omega
  have hql : q.2.2.1.val.length ≤ psR.length := by
    rw [hq.length_eq, List.length_take]; omega
  refine ⟨heapBytes_of_callCells henv.2.1.2.2.1 henv.2.2.2.2.2.2.2.2.1 hE hEl hSupE hA hsub
    (by omega) hc, memoBytes_env henv (by omega), ?_, es, henv, hsub, hc⟩
  unfold VecFits placeBytes isizeMax
  omega

/-- Every state of the loop of `run` over the queue of swept places fits in bytes (the heap, the
memo, the queue and the table of processed places), for at most `2^32` roots and a start heap of at
most `2^40 + 2^32 + 1` cells; its heap is within `CallCells` with `a = 0`, where it runs the
machine. -/
theorem loop1Inv_bytes {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {psR : List Place}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place ×
      eval.table.KeyTable × Usize}
    (hdet : Determinism c) (hE : IsAnswer c E)
    (hEL : ∀ π, Swept c (Memo.ofEntries E) π → HasEntry E π) (hEl : E.length ≤ longest)
    (hSupE : supSum c E ≤ 2 ^ 40) (hpsR : psR.length ≤ 2 ^ 32)
    (h0 : heap0.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1)
    (h : Loop1Inv ctx c L E heap0 psR st) :
    HeapBytes st.1 ∧
      (VecFits st.2.1.entries.val.length entryBytes ∧ VecFits st.2.1.slots.val.length slotBytes) ∧
      VecFits st.2.2.1.val.length placeBytes ∧
      (VecFits st.2.2.2.1.entries.val.length keyEntryBytes ∧
        VecFits st.2.2.2.1.slots.val.length slotBytes) ∧
      ∃ es, AnswerEnv ctx st.1 c L st.2.1 es ∧ (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
        CallCells c E es 0 st.1.cells.val.length := by
  have hq := loop1Inv_queue_bytes hdet hE hEL hEl hpsR h
  have hp := loop1Inv_processed_bytes hdet hE hEL hEl h
  obtain ⟨-, es, qL, pL, -, hgrow, henv, hsub, -, -, -, hpnd, hsw, hpE, -⟩ := h
  simp only [RunRates.native] at hgrow
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  have hes := entries_le hE hA hsub
  have hlesE := ofEntries_le_ref hdet hA hE hsub
  have hpl_le : pL.length ≤ E.length :=
    places_le hE hpnd (fun π hπ => hEL π (Swept.mono hlesE (hsw π (hpE π hπ).2)))
  have hm : pL.length * E.length ≤ E.length * E.length := Nat.mul_le_mul_right _ hpl_le
  have hc : CallCells c E es 0 st.1.cells.val.length := by
    unfold CallCells
    omega
  exact ⟨heapBytes_of_callCells henv.2.1.2.2.1 henv.2.2.2.2.2.2.2.2.1 hE hEl hSupE hA hsub
    (by omega) hc, memoBytes_env henv (by omega), hq, hp, es, henv, hsub, hc⟩

/-- Every state of the loop that pushes on the queue of a state of the loop of `run` over the swept
places the places that a swept place gives, at most the entries of the answer of reference, fits in
bytes. -/
theorem loop1Inv_push_bytes {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {E : List Entry}
    {heap0 : eval.heap.Heap} {psR : List Place}
    {st : eval.heap.Heap × eval.outcome.Memo × alloc.vec.Vec eval.outcome.Place ×
      eval.table.KeyTable × Usize}
    (hdet : Determinism c) (hE : IsAnswer c E)
    (hEL : ∀ π, Swept c (Memo.ofEntries E) π → HasEntry E π) (hEl : E.length ≤ longest)
    (hpsR : psR.length ≤ 2 ^ 32) (h : Loop1Inv ctx c L E heap0 psR st)
    {found : alloc.vec.Vec eval.outcome.Place} {k : Usize}
    (hf : found.val.length ≤ E.length) {q : alloc.vec.Vec eval.outcome.Place × Usize}
    (hq : PushInv st.2.2.1 found k q) : VecFits q.1.val.length placeBytes := by
  have hl := pushInv_len hq
  obtain ⟨-, es, qL, pL, -, -, henv, hsub, -, -, -, hpnd, hsw, hpE, -, -, -, hqlen, -⟩ := h
  have hA : IsAnswer c es := henv.2.2.2.2.2.2.1
  have hlesE := ofEntries_le_ref hdet hA hE hsub
  have hpl_le : pL.length ≤ E.length :=
    places_le hE hpnd (fun π hπ => hEL π (Swept.mono hlesE (hsw π (hpE π hπ).2)))
  have hm : pL.length * E.length ≤ longest * longest :=
    Nat.mul_le_mul (le_trans hpl_le hEl) hEl
  unfold longest at hm hEl
  unfold VecFits placeBytes isizeMax
  omega

end Lemma.Machine
