module
public import Proofs.Bytes.Address
public import Proofs.Query.RoomCountS
public import Proofs.Room.QueryRequest
public import Proofs.Machine.ExplainBudget
public import Proofs.Bytes.MemoHigh
public import Specification.Link.Steps

/-! Address space for the request-local heap. The cell charge covers a total run,
its replay, retained accepting paths and a fresh dependency traversal. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir Lemma.Ir.Room Lemma.Link Lemma.Proofs

namespace Lemma.Bytes

theorem requestHeapCharge {P : Program} {A : Annotations} {N cells base : Nat}
    (admit : P.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit) :
    (base + Hq P A N cells) * bCell ≤ AddressWidth.w32.roomLimit := by
  exact (RoomCount.queryRoom_terms_for P A N cells base).1.trans admit

/-- Covers the four copies of the world measure needed for materialization and recall. -/
theorem requestWorldFits {P : Program} {A : Annotations} {N cells base : Nat}
    (admit : P.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit) :
    4 * RoomLedger.S P A N (base + Hq P A N cells) cells + 2 ≤ Usize.max := by
  have limit : AddressWidth.w32.roomLimit ≤ Usize.max := by
    simp only [AddressWidth.roomLimit, AddressWidth.bits]
    scalar_tac
  exact (RoomCount.load_within_room P A N (by decide) admit).trans limit

theorem requestHeapFits {P : Program} {A : Annotations} {N cells base : Nat}
    (admit : P.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit)
    {n : Nat} (used : n ≤ base + Hq P A N cells) :
    AddressWidth.w32.fits n bCell ∧ n + 3 * 2 ^ 30 + 64 ≤ Usize.max := by
  have room := (Nat.mul_le_mul_right bCell used).trans (requestHeapCharge admit)
  refine ⟨AddressWidth.fits_of_room room (by decide), ?_⟩
  have word : 4294967295 ≤ Usize.max := by scalar_tac
  simp only [AddressWidth.roomLimit, AddressWidth.bits, bCell] at room
  omega

private theorem chunkSlack {n b : Nat} (width : 4 ≤ b) (fit : AddressWidth.w32.fits n b) :
    (2 * n + 4) * 4 ≤ 2 ^ 31 - 1 :=
  (Nat.mul_le_mul_left _ width).trans fit

theorem requestHeapStepWithSlack {heap : eval.heap.Heap}
    (room : heap.cells.val.length + 3 * 2 ^ 30 + 64 ≤ Usize.max)
    (ids : ∀ c ∈ heap.ids.val, AddressWidth.w32.fits c.val.length idBytes)
    (rows : ∀ c ∈ heap.rows.val, AddressWidth.w32.fits c.val.length rowBytes)
    (dims : ∀ c ∈ heap.dims.val, AddressWidth.w32.fits c.val.length dimBytes) :
    HeapStepRoom heap :=
  Or.inr ⟨room, fun c h => chunkSlack (by decide) (ids c h),
    fun c h => chunkSlack (by decide) (rows c h), fun c h => chunkSlack (by decide) (dims c h)⟩

theorem requestHeapStepAt {heap : eval.heap.Heap}
    (used : heap.cells.val.length * bCell ≤ AddressWidth.w32.roomLimit)
    (ids : ∀ c ∈ heap.ids.val, AddressWidth.w32.fits c.val.length idBytes)
    (rows : ∀ c ∈ heap.rows.val, AddressWidth.w32.fits c.val.length rowBytes)
    (dims : ∀ c ∈ heap.dims.val, AddressWidth.w32.fits c.val.length dimBytes) :
    HeapStepRoom heap := by
  have word : 4294967295 ≤ Usize.max := by scalar_tac
  simp only [AddressWidth.roomLimit, AddressWidth.bits, bCell] at used
  exact requestHeapStepWithSlack (by omega) ids rows dims

theorem requestHeapStep {P : Program} {A : Annotations} {N cells base : Nat}
    (admit : P.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit)
    {heap : eval.heap.Heap} (used : heap.cells.val.length ≤ base + Hq P A N cells)
    (ids : ∀ c ∈ heap.ids.val, AddressWidth.w32.fits c.val.length idBytes)
    (rows : ∀ c ∈ heap.rows.val, AddressWidth.w32.fits c.val.length rowBytes)
    (dims : ∀ c ∈ heap.dims.val, AddressWidth.w32.fits c.val.length dimBytes) :
    HeapStepRoom heap :=
  requestHeapStepAt ((Nat.mul_le_mul_right _ used).trans (requestHeapCharge admit)) ids rows dims

open Lemma.Machine Lemma.Link.RoomQ Result WP

/-- A successful narrow admission cannot be the saturation sentinel. The heap allowance
includes the original execution, one explanation, saved key paths and a traversal. -/
theorem admittedRequestHeap {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {c : Ctx} {A : Annotations} {L : Limits} (inputs : BudgetInputs rp ra c.prog A)
    (setup : Setup c A L) {rows : Usize} (rowsEq : rows.val = L.rows)
    (rowsFit : rows.val < nameLimit) {initial cost : U64} {room : U128}
    (call : plan.query_room_for rp ra rows initial cost false = ok room)
    (admit : room.val ≤ AddressWidth.w32.roomLimit) :
    ∃ (D : Definition) (shape lists : Nat), c.prog.definitions[c.prog.root]? = some D ∧
      ShapesWithin c.prog A shape ∧ RootListsWithin c.prog A lists ∧
      ∀ total replay retained traversal : Nat,
        total ≤ initial.val + D.members.length + 1 + cost.val +
          ((RunRates.ofBounds (c.prog.bound A L.rows) lists shape cost.val).entry + 3) *
            c.prog.bound A L.rows + 2 * (c.prog.bound A L.rows * c.prog.bound A L.rows) →
        replay ≤ (16 + 4 * max (c.prog.bound A L.rows) lists + 2 * shape) *
          c.prog.bound A L.rows + cost.val →
        retained ≤ D.members.length * Hq c.prog A L.rows 0 →
        traversal ≤ Hq c.prog A L.rows cost.val →
        AddressWidth.w32.fits (total + replay + retained + traversal) bCell := by
  obtain ⟨result, equation, D, shape, lists, root, -, -, shapes, lengths, charged⟩ :=
    spec_imp_exists (query_room_for_spec inputs setup rows rowsEq rowsFit initial cost)
  rw [call] at equation
  obtain rfl := Result.ok_injective equation
  rw [charged] at admit
  have cap : AddressWidth.w32.roomLimit < planCap := by decide
  unfold cl at admit
  have fit := (min_le_iff.mp admit).resolve_right (Nat.not_le_of_lt cap)
  refine ⟨D, shape, lists, root, shapes, lengths, ?_⟩
  intro total replay retained traversal run explain paths walked
  exact (requestHeapFits fit (Nat.add_le_add (requestBaseWithin run explain paths) walked)).1

end Lemma.Bytes
