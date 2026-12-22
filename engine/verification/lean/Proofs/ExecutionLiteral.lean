module
public import Specification.Ir.LiteralStorage
public import Proofs.ExecutionWords
public import Proofs.Steps.PureIntern

/-! An inline scalar needs no payload. Text and large numbers borrow their
source slices and reserve the complete destination on a miss. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {state : M}
    {prior : List Event} {h out : heap.Heap} {d : heap.Draft} {id : Usize}
    {length : Option Usize} {limit : Nat}

inductive Literal : heap.Draft → Option Usize → Nat → Prop where
  | boolean (b : Bool) : Literal (.Bool b) none 0
  | small (s) : Literal (.Num (.Small s)) none 2048
  | ratio (s) : Literal (.Amount (.Small s) .Ratio) none 2048
  | words {d count limit} : WordRange d count → count.val ≤ limit → Literal d (some count) limit

def literalCall (host : storage.Storage M) (state : M) (h : heap.Heap) (d : heap.Draft)
    (length : Option Usize) :=
  match length with
  | none => h.try_bare host d state
  | some count => h.try_payload U32.Insts.Lemma_irEvalHeapPayload host d count state

noncomputable def literalPayload (a b : Nat) (header stride : Usize)
    (h : heap.Heap) (length : Option Usize) : List Event :=
  match length with
  | none => []
  | some count => rangeWrites a b header stride h.words count

structure LiteralBuffers (host : storage.Storage M) (m : Machine) (state : M)
    (prior : List Event) (h : heap.Heap) (d : heap.Draft) (length : Option Usize) where
  live : M → List Event → Prop
  here : live state prior
  growth : Growth
  capacity : Nat
  headers : Nat
  tail : Nat
  cell : Usize
  word : Usize
  header : Usize
  stride : Usize
  cellSize : cell.val ≤ 96
  wordSize : word.val ≤ 8
  headerSize : header.val ≤ 24
  strideSize : stride.val ≤ 4
  chunk : h.find d = ok none → ∀ count, length = some count →
    ChunkHost headers tail header stride host m live state prior h.words count
  physical : CellRoom capacity growth cell word host m live state prior h d
    (literalPayload headers tail header stride h length)

noncomputable def LiteralBuffers.events (b : LiteralBuffers host m state prior h d length) :=
  bareEvents b.capacity (literalPayload b.headers b.tail b.header b.stride h length)
    b.growth b.cell b.word h d

theorem literal_layout {bits : Nat} (b : LiteralBuffers host m state prior h d length)
    (shape : Literal d length limit) (few : ChunksFew h)
    (cells : (h.cells.val.length + 1) * 96 < 2 ^ (bits - 1))
    (words : max 65536 limit * 4 < 2 ^ (bits - 1)) :
    Addressable bits b.events := by
  have simple := bare_layout (capacity := b.capacity) (draft := d) (g := b.growth)
    cells b.cellSize b.wordSize
  unfold LiteralBuffers.events bareEvents cellStorage
  unfold bareEvents cellStorage at simple
  split
  · simp [Addressable]
  next miss =>
    rw [ite_eq_right miss,List.nil_append] at simple
    refine Addressable.append ?_ simple
    cases shape with
    | boolean | small | ratio => simp [literalPayload,Addressable]
    | words range bound =>
      apply range_layout
      · have := Nat.mul_le_mul (Nat.add_le_add_right few.2.1 1) b.headerSize
        omega
      · exact lt_of_le_of_lt (Nat.mul_le_mul (max_le_max_left _ bound) b.strideSize) words

theorem literal_same (b : LiteralBuffers host m state prior h d length)
    (shape : Literal d length limit) (width : m.bits = Usize.numBits) (paid : Passed m prior)
    (room : h.words.val.length < Usize.max) (ordinary : h.intern d = ok (id,out)) :
    ∃ next, (literalCall host state h d length = ok (.Ok id,out,next) ∧
        b.live next (prior ++ b.events) ∧ Passed m (prior ++ b.events)) ∨
      ∃ reason, literalCall host state h d length = ok (.Err reason,h,next) ∧
        GrowthStop m (prior ++ b.events) reason := by
  cases shape with
  | words range bound =>
    exact words_same range width b.here paid room ordinary (fun miss => b.chunk miss _ rfl)
      b.physical
  | boolean | small | ratio =>
    have cells := b.physical.cells
    have slots := b.physical.slots
    simp only [literalPayload,List.append_nil] at cells slots
    exact bare_same (g := b.growth) (cell := b.cell) (word := b.word) (capacity := b.capacity)
      width b.here paid (d := _) (by trivial) ordinary slots (fun miss => cells miss state b.here)

end Lemma.Ir.Execution
