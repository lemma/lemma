module
public import Specification.Ir.StrictStorage
public import Proofs.Math.NaturalStorage
public import Proofs.Math.LimbCalls
public import Proofs.ExecutionMerge
public import Proofs.Paths.Bounds
public import Proofs.F1.DimStorage

/-! Storage for the strict operands and the three possible writes of a
stated cause. Row positions are bounded by the original frame chain.
Argument IDs can repeat, so their range uses the arity of the rule. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type}

structure StrictHost (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) extends JunctionHost host m live where
  row : Usize
  dimension : F1.DimensionHost host m live
  cache : PathsSpec.IntakeHost host m live
  pathSizes : PathsSpec.PathSizes cache
  known : Usize
  knownSize : known.val ≤ 96
  pathSlots : SlotsAt given.KnownPath host m live known
  found : Usize
  foundSize : found.val ≤ 96
  foundSlots : SlotsAt paths.Found host m live found
  argument : Usize
  arguments : Collector heap.Arg host m live heap.Heap.args cell word header argument 16
  magnitudes : Collector U32 host m live heap.Heap.words cell word header 4#usize 4
  rationalSize : Usize
  rationalBytes : rationalSize.val ≤ 64
  exponents : FreshHost I64 host m live 8#usize
  sizeValues : FreshHost math.rationals.Rational host m live rationalSize
  dimStride : Usize
  dimBytes : dimStride.val ≤ 16
  dimChunks : ∀ {s events} (h : heap.Heap) (count : Usize), live s events → Passed m events →
    ∃ a b, ChunkHost a b header dimStride host m live s events h.dims count
  idSlots : SlotsAt Usize host m live word
  expected : Usize
  expectedSize : expected.val ≤ 96
  typeSlots : SlotsAt ir.syntax.Ty host m live expected
  places : FreshHost outcome.Place host m live place
  results : FreshHost outcome.Outcome host m live value
  enclosing : SlotsAt heap.Enclosing host m live row
  subjects : Collector heap.Enclosing host m live heap.Heap.enclosings cell word header row 16

inductive StrictWrites (bound count : Nat) : List Event → Prop where
  | expected {writes} : ExpectedTypeWrites bound (count * 16) writes →
      StrictWrites bound count writes
  | magnitude {n writes} : n ≤ 2048 →
      Collection (bound + 2) n 4 writes → StrictWrites bound count writes
  | comparison {writes} : ComparisonWrites writes → StrictWrites bound count writes
  | operands {writes} : JunctionWrites bound count writes → StrictWrites bound count writes
  | fresh {stride} : stride ≤ 16 → StrictWrites bound count (freshEvents count stride)
  | row {stride k} {g : Growth} (small : stride ≤ 16) (few : k < bound) :
      StrictWrites bound count (g.push stride k)
  | store {n size writes} : n ≤ max (bound + 1) count → size ≤ 16 →
      Collection (bound + 2) n size writes → StrictWrites bound count writes
  | append {xs ys} : StrictWrites bound count xs → StrictWrites bound count ys →
      StrictWrites bound count (xs ++ ys)

theorem limb_layout {bits events limit} (record : LimbWrites limit events)
    (room : limit * 4 < 2 ^ (bits - 1)) : Addressable bits events := by
  induction record with
  | empty => simp [Addressable]
  | copy small =>
    unfold freshEvents
    split <;> simp [Addressable]
    omega
  | work shorter small =>
    exact limb_addressable shorter (by omega)
  | append _ _ left right => exact Addressable.append left right

theorem comparison_layout {bits events} (record : ComparisonWrites events)
    (room : 2048 * 4 < 2 ^ (bits - 1)) : Addressable bits events :=
  limb_layout record room

theorem ExpectedTypeWrites.layout {bits bound bytes events work}
    (record : ExpectedTypeWrites bound bytes events) (le : bound ≤ work)
    (payload : bytes < 2 ^ (bits - 1))
    (cells : (work + 3) * 96 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction record with
  | empty => simp [Addressable]
  | buffer size =>
    unfold freshEvents
    split <;> simp [Addressable,lt_of_le_of_lt size payload]
  | slot stride n =>
    exact Growth.push_layout _ (lt_of_le_of_lt
      (Nat.mul_le_mul (show _ + 1 ≤ work + 3 by omega) stride) cells)
  | append _ _ left right => exact Addressable.append left right

theorem StrictWrites.layout {bits bound count events work}
    (record : StrictWrites bound count events) (le : bound ≤ work)
    (reads : count * 16 < 2 ^ (bits - 1))
    (cells : (work + 3) * 96 < 2 ^ (bits - 1))
    (items : max 65536 work * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  induction record with
  | expected shape => exact shape.layout le reads cells
  | @magnitude n writes few collect =>
    apply collect.layout
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 3)) cells
    · have length : max 65536 n ≤ max 65536 work :=
        max_le (le_max_left _ _) ((few.trans (by decide : 2048 ≤ 65536)).trans (le_max_left _ _))
      exact lt_of_le_of_lt (Nat.mul_le_mul length (by decide : 4 ≤ 16)) items
  | comparison a => exact comparison_layout a (by omega)
  | operands a => exact a.layout le reads (by omega) (by omega)
  | fresh small =>
    have fits := lt_of_le_of_lt (Nat.mul_le_mul_left count small) reads
    unfold freshEvents
    split <;> simp [Addressable,fits]
  | row small few =>
    exact Growth.push_layout _ (lt_of_le_of_lt (Nat.mul_le_mul few small) (by omega))
  | @store n size writes few small collect =>
    apply collect.layout
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 3)) cells
    · apply lt_of_le_of_lt (Nat.mul_le_mul_left (max 65536 n) small)
      have h : max 65536 n ≤ max (max 65536 work) (max (bound + 1) count) :=
        max_le (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_trans few (le_max_right _ _))
      apply lt_of_le_of_lt (Nat.mul_le_mul_right _ h)
      generalize max 65536 work = cap at *
      omega
  | append _ _ left right => exact Addressable.append left right

end Lemma.Ir.Execution
