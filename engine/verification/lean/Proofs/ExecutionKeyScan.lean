module
public import Proofs.ExecutionKeyRead
public import Proofs.ExecutionUnitInclude
public import Proofs.ExecutionMap
public import Proofs.Steps.KeyedAppend

/-! A keyed scan charges temporary storage even when the element is
discarded. Repeated row IDs can reuse an instance cell. Reads and outcomes
are still appended once for each occurrence, including duplicates. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Link.Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {memo : outcome.Memo} {bound rows parts : Nat}

abbrev KeyScanCost (bound rows parts : Nat) :=
  KeyScanWrites rows parts (Collection bound 0 8) (JunctionWrites bound)

theorem KeyScanCost.layout {bits events}
    (record : KeyScanCost bound rows parts events)
    (fields : (parts + 1) * 16 < 2 ^ (bits - 1))
    (count : rows * 64 < 2 ^ (bits - 1))
    (room : (1 + rows * (parts + 1)) * 16 < 2 ^ (bits - 1))
    (cells : (bound + 1) * 96 < 2 ^ (bits - 1))
    (items : max 65536 bound * 8 < 2 ^ (bits - 1)) : Addressable bits events := by
  induction record with
  | empty => simp [Addressable]
  | element cost => exact KeyReadCost.layout cost fields cells (by omega)
  | list size => simp [freshEvents,Addressable]; omega
  | item size len => exact Growth.push_layout _ (lt_of_le_of_lt (Nat.mul_le_mul len size) count)
  | reads cost => exact cost.layout le_rfl room cells items
  | values cost => exact cost.layout le_rfl (by omega) cells items
  | row cost => exact cost.layout cells (by omega)
  | append _ _ left right => exact left.append right

structure KeyScanHost (host : storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) extends StrictHost host m live where
  itemStride : Usize
  itemSize : itemStride.val ≤ 64
  itemSlots : SlotsAt steps_lists.Item host m live itemStride

theorem SlotsAt.extend_row {T : Type} {stride : Usize} {row sizes dst : alloc.vec.Vec T}
    (b : SlotsAt T host m live stride) (small : stride.val ≤ 16)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (copy : core.marker.Copy T) (eq : dst.val = row.val ++ sizes.val)
    (len : dst.val.length ≤ parts) (bound : Nat) :
    let call := units.append_operands copy (plan.typing.Slot.Blanket T host) state row
      (alloc.vec.Vec.deref sizes)
    ∃ writes, JunctionWrites bound parts writes ∧ ∃ next,
      (call = ok (.Ok dst,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, call = ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  apply b.append_operands (i := 0#usize) small width here paid _ len bound
  simpa [deref_val] using eq

end Lemma.Ir.Execution
