module
public import Proofs.Plan.InferenceRoom
public import Proofs.Plan.TypeRecord

@[expose] public section

open Aeneas.Std Lemma.Ir Lemma.Ir.Execution Lemma.Bytes

namespace Lemma.Link.PlanRoom

open HeapSpec plan.typing

variable {s : InferenceLayout} {t : TypeMemo} {nodes : Nat} {x : Usize}

private theorem new_row_layout (fits : s.Fits) {used slots : Nat}
    (room : 64 * (used + 1) ≤ Usize.max) :
    Addressable 64 (s.memo.record s.word.val s.entry.val s.row.val s.result.val
      used slots (grownSlots slots) none) := by
  have max : Usize.max < 2 ^ 64 := by
    rw [Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  have row := Nat.mul_le_mul_left (used + 1) fits.rowSize
  have entry := Nat.mul_le_mul_left (used + 1) fits.entrySize
  have slotsBound := grownSlots_le slots
  have width := Nat.mul_le_mul_left (grownSlots slots) fits.wordSize
  simp only [TypeGrowth.record,indexedEvents,Bool.false_eq_true, ↓reduceIte]
  refine Addressable.append (Addressable.append (Growth.push_layout _
    (InferenceLayout.buffer (by omega) fits.resultSize)) (Growth.push_layout _ (by omega)))
    (Addressable.append (Growth.push_layout _ (by omega)) ?_)
  split
  · unfold freshEvents
    split <;> simp [Addressable]; omega
  · simp [Addressable]

/-- A new index row is charged to a distinct expression. Additional
results in that row are charged to distinct scopes instead. -/
theorem record_layout (fits : s.Fits) (h : TypeRows t.index nodes t.rows.val.length)
    (room : 64 * nodes ≤ Usize.max) (inside : x.val < nodes)
    (count : ∀ v, memoAt t x.val = some v → v.val.length ≤ 2 * nodeLimit + 1) :
    Addressable 64 (recordEvents t x s.memo s.word s.entry s.row s.result) := by
  unfold recordEvents
  cases atX : keyGet t.index x.val 0 0 with
  | none =>
    have := h.room_of_missing x inside atX
    exact new_row_layout fits (by omega)
  | some i =>
    let v := t.rows.val[i]'(h.bounded _ _ atX)
    have hv : t.rows.val[i]? = some v := List.getElem?_eq_getElem (h.bounded _ _ atX)
    have := count v (by simp [memoAt,atX,hv])
    simp only [Option.bind_some,hv,Option.map_some,TypeGrowth.record]
    exact Growth.push_layout _ (InferenceLayout.buffer (by omega) fits.resultSize)

end Lemma.Link.PlanRoom
