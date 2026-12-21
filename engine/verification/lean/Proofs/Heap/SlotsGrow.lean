module
public import Proofs.CommonRust
public import Specification.Ir.Address
public import Specification.Link.Functions

/-! The slots of an open-addressing index of the Rust (`Heap::intern`, `Memo::push`,
`KeyTable::insert`): an index starts with 16 slots, and the add of an entry first doubles them
(`grow`) when the entries would then fill more than half of them (`SlotsAdd`). An index built by
adds alone has between twice and four times as many slots as entries, and at least 16 (`Doubled`):
`2 * n ≤ s ≤ max 16 (4 * n)`. The upper bound holds after any add whatever the slots were before,
within `max s (4 * (n + 1))` (`SlotsAdd.le_max`), so an index whose entries are few fits in bytes
(`vecFits_slots`). -/

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Bytes

open Lemma.Link

/-- The slots that `grow` makes from `s` slots: twice as many, or all that a `usize` counts. -/
def grownSlots (s : Nat) : Nat := if s ≤ Usize.max / 2 then 2 * s else Usize.max

/-- One add of an entry to an index of `n` entries in `s` slots gives `s'` slots: they are kept
when the `n + 1` entries fill at most half of them, and grown otherwise. -/
def SlotsAdd (n s s' : Nat) : Prop :=
  (n + 1 ≤ s / 2 ∧ s' = s) ∨ (s / 2 < n + 1 ∧ s' = grownSlots s)

/-- An index of `n` entries in `s` slots that only adds have built from 16 slots: the entries
fill at most half of the slots, and the slots are at most 16 or four times the entries. -/
def Doubled (n s : Nat) : Prop := 2 * n ≤ s ∧ s ≤ max 16 (4 * n)

theorem grownSlots_le (s : Nat) : grownSlots s ≤ 2 * s := by
  unfold grownSlots
  split <;> omega

theorem grownSlots_of_le {s : Nat} (h : s ≤ Usize.max / 2) : grownSlots s = 2 * s := by
  unfold grownSlots
  simp [h]

open Aeneas.Std.Result Aeneas.Std.WP Lemma.Proofs in
theorem grown_count_spec (n : Usize) :
    eval.storage.grown_count n ⦃ size => size.val = grownSlots n.val ⦄ := by
  unfold eval.storage.grown_count
  obtain ⟨half, hhalf, hhv⟩ := UScalar.div_spec core.num.Usize.MAX (y := 2#usize) (by simp)
  rw [hhalf, bind_ok]
  have hhv' : half.val = Usize.max / 2 := by rw [hhv]; simp [core.num.Usize.MAX]
  obtain ⟨size, hsize, hsv⟩ : ∃ size : Usize,
      (if n ≤ half then n * 2#usize
        else ok core.num.Usize.MAX) = ok size ∧ size.val = grownSlots n.val := by
    split
    · rename_i hle
      have hle' : n.val ≤ Usize.max / 2 := by
        have : n.val ≤ half.val := hle
        omega
      obtain ⟨z, hz, hv⟩ := spec_imp_exists (UScalar.mul_spec (x := n)
        (y := 2#usize) (by scalar_tac))
      refine ⟨z, hz, ?_⟩
      rw [grownSlots_of_le hle']
      simp at hv
      omega
    · rename_i hle
      have hle' : ¬ n.val ≤ Usize.max / 2 := by
        intro h
        apply hle
        show n.val ≤ half.val
        omega
      refine ⟨_, rfl, ?_⟩
      unfold grownSlots
      simp [hle', core.num.Usize.MAX]
  rw [hsize, spec_ok]
  exact hsv

/-- After an add the slots are at most those before or four times the entries. -/
theorem SlotsAdd.le_max {n s s' : Nat} (h : SlotsAdd n s s') : s' ≤ max s (4 * (n + 1)) := by
  rcases h with ⟨-, rfl⟩ | ⟨hlt, rfl⟩
  · omega
  · have := grownSlots_le s
    omega

/-- The upper bound of `Doubled` is kept by every add. -/
theorem SlotsAdd.up {n s s' : Nat} (hs : s ≤ max 16 (4 * n)) (h : SlotsAdd n s s') :
    s' ≤ max 16 (4 * (n + 1)) := by
  have := h.le_max
  omega

/-- An index of an empty table with 16 slots (`Memo::new`, `KeyTable::new`, the index of
`Heap::new`). -/
theorem doubled_new : Doubled 0 16 := by
  unfold Doubled
  omega

/-- An add keeps `Doubled` while twice the entries are at most half of what a `usize` counts. -/
theorem Doubled.add {n s s' : Nat} (hd : Doubled n s) (hpos : 0 < s) (h : SlotsAdd n s s')
    (hn : 2 * n + 1 ≤ Usize.max / 2) : Doubled (n + 1) s' := by
  unfold Doubled at *
  rcases h with ⟨hle, rfl⟩ | ⟨hlt, rfl⟩
  · omega
  · have hs : s ≤ Usize.max / 2 := by omega
    rw [grownSlots_of_le hs]
    omega

end Lemma.Bytes
