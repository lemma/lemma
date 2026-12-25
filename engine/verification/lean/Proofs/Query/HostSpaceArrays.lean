module
public import Proofs.Query.HostSpaceMachine

@[expose] public section

open Aeneas Aeneas.Std Lemma.Link Lemma.Proofs

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Size
open Lemma.Machine (maxOf le_maxOf)

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {b : DependencyMachine host m live} {a : DependencyAbi} {bound width : Nat}

/-- The largest element stored by the shared dependency traversal.
    Small fixed-size buffers use the evaluator's 96-byte allowance. -/
def DependencyAbi.strides (a : DependencyAbi) : List Nat :=
  [96,a.record.val,a.row.val,a.reach.val,a.pair.val,a.way.val,a.rep.val,a.dense.val,a.key.val,a.candidate.val,a.link.val]

structure ArraySpace (m : Machine) (bound width : Nat) : Prop where
  bits : m.bits = Usize.numBits
  base : 96 ≤ width
  bytes : (bound + 4) * width < 2 ^ (m.bits - 1)

namespace ArraySpace

theorem fit (r : ArraySpace m bound width) {n k : Nat} (count : n ≤ bound + 4)
    (size : k ≤ width) : n * k < 2 ^ (m.bits - 1) :=
  lt_of_le_of_lt (Nat.mul_le_mul count size) r.bytes

theorem cells (r : ArraySpace m bound width) : (bound + 4) * 96 < 2 ^ (m.bits - 1) :=
  r.fit le_rfl r.base

theorem one (r : ArraySpace m bound width) {k : Nat} (size : k ≤ width) :
    k < 2 ^ (m.bits - 1) := by
  simpa using r.fit (n := 1) (by omega) size

theorem index (r : ArraySpace m bound width) :
    64 * bound < 2 ^ Usize.numBits ∧ bound + 8 ≤ Usize.max / 2 ∧ bound ≤ heapRoom ∧
      bound + 4 ≤ Usize.max := by
  have cap := r.cells
  rw [r.bits] at cap
  have lim : Usize.max = 2 ^ Usize.numBits - 1 := by simp [Usize.max,Usize.numBits]
  have sizes : Usize.numBits = 32 ∨ Usize.numBits = 64 := by
    rw [Usize.numBits,UScalarTy.Usize_numBits_eq]
    exact System.Platform.numBits_eq
  rcases sizes with eq | eq <;> rw [eq] at lim cap ⊢ <;> omega

theorem items (r : ArraySpace m bound width) : max 65536 (bound + 1) * 16 < 2 ^ (m.bits - 1) := by
  have small := r.cells
  have sizes : m.bits = 32 ∨ m.bits = 64 := by
    rw [r.bits,Usize.numBits,UScalarTy.Usize_numBits_eq]
    exact System.Platform.numBits_eq
  rcases sizes with eq | eq <;> rw [eq] at small ⊢ <;> omega

theorem start (r : ArraySpace m bound width) : 16 * 8 < 2 ^ (m.bits - 1) := by
  have := r.cells
  omega

theorem supply (r : ArraySpace m bound width) :
    SupplyLayout m bound bound b.strict.value := by
  have size := b.strict.valueSize
  have := r.cells
  exact ⟨r.index.2.2.2,this,r.items,by omega,by omega⟩

end ArraySpace

namespace DependencyVectors

abbrev Room (m : Machine) (a : DependencyAbi) (bound : Nat) :=
  ArraySpace m bound (maxOf a.strides)

theorem walkLayout (b : DependencyMachine host m live) (r : Room m a bound) :
    WalkLayout m b.strict.place 1#usize a.record a.row a.reach a.pair a.way bound := by
  have fits : ∀ k ∈ a.strides, bound * k < 2 ^ (m.bits - 1) :=
    fun _ h => r.fit (by omega) (le_maxOf h)
  have size := b.strict.placeSize
  have cnt := r.index.2.2.2
  have cell := r.cells
  have items := r.items
  exact ⟨⟨by omega,by omega,r.start,r.fit (by omega) (size.trans (le_trans (by decide) r.base)),
    r.fit (by omega) (le_trans (by decide) r.base),fits _ (by simp [DependencyAbi.strides]),
    fits _ (by simp [DependencyAbi.strides])⟩,by omega,fits _ (by simp [DependencyAbi.strides]),
    r.one (le_maxOf (by simp [DependencyAbi.strides])),fits _ (by simp [DependencyAbi.strides])⟩

theorem requiredHost (v : DependencyVectors b a) (r : Room m a bound) :
    RequiredHost host m live b.strict.word b.strict.entry b.strict.place 1#usize a.record a.row a.key bound :=
  ⟨v.recordsHost,(walkLayout b r).arrays,v.keys.slots,
    r.fit (by omega) (le_maxOf (by simp [DependencyAbi.strides]))⟩

end DependencyVectors
end Lemma.Ir.Execution
