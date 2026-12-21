module
public import Proofs.Plan.ScopeBase

@[expose] public section

open Aeneas Aeneas.Std

namespace Lemma.Link

/-- The marks and the stack: as long as `n`, the stack holds definitions below `n` once, and the
marks are those of the stack. -/
def AcInv (n : Nat) (seen : alloc.vec.Vec Bool) (stack : alloc.vec.Vec Usize) : Prop :=
  seen.val.length = n ∧ (∀ y ∈ stack.val, y.val < n) ∧ (stack.val.map (·.val)).Nodup ∧
    ∀ y, y < n → (seen.val[y]? = some true ↔ y ∈ stack.val.map (·.val))

theorem ac_stack_len {n : Nat} {seen : alloc.vec.Vec Bool} {stack : alloc.vec.Vec Usize}
    (h : AcInv n seen stack) : stack.val.length ≤ n := by
  obtain ⟨-, hlt, hnd, -⟩ := h
  have hsub : (stack.val.map (·.val)).toFinset ⊆ Finset.range n := by
    intro y hy
    simp only [List.mem_toFinset, List.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact Finset.mem_range.mpr (hlt z hz)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at this
  simpa using this

/-- A new definition always fits in the reserved queue. -/
theorem AcInv.room {n : Nat} {marks : alloc.vec.Vec Bool} {q : alloc.vec.Vec Usize}
    (inv : AcInv n marks q) {y : Usize} (valid : y.val < n)
    (fresh : marks.val[y.val]? = some false) : q.val.length < n := by
  have absent : y.val ∉ q.val.map (·.val) := fun h => by
    have := (inv.2.2.2 y.val valid).mpr h
    rw [fresh] at this
    cases this
  have distinct := List.nodup_cons.mpr (And.intro absent inv.2.2.1)
  have subset : (y.val :: q.val.map (·.val)).toFinset ⊆ Finset.range n := by
    intro z hz
    simp only [List.mem_toFinset, List.mem_cons, List.mem_map] at hz
    rcases hz with rfl | ⟨w, hw, rfl⟩
    · exact Finset.mem_range.mpr valid
    · exact Finset.mem_range.mpr (inv.2.1 w hw)
  have count := Finset.card_le_card subset
  rw [List.toFinset_card_of_nodup distinct] at count
  simp only [List.length_cons,List.length_map,Finset.card_range] at count
  omega

theorem AcInv.enqueue {n : Nat} {marks : alloc.vec.Vec Bool} {q next : alloc.vec.Vec Usize}
    (inv : AcInv n marks q) {y : Usize} (valid : y.val < n)
    (fresh : marks.val[y.val]? = some false) (push : next.val = q.val ++ [y]) :
    AcInv n (marks.set y true) next := by
  obtain ⟨len,within,distinct,marked⟩ := inv
  have absent : y.val ∉ q.val.map (·.val) := fun h => by
    have := (marked y.val valid).mpr h
    rw [fresh] at this
    cases this
  refine ⟨by simp [len],?_,?_,?_⟩
  · intro z hz
    rw [push] at hz
    rcases List.mem_append.mp hz with h | h
    · exact within z h
    · simp at h
      exact h ▸ valid
  · simp only [push,List.map_append,List.map_singleton]
    exact List.nodup_append.mpr ⟨distinct,List.nodup_singleton _,by simpa using absent⟩
  · intro z hz
    simp only [push,List.map_append,List.map_singleton,alloc.vec.Vec.set_val_eq]
    by_cases same : z = y.val
    · subst z
      rw [List.getElem?_set_self (by omega)]
      simp
    · rw [List.getElem?_set_ne (by omega),marked z hz]
      simp [same]

end Lemma.Link
