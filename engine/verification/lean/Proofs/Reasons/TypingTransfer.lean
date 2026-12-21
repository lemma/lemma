module
public import Specification.Link.TransferredPaths
public import Proofs.Plan.Pl2Base

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Lemma.Link

theorem UnreadPaths.initial {α : Type} (found : alloc.vec.Vec α) (next : Nat := 0) : UnreadPaths found found next :=
  ⟨rfl,fun _ _ => rfl⟩

theorem UnreadPaths.move {α : Type} {original remaining : alloc.vec.Vec α} {i : Usize}
    (unread : UnreadPaths original remaining i.val)
    (value : α) :
    UnreadPaths original (remaining.set i value) (i.val + 1) := by
  constructor
  · rw [alloc.vec.Vec.set_val_eq,List.length_set]
    exact unread.1
  intro j later
  rw [alloc.vec.Vec.set_val_eq,List.getElem?_set_ne (by omega)]
  exact unread.2 j (by omega)

/-- Appending children after a move leaves the rest of the queue intact. -/
theorem UnreadPaths.append {α : Type} {original remaining result : alloc.vec.Vec α}
    {i : Nat} (unread : UnreadPaths original remaining i)
    {kids : List α} (appended : result.val = remaining.val ++ kids) :
    ∃ full : alloc.vec.Vec α, full.val = original.val ++ kids ∧ UnreadPaths full result i := by
  have length : result.val.length = (original.val ++ kids).length := by
    rw [appended,List.length_append,unread.1,List.length_append]
  refine ⟨alloc.vec.Vec.from (original.val ++ kids) (by rw [← length]; exact result.property),by simp,by simpa using length,?_⟩
  intro j later
  rw [alloc.vec.Vec.from_val]
  rw [appended]
  by_cases inside : j < original.val.length
  · rw [List.getElem?_append_left (by rw [unread.1]; exact inside),
      List.getElem?_append_left inside,unread.2 j later]
  · rw [List.getElem?_append_right (by rw [unread.1]; omega),
      List.getElem?_append_right (by omega),unread.1]

end Lemma.Link
