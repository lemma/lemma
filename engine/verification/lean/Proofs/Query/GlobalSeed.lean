module
public import Proofs.Query.GlobalIndexChecked
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure Globals
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx} {ps : List Place} {heap : eval.heap.Heap}

/-- Before the first visit only the root is indexed and no edge has been recorded. -/
theorem root_queue {d l : Nat} {t : table.KeyTable} {v : alloc.vec.Vec Usize} {root : Usize}
    (index : Indexed t [root]) (sole : v.val = [root])
    (rep : InstanceRep nodes heap root.val (.mk c.prog.root [] [])) :
    WalkInv nodes c d l heap ps ⟨v,t,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ 0 := by
  refine ⟨by dsimp only; rw [sole]; exact index,?_,?_,by simp [alloc.vec.Vec.new],
    by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],by simp⟩
  · intro x hx
    dsimp only at hx
    rw [sole,List.mem_singleton] at hx
    subst x
    exact ⟨[],_,[],.root,rep⟩
  · exact ⟨root,by dsimp only; rw [sole]; rfl,rep⟩

/-- The first instance id occupies a word. Registration may still be refused
    after the word has been written. -/
theorem RecordHost.root_word (b : RecordHost host m live word entry place flag record slot)
    (layout : RecordLayout m place flag record slot bound)
    (here : live state prior) (paid : Passed m prior)
    (pos : 0 < bound) (root : Usize) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ dst, plan.typing.Slot.Blanket.store host state (alloc.vec.Vec.new Usize) root =
          ok (.Ok (),next,dst) ∧ (alloc.vec.Vec.new Usize).push root = ok dst ∧
          dst.val = [root] ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, plan.typing.Slot.Blanket.store host state (alloc.vec.Vec.new Usize) root =
        ok (.Err reason,next,alloc.vec.Vec.new Usize) ∧ GrowthStop m (prior ++ writes) reason := by
  have cap : bound * word.val < 2 ^ (m.bits - 1) := by
    have := b.merge.wordSize
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show bound ≤ bound + 1 by omega))
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (show word.val ≤ 96 by omega)) layout.cells)
  obtain ⟨xs,ax,next,result⟩ := SlotsAt.write_bounded b.merge.ids b.width here paid
    (v := alloc.vec.Vec.new Usize) root (by simpa [alloc.vec.Vec.new]) layout.room cap
  refine ⟨xs,ax,next,?_⟩
  rcases result with ⟨dst,write,push,active,pass⟩ | stop
  · obtain ⟨_,eq,len⟩ := gv_push_ok (alloc.vec.Vec.new Usize) root (by
      have := layout.room; simp [alloc.vec.Vec.new]; omega)
    rw [push,ok.injEq] at eq
    cases eq
    exact .inl ⟨dst,write,push,by rw [len]; simp [alloc.vec.Vec.new],active,pass⟩
  · exact .inr stop

end Lemma.Ir.Execution
