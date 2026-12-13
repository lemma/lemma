module
public import Proofs.Machine.BytesHeapPut

/-! A heap rebuild retains the displaced table while filling the replacement
from cell zero. The trigger bounds even an inherited slot vector here. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.heap Lemma.Bytes

namespace Lemma.Machine.GlobalBytes

abbrev rebuildBody (h : Heap) (z : RawCursor Usize) :=
  Heap.grow_loop.body h.cells h.ids h.words h.dims h.rows h.args h.enclosings h.types
    h.index.slots h.lookups h.lookup_of z.1 z.2

def RebuildPath (h y : Heap) :=
  ∃ size blank, size.val = grownSlots h.index.slots.val.length ∧
    alloc.vec.from_elem core.clone.CloneUsize 0#usize size = ok blank ∧
    blank.val = List.replicate size.val 0#usize ∧
    History (rebuildBody h) (fun z _ => z.2.val ≤ h.cells.val.length ∧
      z.1.val.length = size.val ∧ GraphRoom z.1.val.length slotBytes)
      (blank,0#usize) y.index.slots ∧
    y = {h with index := y.index} ∧ y.index.slots.val.length = size.val ∧
    GraphRoom h.index.slots.val.length slotBytes ∧ GraphRoom y.index.slots.val.length slotBytes

theorem rebuildWalk {h : Heap} {blank out : alloc.vec.Vec Usize} {n}
    (len : blank.val.length = n) (room : GraphRoom n slotBytes)
    (run : loop (rebuildBody h) (blank,0#usize) = ok out) :
    History (rebuildBody h) (fun z _ => z.2.val ≤ h.cells.val.length ∧
      z.1.val.length = n ∧ GraphRoom z.1.val.length slotBytes) (blank,0#usize) out ∧
      out.val.length = n := by
  refine historyOfCall (fun z => z.2.val ≤ h.cells.val.length ∧ z.1.val.length = n)
    (fun v => v.val.length = n) run ⟨by simp,len⟩ ?_
  rintro ⟨v,i⟩ ⟨le,eq⟩ r body
  refine ⟨⟨le,eq,eq.symm ▸ room⟩,?_⟩
  dsimp only [rebuildBody,Heap.grow_loop.body] at body
  split at body
  · have lt : i.val < h.cells.val.length := by scalar_tac
    obtain ⟨c,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨hash,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨k,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨x,back⟩,edit,body⟩ := (bind_eq_ok ..).mp body
    rw [alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize] at edit
    obtain ⟨old,-,edit⟩ := (bind_eq_ok ..).mp edit
    cases Result.ok_injective edit
    cases Result.ok_injective body
    have next : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    exact ⟨show j.val ≤ _ by omega,by simpa using eq⟩
  · cases Result.ok_injective body
    exact eq

theorem rebuildPath {h y : Heap} (trigger : h.index.slots.val.length / 2 < h.cells.val.length+1)
    (cap : h.cells.val.length+1 ≤ 2^56) (call : h.grow = ok y) : RebuildPath h y := by
  have bound := grownSlots_le h.index.slots.val.length
  have old := graphRoom (vecFits_slots (n := h.cells.val.length+1)
    (s := h.index.slots.val.length) (by omega) cap) (by decide)
  have fresh := graphRoom (vecFits_slots (n := h.cells.val.length+1)
    (s := grownSlots h.index.slots.val.length) (by omega) cap) (by decide)
  unfold Heap.grow at call
  obtain ⟨half,div,hv⟩ := UScalar.div_spec core.num.Usize.MAX (y := 2#usize) (by simp)
  rw [div,bind_ok] at call
  obtain ⟨size,choose,call⟩ := (bind_eq_ok ..).mp call
  have count : size.val = grownSlots h.index.slots.val.length := by
    have halfVal : half.val = Usize.max / 2 := by rw [hv]; simp [core.num.Usize.MAX]
    have lens := alloc.vec.Vec.len_val h.index.slots
    split at choose
    · rename_i le
      have small : h.index.slots.val.length ≤ Usize.max / 2 := by scalar_tac
      obtain ⟨z,mul,value⟩ := spec_imp_exists (UScalar.mul_spec
        (x := alloc.vec.Vec.len h.index.slots) (y := 2#usize) (by scalar_tac))
      cases Result.ok_injective (mul.symm.trans choose)
      rw [grownSlots_of_le small]
      simp at value
      omega
    · rename_i gt
      have large : ¬ h.index.slots.val.length ≤ Usize.max / 2 := by scalar_tac
      cases Result.ok_injective choose
      simp [grownSlots,large,core.num.Usize.MAX]
  obtain ⟨blank,new,blankVal,-⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize size (by rfl))
  rw [new,bind_ok] at call
  obtain ⟨v,run,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  obtain ⟨path,len⟩ := rebuildWalk (h := h) (blank := blank) (out := v)
    (show blank.val.length = size.val by simp [blankVal]) (count.symm ▸ fresh) run
  exact ⟨size,blank,count,new,blankVal,path,rfl,len,old,show GraphRoom v.val.length _ by
    rw [len,count]; exact fresh⟩

def IndexChange (h y : Heap) :=
  (h.cells.val.length+1 ≤ h.index.slots.val.length/2 ∧ y = h) ∨
    (h.index.slots.val.length/2 < h.cells.val.length+1 ∧ h.grow = ok y ∧ RebuildPath h y)

end Lemma.Machine.GlobalBytes
