module
public import Proofs.Plan.Pl2Base
public import Specification.Link.Plan
public import Proofs.Table.BuildAnn

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom
open TableSpec HeapSpec

variable {rp : ir.program.Program} {P : Program}

theorem declaration_count_raw (rp : ir.program.Program)
    (room : (rp.definitions.val.map fun D => D.members.val.length).sum + 1 ≤ Usize.max) :
    eval.context.declaration_count rp ⦃ r =>
      r.val = (rp.definitions.val.map fun D => D.members.val.length).sum ⦄ := by
  let size := fun D : ir.program.Definition => D.members.val.length
  unfold eval.context.declaration_count eval.context.declaration_count_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize => rp.definitions.val.length - q.2.val)
    (inv := fun q => q.1.val = ((rp.definitions.val.take q.2.val).map size).sum)
  · rintro ⟨total,d⟩ eq
    dsimp only at eq ⊢
    unfold eval.context.declaration_count_loop.body
    by_cases active : d < alloc.vec.Vec.len rp.definitions
    · have lt := (vec_len_lt _ _).mp active
      have atD := List.getElem?_eq_getElem lt
      have prefixSum := sum_take_succ _ size atD
      have le := sum_take_le rp.definitions.val size (d.val + 1)
      have bound : total.val + rp.definitions.val[d.val].members.val.length ≤ Usize.max := by
        change (rp.definitions.val.map size).sum + 1 ≤ Usize.max at room
        rw [prefixSum,← eq] at le
        exact le.trans (by omega)
      simp only [active,↓reduceIte,vec_index_ok atD,bind_ok]
      step as ⟨next,hnext⟩
      step as ⟨j,hj⟩
      rw [hj,prefixSum,← eq]
      exact ⟨by simpa [size] using hnext,by omega⟩
    · have le : rp.definitions.val.length ≤ d.val := by scalar_tac
      rw [List.take_of_length_le le] at eq
      simp [active,eq,size]
  · simp

theorem sized_initial (n : Usize) :
    eval.table.KeyTable.sized n ⦃ t =>
      t.entries = alloc.vec.Vec.new _ ∧
      t.slots.val = List.replicate (min (2 * n.val + 1) Usize.max) 0#usize ∧
      KeyTableRep t (fun _ _ _ => none) ⦄ := by
  unfold eval.table.KeyTable.sized
  obtain ⟨half,hhalf,hv⟩ := UScalar.div_spec core.num.Usize.MAX (y := 2#usize) (by simp)
  have he : half.val = Usize.max / 2 := by rw [hv]; simp [core.num.Usize.MAX]
  rw [hhalf,bind_ok]
  have odd : Usize.max % 2 = 1 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, UScalarTy.numBits, h]
  obtain ⟨count,run,size⟩ : ∃ count : Usize,
      (if n ≤ half then do
          let twice ← 2#usize * n
          twice + 1#usize
        else ok core.num.Usize.MAX) = ok count ∧
        count.val = min (2 * n.val + 1) Usize.max := by
    split
    · rename_i h
      have hn : n.val ≤ half.val := h
      have room : 2 * n.val + 1 ≤ Usize.max := by omega
      obtain ⟨twice,mul,twiceVal⟩ := spec_imp_exists
        (UScalar.mul_spec (x := 2#usize) (y := n) (by scalar_tac))
      obtain ⟨count,add,sum⟩ := usize_add_ok (x := twice) (y := 1#usize) (by scalar_tac)
      rw [mul,bind_ok, min_eq_left room]
      exact ⟨count,add,by scalar_tac⟩
    · rename_i h
      have hn : ¬ n.val ≤ half.val := h
      rw [min_eq_right (by omega : Usize.max ≤ 2 * n.val + 1)]
      exact ⟨_,rfl,by simp [core.num.Usize.MAX]⟩
  obtain ⟨slots, init, zeros, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize count (by rfl))
  rw [run, bind_ok, init, bind_ok, spec_ok]
  rw [size] at zeros
  refine ⟨rfl, zeros, (wfKeyTable_iff _).mpr ⟨by simp [keysOf], ?_, ?_⟩,
    fun a b c => by simp [keyGet]⟩
  · simp [zeros]; scalar_tac
  · simp only [zeros]
    exact slotsOf_replicate _ _

/-- The caller has counted every entry before constructing the index.
The checked reservation and this constructor begin with identical slots. -/
theorem sized_spec (n : Usize) (room : 64 * n.val ≤ Usize.max) :
    eval.table.KeyTable.sized n ⦃ t =>
      t.entries = alloc.vec.Vec.new _ ∧
      t.slots.val = List.replicate (2 * n.val + 1) 0#usize ∧
      KeyTableRep t (fun _ _ _ => none) ⦄ := by
  simpa only [min_eq_left (show 2 * n.val + 1 ≤ Usize.max by scalar_tac)] using sized_initial n

theorem sized_of_slots (n : Usize) (room : 64 * n.val ≤ Usize.max)
    (slots : alloc.vec.Vec Usize) (zeros : slots.val = List.replicate (2 * n.val + 1) 0#usize) :
    eval.table.KeyTable.sized n = ok ⟨alloc.vec.Vec.new _, slots⟩ := by
  obtain ⟨⟨entries,initial⟩,run,rfl',eq,_⟩ := spec_imp_exists (sized_spec n room)
  have same : initial = slots := alloc.vec.Vec.ext _ _ (eq.trans zeros.symm)
  rw [run, same]
  change entries = alloc.vec.Vec.new _ at rfl'
  rw [rfl']

end Lemma.Link.PlanRoom
