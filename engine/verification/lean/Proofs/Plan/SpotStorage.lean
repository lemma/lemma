module
public import Proofs.Plan.ReportsBounds
public import Proofs.Plan.OccurrenceStorage

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link

theorem spot_layout {P : Program} (fit : P.Fits) {stride : Nat} (small : stride ≤ 32) :
    64 * reportSlots P ≤ Usize.max ∧ reportSlots P * stride < 2 ^ (Usize.numBits - 1) := by
  have large := (Program.largest_spec fit.2.2.1).1
  have space := fit.1
  rw [wordLimit_usize] at space
  unfold Program.size at space
  have room : 64 * reportSlots P ≤ Usize.max := by unfold reportSlots; omega
  exact ⟨room,layout_of_room room small⟩

/-- Count every declaration before duplicate labels and size names are combined. -/
theorem spot_capacity_spec {rp : ir.program.Program} {P : Program}
    (prog : ProgramRep rp P) (fit : P.Fits) (A : Annotations) :
    plan.spot_capacity rp ⦃ r => ∃ n, r = .Ok n ∧ n.val = reportSlots P ⦄ := by
  have room := (spot_layout fit (stride := 32) le_rfl).1
  have plen := prog.1.length_eq
  have mlen := prog.2.1.length_eq
  have initial : 1 + (alloc.vec.Vec.len rp.measures).val + (alloc.vec.Vec.len rp.definitions).val ≤
      reportSlots P := by simp only [alloc.vec.Vec.len_val,plen,mlen,reportSlots]; omega
  unfold plan.spot_capacity
  step as ⟨m,hm⟩
  step as ⟨start,hs⟩
  unfold plan.spot_capacity_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize) => P.definitions.length - q.2.val)
    (inv := fun q => q.1.val + ((P.definitions.drop q.2.val).map fun D => D.members.length).sum +
      ((P.definitions.drop q.2.val).map fun D => (D.tables.map fun t => t.rows.length).sum).sum =
        reportSlots P)
  · rintro ⟨total,i⟩ rest
    dsimp only at rest ⊢
    unfold plan.spot_capacity_loop.body
    by_cases hl : i < alloc.vec.Vec.len rp.definitions
    · simp only [hl,↓reduceIte]
      have valid := (vec_len_lt rp.definitions i).mp hl
      have validP : i.val < P.definitions.length := by omega
      have hd : NatRep i i.val := ⟨rfl,lt_trans validP fit.2.2.1.1⟩
      have hD := List.getElem?_eq_getElem validP
      obtain ⟨rd,n,get,call,eq,_⟩ := counted_roots (A := A) prog fit hd hD
      rw [List.drop_eq_getElem_cons validP] at rest
      simp only [List.map_cons,List.sum_cons] at rest
      rw [rootsOf_eq,List.length_append,List.length_flatMap] at eq
      simp only [memberRoots,memberRootsL,List.length_map,tableRoots_length] at eq
      simp only [alloc.vec.Vec.index_slice_index]
      rw [vec_idx i get,bind_ok,call,bind_ok]
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      step as ⟨next,hn⟩
      step as ⟨j,hj⟩
      rw [hj]
      exact ⟨by omega,by omega⟩
    · simp only [hl,↓reduceIte,spec_ok]
      have lend : ¬ i.val < rp.definitions.val.length := fun h => hl ((vec_len_lt _ _).mpr h)
      rw [List.drop_eq_nil_of_le (by omega : P.definitions.length ≤ i.val)] at rest
      exact ⟨total,rfl,by simpa using rest⟩
  · simp [hs,hm,mlen,plen,reportSlots,Program.memberCount,Program.rowCount]

end Lemma.Link
