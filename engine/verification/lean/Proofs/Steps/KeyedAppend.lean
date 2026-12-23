module
public import Proofs.CommonRust

/-! Read places and row outcomes use the same ordered extension of an
existing vector. The direct host appends exactly the requested suffix. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Lists

theorem direct_append {T : Type} (copy : core.marker.Copy T) (row sizes : alloc.vec.Vec T)
    (room : row.val.length + sizes.val.length ≤ Usize.max) :
    eval.units.append_operands copy (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot T)
        () row (alloc.vec.Vec.deref sizes) ⦃ r =>
      ∃ dst, r = (.Ok dst,()) ∧ dst.val = row.val ++ sizes.val ⦄ := by
  let s := alloc.vec.Vec.deref sizes
  have eq : s.val = sizes.val := deref_val _
  rw [← eq] at room
  unfold eval.units.append_operands eval.units.append_operands_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Unit × alloc.vec.Vec T × Usize) => s.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ s.val.length ∧
      q.2.1.val.length + (s.val.length - q.2.2.val) ≤ Usize.max ∧
      q.2.1.val ++ s.val.drop q.2.2.val = row.val ++ sizes.val)
  · rintro ⟨⟨⟩,c,j⟩ ⟨hj,hcp,hc⟩
    simp only at hj hcp hc ⊢
    unfold eval.units.append_operands_loop.body
    have := Slice.len_val s
    by_cases more : j < s.len
    · have lt : j.val < s.val.length := by scalar_tac
      have fetch := typ_slice_index s j _ (List.getElem?_eq_getElem lt)
      obtain ⟨c',store,hc'⟩ := spec_imp_exists (alloc.vec.Vec.push_spec c s.val[j.val] (by omega))
      simp only [← show s = alloc.vec.Vec.deref sizes from rfl,more,ite_true,fetch,
        plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,store,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨j',hj'⟩
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [hc',hj']; simp only [List.length_append,List.length_singleton]; omega
      · rw [hc',hj',← hc,List.drop_eq_getElem_cons lt]
        simp
    · have last : j.val = s.val.length := by scalar_tac
      simp only [← show s = alloc.vec.Vec.deref sizes from rfl,more,ite_false,spec_ok]
      exact ⟨_,rfl,by rw [← hc,last]; simp⟩
  · simp [eq] at room ⊢
    exact room

end Lemma.Link.Lists
