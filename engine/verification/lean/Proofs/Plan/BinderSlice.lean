module
public import Proofs.Plan.BinderCalls
public import Proofs.CommonRust

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.CopyTrace

open plan.premises plan.types

variable {M T : Type} {c : CopyTrace M} {prior : List Event} {state : M}
    {slot : TableBuffer M T} {stride : Nat}

theorem slice_loop (s : Slice T) (out : alloc.vec.Vec T)
    (i : Usize) (hi : i.val ≤ s.val.length) (ho : out.val = s.val.take i.val) :
    copy_slice_loop s out i ⦃ r => r.val = s.val ⦄ := by
  unfold copy_slice_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec T × Usize) => s.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.val.length ∧ q.1.val = s.val.take q.2.val)
  · rintro ⟨o,j⟩ ⟨hj,he⟩
    simp only at hj he ⊢
    unfold copy_slice_loop.body
    by_cases hlt : j.val < s.val.length
    · have hlt' := (slice_len_lt s j).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨p,hp⟩ : ∃ p, s.val[j.val]? = some p := ⟨_,List.getElem?_eq_getElem hlt⟩
      rw [slice_at j hp]
      simp only [bind_ok]
      have hcap : o.val.length < Usize.max := by
        rw [he,List.length_take]
        have := s.property
        omega
      step as ⟨o1,ho1⟩
      step as ⟨j1,hj1⟩
      refine ⟨by omega,?_,by omega⟩
      rw [ho1,he,hj1,List.take_add_one,hp]
      simp
    · have hlt' := mt (slice_len_lt s j).mp hlt
      simp only [hlt', ↓reduceIte, spec_ok]
      rw [he,List.take_of_length_le (by omega)]
  · exact ⟨hi,ho⟩

theorem slice (inst : core.marker.Copy T) (physical : c.Fresh slot stride) (here : c.live state prior)
    (v : alloc.vec.Vec T) :
    c.Returns (prior ++ freshEvents v.val.length stride) (copy_slice inst slot v.deref state) v := by
  have slotCall := physical here v.deref.len
  rw [show v.deref.len.val = v.val.length by simp] at slotCall
  apply slotCall.map
  · intro next call
    obtain ⟨r,hr,contents⟩ := spec_imp_exists
      (slice_loop v.deref (alloc.vec.Vec.new T) 0#usize (by simp) (by simp))
    have same : r = v := alloc.vec.Vec.ext _ _ (by simpa using contents)
    subst r
    simp [copy_slice,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,hr]
  · intro next reason call
    simp [copy_slice,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Link.CopyTrace
