module
public import Proofs.ListCandidates
public import Proofs.Encode.IntakeCtx
public import Proofs.Plan.Pl2Base

/-! The declaration scan skips the site graph when no list needs a fallback. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.RoomUnit

open Lemma.Link.Encode

theorem needs_fallback_spec (rp : ir.program.Program) (m : ir.program.Member) (dm : MemberDecl)
    (rep : MemberRep rp.exprs.nodes.val m dm) :
    plan.input_lists.needs_fallback rp m ⦃ r => r = true ↔ dm.MissingList ⦄ := by
  obtain ⟨_,ty,_,expr,_⟩ := rep
  obtain ⟨b,run,hb⟩ := spec_imp_exists (suppliable_agree m.ty dm.ty ty)
  unfold plan.input_lists.needs_fallback MemberDecl.MissingList
  generalize m.ty = t at ty run ⊢
  generalize dm.ty = T at ty hb ⊢
  cases t <;> cases T <;> try contradiction
  all_goals simp only [bind_ok,uncurry,Bool.false_eq_true,↓reduceIte]
  all_goals simp
  generalize dm.expr = x at expr ⊢
  cases expr <;> rename_i hn <;>
    simp [vec_idx m.expr hn,run,hb]

theorem has_candidate_spec (rp : ir.program.Program) (members : Slice ir.program.Member)
    {ms : List MemberDecl} (rep : List.Forall₂ (MemberRep rp.exprs.nodes.val) members.val ms) :
    plan.input_lists.has_candidate rp members ⦃ b => b = true ↔ ∃ m ∈ ms, m.MissingList ⦄ := by
  unfold plan.input_lists.has_candidate plan.input_lists.has_candidate_loop
  have len := rep.length_eq
  apply loop.spec_decr_nat
    (measure := fun i : Usize => ms.length - i.val)
    (inv := fun i => i.val ≤ ms.length ∧ ∀ m ∈ ms.take i.val, ¬m.MissingList)
  · intro i inv
    obtain ⟨le,prior⟩ := inv
    unfold plan.input_lists.has_candidate_loop.body
    by_cases hi : i.val < ms.length
    · have lt : i < Slice.len members := by simpa [Slice.len, UScalar.lt_equiv,len] using hi
      have hm := List.getElem?_eq_getElem hi
      obtain ⟨rm,hrm,repM⟩ := forall₂_getElem?' rep hm
      obtain ⟨b,run,hb⟩ := spec_imp_exists (needs_fallback_spec rp rm _ repM)
      simp only [lt,↓reduceIte,slice_at i hrm,bind_ok,run]
      cases b with
      | true =>
        simp only [↓reduceIte,spec_ok,true_iff]
        exact ⟨_,List.getElem_mem hi,hb.mp rfl⟩
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        step as ⟨j,hj⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hj,List.take_add_one,hm]
        simp only [Option.toList_some,List.mem_append,List.mem_singleton]
        rintro m (mem | rfl)
        · exact prior m mem
        · exact fun h => Bool.false_ne_true (hb.mpr h)
    · have stop : ¬ i < Slice.len members := by simpa [Slice.len,UScalar.lt_equiv,len] using hi
      rw [List.take_of_length_le (by omega : ms.length ≤ i.val)] at prior
      simpa [stop] using prior
  · simp

end Lemma.Link.RoomUnit
