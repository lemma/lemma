module
public import Proofs.ListAdmission
public import Proofs.Room.Q51Sup

/-! The list admission check on the program and annotations of a plan. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.RoomUnit

theorem missing_list_fallback_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (inputs : BudgetInputs rp ra P A)
    (shape : Shaped P A) (scopeOk : Scoped P A) (typed : WellTyped P A) :
    plan.input_lists.missing_list_fallback rp ra ⦃ r => ListDecision P A r ⦄ := by
  have prog := inputs.1
  have len := prog.1.length_eq
  unfold plan.input_lists.missing_list_fallback plan.input_lists.missing_list_fallback_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => P.definitions.length - i.val)
    (inv := fun i => i.val ≤ P.definitions.length ∧ ∀ D ∈ P.definitions.take i.val,
      ∀ m ∈ D.members, ¬m.MissingList)
  · rintro i ⟨le,prior⟩
    unfold plan.input_lists.missing_list_fallback_loop.body
    by_cases hi : i.val < P.definitions.length
    · have lt : i < alloc.vec.Vec.len rp.definitions := by
        simpa [alloc.vec.Vec.len,UScalar.lt_equiv,len] using hi
      have hd := List.getElem?_eq_getElem hi
      obtain ⟨rd,hrd,rep⟩ := forall₂_getElem?' prog.1 hd
      simp only [lt,↓reduceIte,vec_at i hrd,bind_ok]
      refine spec_bind (has_candidate_spec rp (alloc.vec.Vec.deref rd.members)
        (ms := P.definitions[i.val].members) (by rw [deref_val]; exact rep.1)) ?_
      intro found candidate
      cases found with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        step as ⟨j,hj⟩
        refine ⟨by omega,?_,by omega⟩
        rw [hj,List.take_add_one,hd]
        simp only [Option.toList_some,List.mem_append,List.mem_singleton]
        rintro D (mem | rfl) m hm
        · exact prior D mem m hm
        · exact fun h => Bool.false_ne_true (candidate.mpr ⟨m,hm,h⟩)
      | true =>
        obtain ⟨tables,call,repT,count⟩ := tables_of_budget inputs
        simp only [↓reduceIte,call,bind_ok,eval.request.Request.new]
        refine spec_bind (check_sites_spec (P := P) (A := A)
          ⟨prog,inputs.2.1.1,repT,shape,scopeOk,typed⟩ (RoomQ.site_graph_room inputs tables count)) ?_
        intro r result
        simpa only [spec_ok] using result
    · have stop : ¬ i < alloc.vec.Vec.len rp.definitions := by
        simpa [alloc.vec.Vec.len,UScalar.lt_equiv,len] using hi
      rw [List.take_of_length_le (by omega : P.definitions.length ≤ i.val)] at prior
      simp only [stop,↓reduceIte,spec_ok,ListDecision]
      apply (listsNeverMissing_iff_candidates typed).mpr
      intro d D hd m mem missing
      exact (prior D (List.mem_of_getElem? hd) m mem missing).elim
  · simp

theorem missing_list_fallback_iff {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (inputs : BudgetInputs rp ra P A)
    (shape : Shaped P A) (scopeOk : Scoped P A) (typed : WellTyped P A) :
    plan.input_lists.missing_list_fallback rp ra = ok none ↔ ListsNeverMissing P A := by
  obtain ⟨result,call,post⟩ := spec_imp_exists (missing_list_fallback_spec inputs shape scopeOk typed)
  rw [call,ok.injEq]
  cases result with
  | none => exact ⟨fun _ => post,fun _ => rfl⟩
  | some pair =>
    obtain ⟨d,l⟩ := pair
    obtain ⟨D,hd,m,mem,missing,eq,free⟩ := post
    exact ⟨(fun h => by cases h),fun lists =>
      ((listsNeverMissing_iff_candidates typed).mp lists _ D hd m mem missing (eq.symm ▸ free)).elim⟩

end Lemma.Link.RoomUnit
