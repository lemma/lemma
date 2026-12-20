module
public import Proofs.Plan.RoomTypes

/-! The maximum over declared member types, starting at two for fixed-arity nodes. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.PlanRoom

theorem member_max_spec {nodes : List ir.program.Node} (start : Usize)
    (ms : alloc.vec.Vec ir.program.Member) {xs : List MemberDecl}
    (rep : List.Forall₂ (MemberRep nodes) ms.val xs) :
    plan.room.largest_member_loop0_loop0 start ms 0#usize ⦃ r =>
      ∀ n, r.val ≤ n ↔ start.val ≤ n ∧ ∀ x ∈ xs, x.ty.Below n ⦄ := by
  unfold plan.room.largest_member_loop0_loop0
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => ms.val.length - q.2.val)
    (inv := fun q => ∀ n, q.1.val ≤ n ↔ start.val ≤ n ∧ ∀ x ∈ xs.take q.2.val, x.ty.Below n)
  · rintro ⟨m, i⟩ prev
    dsimp only at prev ⊢
    unfold plan.room.largest_member_loop0_loop0.body
    by_cases h : i < alloc.vec.Vec.len ms
    · have hlt : i.val < ms.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem hlt
      obtain ⟨x, hx, hr⟩ := forall₂_getElem? rep get
      simp only [h, ↓reduceIte, vec_at i get, bind_ok]
      step with largest_ty_spec ms.val[i.val].ty as ⟨k, hk⟩
      step with larger_spec m k as ⟨next, hn⟩
      step as ⟨j, hj⟩
      refine ⟨?_, by omega⟩
      intro n
      rw [hj, hn, max_le_iff, prev, hk x.ty hr.2.1, List.take_add_one, hx]
      simp [or_imp, forall_and, and_assoc]
    · have stop : ms.val.length ≤ i.val := by scalar_tac
      rw [rep.length_eq] at stop
      simp only [h, ↓reduceIte, spec_ok]
      simpa only [List.take_of_length_le stop] using prev
  · simp

theorem largest_member_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P) :
    plan.room.largest_member (alloc.vec.Vec.deref rp.definitions) ⦃ r =>
      ∀ n, r.val ≤ n ↔ 2 ≤ n ∧ ∀ D ∈ P.definitions, ∀ m ∈ D.members, m.ty.Below n ⦄ := by
  unfold plan.room.largest_member plan.room.largest_member_loop0
  generalize eq : alloc.vec.Vec.deref rp.definitions = ds
  have rep : List.Forall₂ (DefRep rp.exprs.nodes.val) ds.val P.definitions := by
    rw [← eq, deref_val]; exact h.1
  apply loop.spec_decr_nat (measure := fun q : Usize × Usize => ds.val.length - q.2.val)
    (inv := fun q => ∀ n, q.1.val ≤ n ↔ 2 ≤ n ∧
      ∀ D ∈ P.definitions.take q.2.val, ∀ m ∈ D.members, m.ty.Below n)
  · rintro ⟨m, i⟩ prev
    dsimp only at prev ⊢
    unfold plan.room.largest_member_loop0.body
    have len : (Slice.len ds).val = ds.val.length := by simp
    by_cases lt : i < Slice.len ds
    · have hlt : i.val < ds.val.length := by scalar_tac
      have get := List.getElem?_eq_getElem hlt
      obtain ⟨D, hd, hr⟩ := forall₂_getElem? rep get
      simp only [lt, ↓reduceIte, typ_slice_index _ i _ get, bind_ok]
      step with member_max_spec m ds.val[i.val].members hr.1 as ⟨next, hn⟩
      step as ⟨j, hj⟩
      refine ⟨?_, by omega⟩
      intro n
      rw [hj, hn, prev, List.take_add_one, hd]
      simp [or_imp, forall_and, and_assoc]
    · have stop : ds.val.length ≤ i.val := by scalar_tac
      rw [rep.length_eq] at stop
      simp only [lt, ↓reduceIte, spec_ok]
      simpa only [List.take_of_length_le stop] using prev
  · simp

end Lemma.Link.PlanRoom
