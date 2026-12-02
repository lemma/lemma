module
public import Specification.Link.Plan
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.Pl2Tree

/-! `plan::bound::within`: every part of an annotation has a length at most `n`, by a walk with a
stack of the trees that are left; the stack is a partition of the tree, so it is shorter than the
table. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem Ann.within_iff (n : Nat) (a : Ann) :
    Ann.Within n a ↔ a.length ≤ n ∧ ∀ p ∈ a.parts, Ann.Within n p := by
  constructor
  · intro h; cases h with | node h hp => exact ⟨h, hp⟩
  · intro ⟨h, hp⟩; exact Ann.Within.node h hp

/-- The loop that pushes the parts of an annotation. -/
theorem within_push_spec (ra : ir.annotations.Annotations) (hw : WfAnnotations ra)
    (a : plan.AnnRef) (xa : Ann) (hrep : AnnRefRep ra a xa) (stack : alloc.vec.Vec plan.AnnRef)
    (hb : stack.val.length + xa.parts.length ≤ Usize.max) :
    plan.bound.within_loop0_loop0 ra stack a 0#usize ⦃ r =>
      ∃ cs, r.val = stack.val ++ cs ∧ List.Forall₂ (AnnRefRep ra) cs xa.parts ⦄ := by
  unfold plan.bound.within_loop0_loop0 plan.bound.within_loop0_loop0.body
  obtain ⟨pl, hpl, hplv⟩ := hrep.parts_len
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.AnnRef × Usize) => xa.parts.length - q.2.val)
    (inv := fun q => q.2.val ≤ xa.parts.length ∧ ∃ cs, q.1.val = stack.val ++ cs ∧
      List.Forall₂ (AnnRefRep ra) cs (xa.parts.take q.2.val))
  · rintro ⟨cur, j⟩ ⟨hj, cs, hcur, hcs⟩
    simp only at hj hcur hcs ⊢
    rw [hpl]
    simp only [bind_ok]
    by_cases hjl : j < pl
    · simp only [hjl, ↓reduceIte]
      have hj' : j.val < xa.parts.length := by scalar_tac
      obtain ⟨c, hc, hcrep⟩ := AnnRefRep.part hw hrep j hj'
      rw [hc]
      simp only [bind_ok]
      have hcl : cur.val.length = stack.val.length + j.val := by
        rw [hcur, List.length_append, hcs.length_eq]; simp; omega
      have hpush : cur.val.length < Usize.max := by omega
      step with alloc.vec.Vec.push_spec cur c hpush as ⟨cur1, hcur1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ⟨cs ++ [c], ?_, ?_⟩, by omega⟩
      · rw [hcur1, hcur, List.append_assoc]
      · rw [hj1, List.take_add_one, List.getElem?_eq_getElem hj']
        simp only [Option.toList_some]
        exact List.rel_append hcs (List.Forall₂.cons hcrep List.Forall₂.nil)
    · simp only [hjl, ↓reduceIte, spec_ok]
      have : j.val = xa.parts.length := by scalar_tac
      refine ⟨cs, hcur, ?_⟩
      rw [this, List.take_length] at hcs
      exact hcs
  · exact ⟨by simp, [], by simp, by simp⟩

theorem annSizes_append (xs ys : List Ann) : annSizes (xs ++ ys) = annSizes xs + annSizes ys := by
  induction xs with
  | nil => simp [annSizes]
  | cons x xs ih => simp [annSizes, ih]; omega

theorem annSizes_ge_length (xs : List Ann) : xs.length ≤ annSizes xs := by
  induction xs with
  | nil => simp [annSizes]
  | cons x xs ih => have := annSize_pos x; simp [annSizes]; omega

theorem usize_max_ge_32 : 4294967295 ≤ Usize.max := by scalar_tac

theorem drop_bound (T : List Ann) (k : Nat) (a0 : Ann) (h : T[k]? = some a0) :
    (T.drop k).length + a0.parts.length ≤ annSizes (T.drop k) := by
  have hk : k < T.length := (List.getElem?_eq_some_iff.mp h).1
  have hget : T[k] = a0 := (List.getElem?_eq_some_iff.mp h).2
  rw [List.drop_eq_getElem_cons hk, hget]
  simp only [List.length_cons, annSizes]
  have h1 := annSizes_ge_length (T.drop (k + 1))
  have h2 := annSizes_ge_length a0.parts
  rw [annSize_eq, ← annSizes_eq]
  omega

/-- The loop of `within`. -/
theorem within_loop_spec (ra : ir.annotations.Annotations) (hw : WfAnnotations ra) (n : Usize)
    (xa : Ann) (hbig : annSize xa ≤ 4294967295) (stack : alloc.vec.Vec plan.AnnRef) (T : List Ann)
    (hT : List.Forall₂ (AnnRefRep ra) stack.val T)
    (hsz : annSizes T = annSize xa) (hiff : Ann.Within n.val xa ↔ ∀ a ∈ T, Ann.Within n.val a) :
    plan.bound.within_loop0 ra n stack 0#usize ⦃ r => r = true ↔ Ann.Within n.val xa ⦄ := by
  unfold plan.bound.within_loop0 plan.bound.within_loop0.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec plan.AnnRef × Usize) => annSize xa - q.2.val)
    (inv := fun q => ∃ T : List Ann, List.Forall₂ (AnnRefRep ra) q.1.val T ∧
      q.2.val ≤ T.length ∧ (∀ a ∈ T.take q.2.val, a.length ≤ n.val) ∧
      (Ann.Within n.val xa ↔ ∀ a ∈ T.drop q.2.val, Ann.Within n.val a) ∧
      q.2.val + annSizes (T.drop q.2.val) = annSize xa)
  · rintro ⟨cur, nx⟩ ⟨T, hT, hnx, htake, hiff, hsum⟩
    simp only at hnx htake hiff hsum hT ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    have hlen := hT.length_eq
    by_cases hlt : nx < alloc.vec.Vec.len cur
    · simp only [hlt, ↓reduceIte]
      have hlt' : nx.val < T.length := by
        have := (vec_len_lt cur nx).mp hlt; omega
      obtain ⟨a0, ha0⟩ : ∃ a0, T[nx.val]? = some a0 := ⟨T[nx.val], by simp [hlt']⟩
      obtain ⟨x, hx, hxrep⟩ := forall₂_getElem?' hT ha0
      rw [vec_idx nx hx]
      simp only [bind_ok]
      step as ⟨nx1, hnx1⟩
      obtain ⟨len, hlen1, hlenv⟩ := hxrep.length
      rw [hlen1]
      simp only [bind_ok]
      have hdrop : T.drop nx.val = a0 :: T.drop (nx.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt']
        have : T[nx.val] = a0 := (List.getElem?_eq_some_iff.mp ha0).2
        rw [this]
      by_cases hgt : len > n
      · simp only [hgt, ↓reduceIte, spec_ok]
        have hgt' : a0.length > n.val := by scalar_tac
        constructor
        · intro h; exact absurd h (by simp)
        · intro hwi
          have := (hiff.mp hwi) a0 (by rw [hdrop]; exact List.mem_cons_self ..)
          have := ((Ann.within_iff _ _).mp this).1
          omega
      · simp only [hgt, ↓reduceIte]
        have hle : a0.length ≤ n.val := by scalar_tac
        have hb : cur.val.length + a0.parts.length ≤ Usize.max := by
          have h1 := drop_bound T nx.val a0 ha0
          have h2 : (T.drop nx.val).length = T.length - nx.val := by simp
          have := usize_max_ge_32
          omega
        step with within_push_spec ra hw x a0 hxrep cur hb as ⟨cur1, cs, hcur1, hcs⟩
        have hn1 : nx1.val = nx.val + 1 := hnx1
        have hTn : (T ++ a0.parts).take (nx.val + 1) = T.take (nx.val + 1) :=
          List.take_append_of_le_length (by omega)
        have hDn : (T ++ a0.parts).drop (nx.val + 1) = T.drop (nx.val + 1) ++ a0.parts :=
          List.drop_append_of_le_length (by omega)
        have hsz0 : annSize a0 = 1 + annSizes a0.parts := by rw [annSize_eq, annSizes_eq]
        rw [hdrop] at hiff hsum
        refine ⟨⟨T ++ a0.parts, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hcur1]; exact List.rel_append hT hcs
        · simp only [List.length_append]; omega
        · rw [hn1, hTn, List.take_add_one, ha0]
          intro a ha
          rcases List.mem_append.mp ha with h | h
          · exact htake a h
          · simp at h; subst h; exact hle
        · rw [hn1, hDn, hiff, List.forall_mem_cons, List.forall_mem_append, Ann.within_iff]
          simp only [hle, true_and]
          tauto
        · rw [hn1, hDn, annSizes_append]
          simp only [annSizes] at hsum
          omega
        · have := annSizes_ge_length (T.drop (nx.val + 1))
          simp only [annSizes] at hsum
          have := annSize_pos a0
          omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hnxe : nx.val = T.length := by
        have : ¬ nx.val < cur.val.length := fun h => hlt ((vec_len_lt cur nx).mpr h)
        omega
      rw [hnxe, List.drop_length] at hiff
      simpa using hiff
  · exact ⟨T, hT, by simp, by simp, by simpa using hiff, by simpa using hsz⟩

theorem annSize_ref_le {ra : ir.annotations.Annotations} (hw : WfAnnotations ra) {a : plan.AnnRef}
    {xa : Ann} (h : AnnRefRep ra a xa) : annSize xa ≤ 4294967295 := by
  cases a with
  | Default =>
    have : xa = default := h
    subst this
    simp [default, annSize, annSizes]
  | Node i =>
    have := annSize_le hw h
    have := hw.2.2.2.2
    omega

/-- `within`: every part of the annotation has a length at most `n`. -/
theorem within_spec (ra : ir.annotations.Annotations) (hw : WfAnnotations ra) (n : Usize)
    (a : plan.AnnRef) (xa : Ann) (hrep : AnnRefRep ra a xa) :
    plan.bound.within ra n a ⦃ r => r = true ↔ Ann.Within n.val xa ⦄ := by
  unfold plan.bound.within
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new plan.AnnRef) a (by simp; scalar_tac)
    as ⟨stack, hstack⟩
  refine within_loop_spec ra hw n xa (annSize_ref_le hw hrep) stack [xa] ?_ ?_ ?_
  · rw [hstack]; simp; exact hrep
  · simp [annSizes]
  · simp

end Lemma.Link
