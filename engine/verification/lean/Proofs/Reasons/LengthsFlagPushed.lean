module
public import Proofs.Reasons.LengthsFlagTrail
public import Proofs.Reasons.TypingNoTypeBase
public import Proofs.Reasons.TypingBase

/-! `FlagLengths`: `pushed` builds the scope of the body of a list operator. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem pushed_loop_spec (hp : Platform64) (N : NeedCloneTy) (scope : plan.typing.Scope) (bs : List Ty)
    (hs : List.Forall₂ TyRep scope.binders.val bs) (hbl : bs.length < nameLimit) (binders0 : alloc.vec.Vec ir.syntax.Ty)
    (T0 : Ty) (h0 : List.Forall₂ TyRep binders0.val [T0]) :
    Spec' (plan.lengths_reasons.pushed_loop scope binders0 0#usize)
      (fun v => List.Forall₂ TyRep v.val (T0 :: bs)) := by
  have hlen : scope.binders.val.length = bs.length := hs.length_eq
  unfold plan.lengths_reasons.pushed_loop
  apply loop_spec' (measure := fun (q : alloc.vec.Vec ir.syntax.Ty × Usize) =>
      scope.binders.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ scope.binders.val.length ∧
      List.Forall₂ TyRep q.1.val (T0 :: bs.take q.2.val))
    (post := fun v : alloc.vec.Vec ir.syntax.Ty => List.Forall₂ TyRep v.val (T0 :: bs))
  · rintro ⟨out, i⟩ ⟨hi, ho⟩
    simp only at hi ho ⊢
    unfold plan.lengths_reasons.pushed_loop.body
    by_cases hc : i < alloc.vec.Vec.len scope.binders
    · simp only [hc, ↓reduceIte]
      have hc' : i.val < scope.binders.val.length := (vec_len_lt scope.binders i).mp hc
      rw [vec_index_ok scope.binders i hc']
      simp only [bind_ok]
      have hrel := forall₂_getElem hs hc' (by omega)
      obtain ⟨t1, ht1, hr1⟩ := N _ _ hrel
      rw [ht1]
      simp only [bind_ok]
      have hroom : out.val.length < Usize.max := by
        have := ho.length_eq
        have h2 := usize_max_64 hp
        unfold nameLimit at hbl
        simp only [List.length_cons, List.length_take] at this
        omega
      refine Spec'.bind (Spec'.push out t1 hroom) ?_
      intro out1 hout1
      sstep i2 hi2
      have hi2' : i2.val = i.val + 1 := by scalar_tac
      refine Spec'.of_ok ⟨⟨?_, ?_⟩, ?_⟩
      · show i2.val ≤ scope.binders.val.length
        omega
      · show List.Forall₂ TyRep out1.val (T0 :: bs.take i2.val)
        rw [hout1, hi2', List.take_succ_eq_append_getElem (by omega)]
        have := List.rel_append ho (List.Forall₂.cons hr1 List.Forall₂.nil)
        simpa using this
      · show scope.binders.val.length - i2.val < scope.binders.val.length - i.val
        omega
    · have hc' : ¬ i.val < scope.binders.val.length := fun hh => hc ((vec_len_lt scope.binders i).mpr hh)
      simp only [hc, ↓reduceIte]
      refine Spec'.of_ok ?_
      have : i.val = scope.binders.val.length := by omega
      rw [this, hlen, List.take_length] at ho
      exact ho
  · exact ⟨by simp, by simpa using h0⟩

theorem pushed_spec (hp : Platform64) (Ne : NeedCloneElem) (Nt : NeedCloneTy) (d : Usize) (dl : Nat) (hd : NatRep d dl)
    (scope : plan.typing.Scope) (Γ : Scope) (hs : ScopeRep scope Γ)
    (hbl : Γ.binders.length < nameLimit) (e : ir.syntax.Elem) (E : Elem) (he : ElemRep e E) :
    Spec' (plan.lengths_reasons.pushed d scope e) (fun s =>
      NatRep s.definition dl ∧ List.Forall₂ TyRep s.binders.val (Ty.elem E :: Γ.binders)) := by
  unfold plan.lengths_reasons.pushed
  obtain ⟨e1, he1, hr1⟩ := Ne _ _ he
  rw [he1]
  simp only [bind_ok]
  refine Spec'.bind (Spec'.push (alloc.vec.Vec.new ir.syntax.Ty) (ir.syntax.Ty.Elem e1)
    (by simp [alloc.vec.Vec.new]; have := usize_max_64 hp; omega)) ?_
  intro v hv
  have hv' : List.Forall₂ TyRep v.val [Ty.elem E] := by
    rw [hv]; exact List.Forall₂.cons hr1 List.Forall₂.nil
  refine Spec'.bind (pushed_loop_spec hp Nt scope Γ.binders hs.2 hbl v (Ty.elem E) hv') ?_
  intro v1 hv1
  exact Spec'.of_ok ⟨hd, hv1⟩

end Lemma.Link
