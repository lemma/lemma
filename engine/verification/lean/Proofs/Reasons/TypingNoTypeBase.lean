module
public import Proofs.Reasons.TypingSpecs
public import Proofs.Plan.TypingMachineMain

/-! The small functions of the walk of `no_type_paths`: `copy_binders` and `push_child`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Proofs

namespace Lemma.Link

/-- `copy_binders` copies the binders. -/
theorem copy_binders_spec (N : NeedCloneTy) (s : Slice ir.syntax.Ty) (bs : List Ty)
    (h : List.Forall₂ TyRep s.val bs) :
    Spec' (plan.typing_reasons.copy_binders s) (fun v => List.Forall₂ TyRep v.val bs) := by
  have hlen : s.val.length = bs.length := h.length_eq
  unfold plan.typing_reasons.copy_binders plan.typing_reasons.copy_binders_loop
  apply loop_spec' (measure := fun (q : alloc.vec.Vec ir.syntax.Ty × Usize) => s.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.val.length ∧ List.Forall₂ TyRep q.1.val (bs.take q.2.val))
    (post := fun v : alloc.vec.Vec ir.syntax.Ty => List.Forall₂ TyRep v.val bs)
  · rintro ⟨out, i⟩ ⟨hi, ho⟩
    simp only at hi ho ⊢
    unfold plan.typing_reasons.copy_binders_loop.body
    by_cases hc : i < Slice.len s
    · simp only [hc, ↓reduceIte]
      have hc' : i.val < s.val.length := (slice_len_lt s i).mp hc
      have ht : Slice.index_usize s i = ok s.val[i.val] := slice_at i (List.getElem?_eq_getElem hc')
      rw [ht]
      simp only [bind_ok]
      have hrel := forall₂_getElem h hc' (by omega)
      obtain ⟨t1, ht1, hr1⟩ := N _ _ hrel
      rw [ht1]
      simp only [bind_ok]
      have hroom : out.val.length < Usize.max := by
        have := ho.length_eq
        have h2 := s.property
        simp only [List.length_take] at this
        omega
      refine Spec'.bind (Spec'.push out t1 hroom) ?_
      intro out1 hout1
      sstep i2 hi2
      have hi2' : i2.val = i.val + 1 := by scalar_tac
      refine Spec'.of_ok ⟨⟨?_, ?_⟩, ?_⟩
      · show i2.val ≤ s.val.length
        omega
      · show List.Forall₂ TyRep out1.val (bs.take i2.val)
        rw [hout1, hi2', List.take_succ_eq_append_getElem (by omega)]
        exact List.rel_append ho (List.Forall₂.cons hr1 List.Forall₂.nil)
      · show s.val.length - i2.val < s.val.length - i.val
        omega
    · have hc' : ¬ i.val < s.val.length := fun hh => hc ((slice_len_lt s i).mpr hh)
      simp only [hc, ↓reduceIte]
      refine Spec'.of_ok ?_
      have : i.val = s.val.length := by omega
      rw [this, hlen, List.take_length] at ho
      exact ho
  · exact ⟨by simp, by simp⟩

end Lemma.Link

namespace Lemma.Link

/-- A pending sub-expression stands for an item with its path: the expression, the binders of the
scope, the definition of the scope, the path and the bit. -/
def PendRep (rp : ir.program.Program) (dl : Nat) (pd : plan.typing_reasons.Pending)
    (x : TItem × List Nat) : Prop :=
  ExprRep rp.exprs.nodes.val pd.expr.val x.1.e ∧ List.Forall₂ TyRep pd.binders.val x.1.Γ.binders ∧
    x.1.Γ.definition = dl ∧ IndexPathRep pd.path x.2 ∧ pd.alive = x.1.alive

/-- `push_child` appends the part with the path of the parent and the index. -/
theorem push_child_spec (stack : alloc.vec.Vec plan.typing_reasons.Pending) («from» i part : Usize)
    (binders : alloc.vec.Vec ir.syntax.Ty) (alive : Bool) (pd : plan.typing_reasons.Pending)
    (hpd : stack.val[«from».val]? = some pd) (hs : stack.val.length < Usize.max)
    (hp : pd.path.val.length < Usize.max) :
    Spec' (plan.typing_reasons.push_child stack «from» i part binders alive) (fun s' =>
      ∃ path : alloc.vec.Vec Usize, path.val = pd.path.val ++ [i] ∧
        s'.val = stack.val ++ [({ expr := part, binders, path, alive } :
          plan.typing_reasons.Pending)]) := by
  unfold plan.typing_reasons.push_child
  rw [alloc.vec.Vec.index_slice_index]
  have h1 : alloc.vec.Vec.index_usize stack «from» = ok pd := vec_idx _ hpd
  rw [h1]
  simp only [bind_ok]
  obtain ⟨v, hv, hvv⟩ := Lemma.Proofs.spec_imp_exists (to_vec_usize_spec (alloc.vec.Vec.deref pd.path))
  rw [hv]
  simp only [bind_ok]
  have hvl : v.val = pd.path.val := by rw [hvv, Lemma.Proofs.deref_val]
  have hvl' : v.val.length = pd.path.val.length := by rw [hvl]
  refine Spec'.bind (Spec'.push v i (by omega)) ?_
  intro path hpath
  exact Spec'.mono (Spec'.push stack _ hs) (fun s' hs' => ⟨path, by rw [hpath, hvl], hs'⟩)

end Lemma.Link
