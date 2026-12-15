module
public import Proofs.Plan.TypingRustNeeds

/-! `Typer::wf`, `wf_elem`, `check` and `list_base` against `Ty.WF`, `Elem.WF`, `Typing.check` and
`Typing.listBase`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

theorem typ_wf (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) (t : ir.syntax.Ty) {T : Ty}
    {D : Nat} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D) (hT : TyRep t T) :
    Decides (plan.typing.Typer.wf self rp t) (T.WF P D) := by
  unfold plan.typing.Typer.wf
  exact N.tyWf rp ra P A self.definition t D T hI hD hT

theorem typ_wf_elem (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) (e : ir.syntax.Elem)
    {E : Elem} {D : Nat} (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    (hE : ElemRep e E) : Decides (plan.typing.Typer.wf_elem self rp e) (E.WF P D) := by
  unfold plan.typing.Typer.wf_elem
  exact N.elemWf rp ra P A self.definition e D E hI hD hE

theorem check_type_proof (N : TypesNeeds) {rp ra P A} (d : Usize) (h w : ir.syntax.Ty)
    {H W : Ty} {D : Nat} (hI : PlanInputs rp ra P A) (hD : NatRep d D)
    (hH : TyRep h H) (hW : TyRep w W) :
    Decides (plan.typing.check_type rp d h w) (Typing.check P D H W) := by
  unfold plan.typing.check_type
  obtain ⟨b, hb, hbi⟩ := N.sameTy h w H W hH hW
  rw [hb]
  by_cases hbt : b = true
  · subst hbt
    exact ⟨true, by simp, by simp [Typing.check, hbi.mp rfl]⟩
  · obtain ⟨b1, hb1, hb1i⟩ := N.tySub h w H W hH hW
    obtain ⟨b2, hb2, hb2i⟩ := N.tyWf rp ra P A d w D W hI hD hW
    simp only [hbt, hb1]
    by_cases h1 : b1 = true
    · simp only [h1, hb2]
      refine ⟨b2, by simp, ?_⟩
      have : ¬ H = W := fun he => hbt (hbi.mpr he)
      simp [Typing.check, this, hb1i.mp h1, hb2i]
    · simp only [h1]
      refine ⟨false, by simp, ?_⟩
      have : ¬ H = W := fun he => hbt (hbi.mpr he)
      simp only [Bool.false_eq_true, false_iff, Typing.check, this, false_or, not_and]
      exact fun hs => absurd (hb1i.mpr hs) h1

theorem check_proof (N : TypesNeeds) : Typer.Check := by
  intro rp ra P A self h w H W D hI hD hH hW
  exact check_type_proof N self.definition h w hI hD hH hW

theorem typ_spec_ok {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ x, r = .ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, (spec_ok x).mp h⟩
  | vis i k =>
    obtain ⟨e⟩ := i
    have hk : k = PEmpty.elim := funext fun x => nomatch x
    subst hk
    rw [← Result.fail_eq_vis] at h
    simp at h
  | div => simp at h

theorem typ_tyRep_elem {e : ir.syntax.Elem} {T : Ty} (h : TyRep (.Elem e) T) :
    ∃ E, T = .elem E ∧ ElemRep e E := by
  cases T <;> simp_all [TyRep]

theorem typ_tyRep_list {e : ir.syntax.Elem} {T : Ty} (h : TyRep (.List e) T) :
    ∃ E, T = .list E ∧ ElemRep e E := by
  cases T <;> simp_all [TyRep]

theorem typ_tyRep_keyed {s : alloc.vec.Vec Usize} {ps : alloc.vec.Vec ir.syntax.KeyPart} {T : Ty}
    (h : TyRep (.Keyed s ps) T) :
    ∃ s' qs, T = .keyed s' qs ∧ SetRep s s' ∧ List.Forall₂ KeyPartRep ps.val qs := by
  cases T <;> simp_all [TyRep]

/-- `to_vec` of the slice of a `Vec` of ids is that `Vec`. -/
theorem typ_to_vec (v : alloc.vec.Vec Usize) :
    alloc.slice.Slice.to_vec core.clone.CloneUsize (alloc.vec.Vec.deref v) = .ok v := by
  have h := alloc.slice.Slice.to_vec_spec core.clone.CloneUsize (alloc.vec.Vec.deref v)
    (fun x _ => rfl)
  obtain ⟨v', hv', hs⟩ := typ_spec_ok h
  rw [hv']
  congr 1
  apply alloc.vec.Vec.ext
  have := congrArg Slice.val hs
  simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using this.symm

theorem listBase_proof (N : TypesNeeds) : Typer.ListBase := by
  intro rp ra P A self t T D hI hD hT
  unfold plan.typing.Typer.list_base
  cases t with
  | Elem e =>
    obtain ⟨E, rfl, _⟩ := typ_tyRep_elem hT
    exact ⟨none, by simp, by simp [Typing.listBase]⟩
  | List e =>
    obtain ⟨E, rfl, hE⟩ := typ_tyRep_list hT
    obtain ⟨e', he', hr⟩ := N.cloneElem _ _ hE
    refine ⟨some e', ?_, E, hr, by simp [Typing.listBase]⟩
    simp [he']
  | Keyed s ps =>
    obtain ⟨s', qs, rfl, hs, _⟩ := typ_tyRep_keyed hT
    dsimp only
    rw [typ_to_vec]
    obtain ⟨b, hb, hbi⟩ := typ_wf_elem N self (ir.syntax.Elem.Inst s) (E := .inst s') hI hD hs
    simp only [bind_ok, hb]
    by_cases hbt : b = true
    · refine ⟨some (.Inst s), by simp [hbt], .inst s', hs, ?_⟩
      simp [Typing.listBase, hbi.mp hbt]
    · refine ⟨none, by simp [hbt], ?_⟩
      have : ¬ Elem.WF P D (.inst s') := fun h => hbt (hbi.mpr h)
      simp [Typing.listBase, this]

end Lemma.Link
