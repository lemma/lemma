module
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.P_InstanceAt
public import Proofs.TypeSound.Infra

/-! The local soundness lemma for the forms that read: a member, a binder and a projection. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem callee_not_row (T : Ty) : ¬ ∃ D, T.callee = .elem (.row D) ∨ T.callee = .list (.row D) := by
  rintro ⟨D, h | h⟩ <;> cases T with
  | elem e => cases e <;> simp_all [Ty.callee]
  | list e => cases e <;> simp_all [Ty.callee]
  | keyed s ps => simp [Ty.callee] at h

theorem ty_sub_callee (T : Ty) : Ty.Sub T T.callee := by
  cases T with
  | elem e =>
    cases e with
    | row d => exact Ty.Sub.elem (Elem.Sub.row (Finset.mem_singleton_self d))
    | _ => exact Ty.Sub.refl _
  | list e =>
    cases e with
    | row d => exact Ty.Sub.list (Elem.Sub.row (Finset.mem_singleton_self d))
    | _ => exact Ty.Sub.refl _
  | keyed s ps => exact Ty.Sub.refl _

theorem member_mem_label {D : Definition} {l : Nat} {m : MemberDecl} (h : D.member l = some m) :
    m ∈ D.members ∧ m.label = l := by
  unfold Definition.member at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem soundFam_read (I : Infra) : SoundFam Fam.read := by
  intro c A Mi Φ Γ d e a T rs o hfam hyp hocc hP hstep
  have hdef : Γ.definition = d := I.occDefinition _ _ _ _ _ _ hocc
  have hfd : Φ.instance.definition = Γ.definition := by
    cases hyp.frame with
    | mk _ _ hd _ _ => exact hd
  have setup := hyp.setup
  cases hP with
  | name hT =>
    cases hstep with
    | name hD hm h =>
      rename_i D m
      obtain ⟨hmem, hlab⟩ := member_mem_label hm
      have hTm : m.ty = T := by
        rw [← hfd] at hT
        simpa [Program.memberTy, hD, hm] using hT
      have hi : InstTy c.prog A Φ.instance := by
        cases hyp.frame with
        | mk _ hi _ _ _ => exact hi
      have key := memberOutcomeTy setup.typed hyp.sound I.frameOfInstance hi hD hmem (hlab ▸ h)
      rw [hTm] at key
      cases o with
      | val v =>
        have hv : ValTy c.prog A (Φ.instance.frame m.label) v T := key
        exact I.valTyFrame.1 c.prog A (Φ.instance.frame m.label) Φ v T (Or.inl rfl) hv
      | violation S hS => trivial
  | binder hT =>
    cases hstep with
    | binder ht hf =>
      rename_i k t
      have hfr := hyp.frame
      cases hfr with
      | mk hw hi hd hlen hb =>
        have hth : ThunkTy c.prog A Φ t T :=
          hb (t, T) (by
            rw [List.mem_iff_getElem?]
            exact ⟨k, by simp [List.getElem?_zip_eq_some, ht, hT]⟩)
        exact I.forcesTyped c A Mi Φ t T rs o hyp.sound hf hth
  | project he hm hw =>
    rename_i e1 l ss
    have hl1 : a.parts.length = 1 := hocc.arity setup.shaped
    obtain ⟨ea, hea⟩ := List.length_eq_one_iff.mp hl1
    have hocc' : Occ c.prog A d Γ e1 ea :=
      Occ.part hocc (by rw [hea]; simp [Expr.parts]) (by simp [Expr.bodyOp?])
        (by simp [Expr.IsGiven])
    cases hstep with
    | project he' hD hm' h =>
      rename_i jj Dd mm
      have hv := hyp.sound _ _ he' _ _ _ _ hyp.frame hocc' he
      have hv' : ValTy c.prog A Φ (.inst jj) (.elem (.inst _)) := hv
      cases hv' with
      | scalar h => exact h.elim
      | inst hi hs =>
        obtain ⟨T', hT', hsub⟩ := hm _ hs
        obtain ⟨hmem, hlab⟩ := member_mem_label hm'
        have hty : mm.ty = T' := by simpa [Program.memberTy, hD, hm'] using hT'
        have key := memberOutcomeTy setup.typed hyp.sound I.frameOfInstance hi hD hmem (hlab ▸ h)
        rw [hty] at key
        cases o with
        | val v =>
          have h1 := I.valTySub.1 _ _ _ _ _ _ key (ty_sub_callee T')
          have h2 := I.valTyFrame.1 c.prog A (jj.frame mm.label) Φ v T'.callee
            (Or.inr (callee_not_row T')) h1
          exact I.valTySub.1 _ _ _ _ _ _ h2 hsub
        | violation S hS => trivial
    | projectNone he' hn =>
      have hv := hyp.sound _ _ he' _ _ _ _ hyp.frame hocc' he
      cases o with
      | val v => exact absurd rfl (hn v)
      | violation S hS => trivial
  | _ => exact hfam.elim

end Lemma.Ir
