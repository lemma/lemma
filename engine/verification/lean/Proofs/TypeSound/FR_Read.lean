module
public import Proofs.OccurrenceShape
public import Proofs.TypeSound.Spec2
public import Proofs.TypeSound.Infra
public import Proofs.TypeSound.F_Read

/-! The framing lemma of the forms that read: a member, a binder and a projection. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The place of a member of a well-typed instance is a place of the program in a well-typed frame. -/
theorem framed_member_place (I : Infra) {c : Ctx} {A : Annotations}
    (hs : WellTyped c.prog A) {i : Instance} (hi : InstTy c.prog A i) {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[i.definition]? = some D) (hm : m ∈ D.members) :
    ∃ (d' : Nat) (Γ' : Scope) (a' : Ann),
      FrameTy c.prog A (i.frame m.label) Γ' ∧ Occ c.prog A d' Γ' m.expr a' ∧
      ∃ T', Typed c.prog Γ' m.expr T' :=
  ⟨i.definition, ⟨i.definition, []⟩, A.member i.definition m.label,
    (I.frameOfInstance c.prog A i hi).1 m.label, Occ.member hD hm,
    m.ty, (hs.2.2 i.definition D hD).2.1 m hm |>.2.2.2.1⟩

theorem framedFam_read (I : Infra) : FramedFam Fam.read := by
  intro c A Mi Φ Γ d e a T rs o hfam hyp hocc hP hstep r hr
  have hfd : Φ.instance.definition = Γ.definition := by
    cases hyp.frame with
    | mk _ _ hd _ _ => exact hd
  have hl := hocc.arity (hyp.setup).shaped
  cases hP with
  | name hT =>
    cases hstep with
    | name hD hm h =>
      rename_i D m
      obtain ⟨hmem, hlab⟩ := member_mem_label hm
      simp only [List.mem_singleton] at hr
      subst hr
      subst hlab
      have hi : InstTy c.prog A Φ.instance := by
        cases hyp.frame with
        | mk _ hi _ _ _ => exact hi
      exact framed_member_place I (hyp.setup).typed hi hD hmem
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
        cases hf with
        | ready => simp at hr
        | pending _ =>
          simp only [List.mem_singleton] at hr
          subst hr
          cases hth with
          | pending hf' ho' ht' _ => exact ⟨_, _, _, hf', ho', _, ht'⟩
  | project he hm hw =>
    rename_i e1 l ss
    have hl1 : a.parts.length = 1 := hl
    obtain ⟨ea, hea⟩ := List.length_eq_one_iff.mp hl1
    have hocc' : Occ c.prog A d Γ e1 ea :=
      Occ.part hocc (by rw [hea]; simp [Expr.parts]) (by simp [Expr.bodyOp?])
        (by simp [Expr.IsGiven])
    cases hstep with
    | project he' hD hm' h =>
      rename_i jj Dd mm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨d, Γ, ea, hyp.frame, hocc', _, he⟩
      · have hv := hyp.sound _ _ he' _ _ _ _ hyp.frame hocc' he
        have hv' : ValTy c.prog A Φ (.inst jj) (.elem (.inst _)) := hv
        cases hv' with
        | scalar h => exact h.elim
        | inst hi hs =>
          obtain ⟨hmem, hlab⟩ := member_mem_label hm'
          subst hlab
          exact framed_member_place I (hyp.setup).typed hi hD hmem
    | projectNone he' hn =>
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨d, Γ, ea, hyp.frame, hocc', _, he⟩
  | _ => exact hfam.elim

end Lemma.Ir
