module
public import Proofs.Plan.TypingFormsD

/-! `comb` is the least head: `append` (the join of element types) and `lookup`. -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir
open Classical

variable {P : Program} {Γ : Scope}

theorem zip_ps {α β γ : Type} {R : α → β → Prop} {U : α → γ → Prop} {S : β → γ → Prop}
    {as : List α} {ks : List β} (ps : List γ) (h : List.Forall₂ R as ks)
    (hUS : ∀ a k q, R a k → (U a q ↔ S k q)) :
    (∀ p ∈ as.zip ps, U p.1 p.2) ↔ ∀ p ∈ ks.zip ps, S p.1 p.2 := by
  induction h generalizing ps with
  | nil => simp
  | @cons a k as ks hr _ ih =>
    cases ps with
    | nil => simp
    | cons q ps =>
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, ih ps]
      rw [hUS a k q hr]

theorem formOk_lookup (hΓ : Scope.WF P Γ) (t : Expr) (ks : List Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) (t :: ks) kids) :
    FormOk P Γ (.lookup t ks) kids := by
  obtain ⟨kt, kks, hr, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp hk
  have hlen := hrest.length_eq
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨s, ps, ha, hl, hz, hw, rfl⟩ := h
    obtain ⟨s0, rfl, hss⟩ := tySub_to_keyed (hr.2 _ ha)
    have hwk := Typed.wf hr.1 hΓ
    have hz' := (zip_ps (U := fun e q => Typed P Γ e (.elem q.elem))
      (S := fun k q => check P Γ.definition k (.elem q.elem)) ps hrest
      (fun a k q hr' => typed_iff_check hΓ hr')).mp hz
    refine ⟨_, ?_, Ty.Sub.elem (Elem.Sub.inst hss)⟩
    simp only [comb]
    rw [ite_of ⟨⟨by omega, hz'⟩, KeyParts.instWf hwk.1 Γ.definition⟩]
  · rcases kt with a | _ | ⟨s, ps⟩
    · simp [comb] at h
    · simp [comb] at h
    · simp only [comb] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        have hl2 := hc.1.1
        refine ⟨s, ps, hr.1, by omega, ?_, hc.2, rfl⟩
        exact (zip_ps (U := fun e q => Typed P Γ e (.elem q.elem))
          (S := fun k q => check P Γ.definition k (.elem q.elem)) ps hrest
          (fun a k q hr' => typed_iff_check hΓ hr')).mpr hc.1.2
      · simp at h

/-! ### The join of element types -/

theorem join_least {D : Nat} {ea eb E : Elem} (hs1 : Elem.Sub ea E) (hs2 : Elem.Sub eb E)
    (hE : Elem.WF P D E) (ha : Elem.WF P D ea) :
    ∃ e, joinElems P D ea eb = some e ∧ Elem.WF P D e ∧ Elem.Sub e E := by
  cases E with
  | inst b =>
    obtain ⟨x, hx, hxb⟩ := instDefs_sub hs1 rfl
    obtain ⟨y, hy, hyb⟩ := instDefs_sub hs2 rfl
    by_cases hc : (∃ d, ea = .row d ∧ eb = .row d) ∧ Elem.WF P D ea
    · exact ⟨ea, by simp [joinElems, hx, hy, hc], ha, hs1⟩
    · have hne : (x ∪ y).Nonempty := (wf_instDefs_nonempty ha hx).mono Finset.subset_union_left
      refine ⟨.inst (x ∪ y), by simp [joinElems, hx, hy, hc, hne], ⟨hne, ?_⟩,
        Elem.Sub.inst (Finset.union_subset hxb hyb)⟩
      intro d hd
      exact hE.2 d ((Finset.union_subset hxb hyb) hd)
  | row d =>
    cases hs1
    cases hs2
    exact ⟨_, by simp [joinElems, Elem.instDefs, ha], ha, Elem.Sub.refl _⟩
  | boolean =>
    cases hs1; cases hs2; exact ⟨_, by simp [joinElems, Elem.instDefs], hE, Elem.Sub.refl _⟩
  | number =>
    cases hs1; cases hs2; exact ⟨_, by simp [joinElems, Elem.instDefs], hE, Elem.Sub.refl _⟩
  | text =>
    cases hs1; cases hs2; exact ⟨_, by simp [joinElems, Elem.instDefs], hE, Elem.Sub.refl _⟩
  | measure m =>
    cases hs1; cases hs2; exact ⟨_, by simp [joinElems, Elem.instDefs], hE, Elem.Sub.refl _⟩
  | range r =>
    cases hs1; cases hs2; exact ⟨_, by simp [joinElems, Elem.instDefs], hE, Elem.Sub.refl _⟩

theorem join_sound {D : Nat} {ea eb e : Elem} (h : joinElems P D ea eb = some e) :
    Elem.Sub ea e ∧ Elem.Sub eb e := by
  cases hx : ea.instDefs with
  | none =>
    cases hy : eb.instDefs with
    | none =>
      simp only [joinElems, hx, hy] at h
      split at h
      · rename_i heq
        simp only [Option.some.injEq] at h; subst h; subst heq
        exact ⟨Elem.Sub.refl _, Elem.Sub.refl _⟩
      · simp at h
    | some y => simp [joinElems, hx, hy] at h
  | some x =>
    cases hy : eb.instDefs with
    | none => simp [joinElems, hx, hy] at h
    | some y =>
      simp only [joinElems, hx, hy] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨⟨d, rfl, rfl⟩, _⟩ := hc
        exact ⟨Elem.Sub.refl _, Elem.Sub.refl _⟩
      · split at h
        · simp only [Option.some.injEq] at h; subst h
          exact ⟨sub_inst_of_instDefs hx Finset.subset_union_left,
            sub_inst_of_instDefs hy Finset.subset_union_right⟩
        · simp at h

theorem formOk_append (hΓ : Scope.WF P Γ) (a b : Expr) (kids : List Ty)
    (hk : List.Forall₂ (fun p k => Typed.Least P Γ p k) [a, b] kids) :
    FormOk P Γ (.append a b) kids := by
  obtain ⟨ka, kb, rfl, h1, h2⟩ := forall₂_two hk
  refine ⟨fun T0 h => ?_, fun L h => ?_⟩
  · obtain ⟨E, ha, hb, hw, rfl⟩ := h
    obtain ⟨Ea, hEa, hsa, _⟩ := listBase_of_typed hΓ h1 ha
    obtain ⟨Eb, hEb, hsb, _⟩ := listBase_of_typed hΓ h2 hb
    obtain ⟨e, hj, hwe, hse⟩ := join_least hsa hsb hw (wf_of_listBase hΓ h1 hEa)
    refine ⟨_, ?_, Ty.Sub.list hse⟩
    simp only [comb, appendTy, hEa, hEb, hj]
    rw [ite_of hwe]
  · simp only [comb, appendTy] at h
    cases hEa : listBase P Γ.definition ka with
    | none => simp [hEa] at h
    | some Ea =>
      cases hEb : listBase P Γ.definition kb with
      | none => simp [hEa, hEb] at h
      | some Eb =>
        cases hj : joinElems P Γ.definition Ea Eb with
        | none => simp [hEa, hEb, hj] at h
        | some e =>
          simp only [hEa, hEb, hj] at h
          split at h
          · rename_i hwe
            simp only [Option.some.injEq] at h; subst h
            obtain ⟨s1, s2⟩ := join_sound hj
            refine ⟨e, Typed.sub (typed_of_listBase h1 hEa) (Ty.Sub.list s1) hwe,
              Typed.sub (typed_of_listBase h2 hEb) (Ty.Sub.list s2) hwe, hwe, rfl⟩
          · simp at h

end Lemma.Ir.Typing
