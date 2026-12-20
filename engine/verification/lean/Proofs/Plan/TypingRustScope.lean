module
public import Proofs.Plan.TypingRustMeasures

/-! `Typer::binder_scope` and `Typer::binder` against `Γ.binders[k]?`, for a scope id that stands
for the binders `bs` (`ScopeIdRep`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

theorem typ_scope_zero {nodes : List plan.typing.ScopeNode} {bs : List Ty}
    (h : ScopeIdRep nodes 0 bs) : bs = [] := by
  cases h with
  | nil => rfl
  | cons hid => omega

theorem typ_scope_succ {nodes : List plan.typing.ScopeNode} {id : Nat} {bs : List Ty}
    (h : ScopeIdRep nodes id bs) (hid : id ≠ 0) :
    ∃ n T bs', nodes[id - 1]? = some n ∧ TyRep n.ty T ∧ ScopeIdRep nodes n.parent.val bs' ∧
      bs = T :: bs' := by
  cases h with
  | nil => exact absurd rfl hid
  | cons _ h1 h2 h3 => exact ⟨_, _, _, h1, h2, h3, rfl⟩

theorem typ_binder_scope_loop (self : plan.typing.Typer) (k : Usize) (scope : Usize)
    (bs : List Ty) (h : ScopeIdRep self.scopes.val scope.val bs) :
    plan.typing.Typer.binder_scope_loop self k scope 0#usize ⦃ r =>
      ScopeIdRep self.scopes.val r.val (bs.drop k.val) ⦄ := by
  unfold plan.typing.Typer.binder_scope_loop plan.typing.Typer.binder_scope_loop.body
  apply loop.spec_decr_nat (measure := fun (q : Usize × Usize) => k.val - q.2.val)
    (inv := fun q => q.2.val ≤ k.val ∧ ScopeIdRep self.scopes.val q.1.val (bs.drop q.2.val))
  · rintro ⟨id, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    split_ifs with hik hid
    · have hid' : id.val ≠ 0 := by
        intro h0
        have : id = 0#usize := UScalar.eq_of_val_eq (by simpa using h0)
        simp [this] at hid
      obtain ⟨n, T, bs', hn, hT, hp, hbs⟩ := typ_scope_succ hr hid'
      step as ⟨i1, hi1⟩
      have hlt : i1.val < self.scopes.val.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hn; simp at hn
      step as ⟨sn, hsn⟩
      step as ⟨i2, hi2⟩
      have hsn' : sn = n := by
        rw [← hi1, List.getElem?_eq_getElem hlt] at hn
        rw [hsn]; exact Option.some.inj hn
      subst hsn'
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi2]
      have : bs.drop (i.val + 1) = bs' := by
        rw [show bs.drop (i.val + 1) = (bs.drop i.val).drop 1 by simp [List.drop_drop], hbs]; rfl
      rw [this]; exact hp
    · simp only [spec_ok]
      have hid0 : id.val = 0 := by
        by_contra hne
        apply hid
        have : id ≠ 0#usize := fun e => hne (by simp [e])
        simpa using this
      have hnil := typ_scope_zero (hid0 ▸ hr)
      have : bs.length ≤ i.val := by
        have := congrArg List.length hnil; simp at this; omega
      rw [List.drop_of_length_le (by omega)]
      rw [hid0]; exact ScopeIdRep.nil
    · simp only [spec_ok]
      have : i.val = k.val := by scalar_tac
      rw [← this]; exact hr
  · exact ⟨by simp, by simpa using h⟩

theorem typ_binder_spec (N : TypesNeeds) (self : plan.typing.Typer) (scope k : Usize)
    (bs : List Ty) (h : ScopeIdRep self.scopes.val scope.val bs) :
    plan.typing.Typer.binder self scope k ⦃ r => OptRep TyRep r bs[k.val]? ⦄ := by
  unfold plan.typing.Typer.binder plan.typing.Typer.binder_scope
  refine spec_bind (typ_binder_scope_loop self k scope bs h) ?_
  intro id hr
  by_cases h0 : id = 0#usize
  · subst h0
    have := typ_scope_zero hr
    have h2 : bs.length ≤ k.val := by
      have := congrArg List.length this; simp at this; omega
    simp [List.getElem?_eq_none h2, OptRep]
  · have hne : id.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
    obtain ⟨n, T, bs', hn, hT, hp, hbs⟩ := typ_scope_succ hr hne
    have hb : (bs.drop k.val)[0]? = some T := by rw [hbs]; rfl
    have hk : bs[k.val]? = some T := by simpa [List.getElem?_drop] using hb
    have hlt : id.val - 1 < self.scopes.val.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hn; simp at hn
    have hb0 : (id != 0#usize) = true := by simpa using h0
    simp only [hb0, ↓reduceIte]
    step as ⟨i, hi⟩
    step as ⟨sn, hsn⟩
    have hsn' : sn = n := by
      have h3 : self.scopes.val[i.val]? = some sn := by
        rw [hsn]; exact List.getElem?_eq_getElem (by omega)
      rw [hi] at h3; exact Option.some.inj (h3.symm.trans hn)
    subst hsn'
    obtain ⟨t, ht, htr⟩ := N.cloneTy _ _ hT
    rw [ht]
    simp only [bind_ok, spec_ok]
    rw [hk]; exact htr

theorem typ_binder (N : TypesNeeds) (self : plan.typing.Typer) (scope k : Usize) (bs : List Ty)
    (h : ScopeIdRep self.scopes.val scope.val bs) :
    ∃ r, plan.typing.Typer.binder self scope k = .ok r ∧ OptRep TyRep r bs[k.val]? :=
  Lemma.Proofs.spec_imp_exists (typ_binder_spec N self scope k bs h)

end Lemma.Link
