module
public import Proofs.Plan.TypesWf5

/-! Package PT-T: `Decide.tySub`, with `elem_sub` the Rust of `Elem.Sub`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The cases of `Elem.Sub`. -/
def Tt_ElemSub : Elem → Elem → Prop
  | .inst a, .inst b => a ⊆ b
  | .row d, .inst b => d ∈ b
  | x, y => x = y

theorem Tt_elemSub_iff (x y : Elem) : Elem.Sub x y ↔ Tt_ElemSub x y := by
  constructor
  · intro h
    cases h with
    | refl => cases x <;> simp [Tt_ElemSub]
    | inst h => exact h
    | row h => exact h
  · intro h
    cases x <;> cases y <;> simp only [Tt_ElemSub] at h <;> 
      first
      | exact Elem.Sub.refl _
      | exact Elem.Sub.inst h
      | exact Elem.Sub.row h
      | (cases h; exact Elem.Sub.refl _)
      | (exfalso; cases h)

/-- The cases of `Ty.Sub`. -/
def Tt_TySub : Ty → Ty → Prop
  | .elem x, .elem y => Elem.Sub x y
  | .list x, .list y => Elem.Sub x y
  | .keyed a ps, .keyed b qs => ps = qs ∧ a ⊆ b
  | .keyed a _, .list e => Elem.Sub (.inst a) e
  | _, _ => False

theorem Tt_tySub_iff (T U : Ty) : Ty.Sub T U ↔ Tt_TySub T U := by
  constructor
  · intro h
    cases h with
    | refl =>
      cases T with
      | elem x => exact Elem.Sub.refl x
      | list x => exact Elem.Sub.refl x
      | keyed a ps => exact ⟨rfl, Finset.Subset.refl a⟩
    | elem h => exact h
    | list h => exact h
    | keyed h => exact ⟨rfl, h⟩
    | keyedList h => exact h
  · intro h
    cases T <;> cases U <;> simp only [Tt_TySub] at h
    · exact Ty.Sub.elem h
    · exact Ty.Sub.list h
    · exact Ty.Sub.keyedList h
    · obtain ⟨hp, hs⟩ := h
      subst hp
      exact Ty.Sub.keyed hs

theorem Tt_spec_dec {r : Result Bool} {p : Prop} (h : Decides r p) : r ⦃ b => b = true ↔ p ⦄ := by
  obtain ⟨b, hr, hb⟩ := h
  rw [hr]
  exact (spec_ok b).mpr hb

theorem Tt_elem_sub_same (a b : ir.syntax.Elem)
    (h1 : ∀ x y, ¬ (a = .Inst x ∧ b = .Inst y)) (h2 : ∀ d y, ¬ (a = .Row d ∧ b = .Inst y)) :
    plan.types.elem_sub a b = ir.syntax.same_elem a b := by
  cases a <;> cases b <;> first
    | (exfalso; exact h1 _ _ ⟨rfl, rfl⟩)
    | (exfalso; exact h2 _ _ ⟨rfl, rfl⟩)
    | simp [plan.types.elem_sub]

theorem Tt_elem_sub {a b : ir.syntax.Elem} {E F : Elem} (ha : ElemRep a E) (hb : ElemRep b F) :
    plan.types.elem_sub a b ⦃ r => r = true ↔ Elem.Sub E F ⦄ := by
  rw [Tt_elemSub_iff]
  by_cases hi : ∃ x y, a = .Inst x ∧ b = .Inst y
  · obtain ⟨x, y, rfl, rfl⟩ := hi
    cases E <;> simp only [ElemRep] at ha
    cases F <;> simp only [ElemRep] at hb
    simp only [plan.types.elem_sub]
    exact Tt_spec_dec (TypesIsSubset_proof x y _ _ ha hb)
  by_cases hr : ∃ d y, a = .Row d ∧ b = .Inst y
  · obtain ⟨d, y, rfl, rfl⟩ := hr
    cases E <;> simp only [ElemRep] at ha
    cases F <;> simp only [ElemRep] at hb
    simp only [plan.types.elem_sub]
    exact Tt_spec_dec (TypesContains_proof y _ d _ hb ha)
  push Not at hi hr
  rw [Tt_elem_sub_same a b (fun x y h => hi x y h.1 h.2) (fun d y h => hr d y h.1 h.2)]
  refine spec_mono (Tt_same_elem a b) ?_
  intro r hr'
  rw [hr', Tt_elem_inj ha hb]
  have hn1 : ∀ x y, ¬ (E = .inst x ∧ F = .inst y) := by
    rintro x y ⟨rfl, rfl⟩
    cases a <;> simp only [ElemRep] at ha
    cases b <;> simp only [ElemRep] at hb
    exact hi _ _ rfl rfl
  have hn2 : ∀ d y, ¬ (E = .row d ∧ F = .inst y) := by
    rintro d y ⟨rfl, rfl⟩
    cases a <;> simp only [ElemRep] at ha
    cases b <;> simp only [ElemRep] at hb
    exact hr _ _ rfl rfl
  cases E <;> cases F <;> simp_all [Tt_ElemSub]

theorem tySub_proof : Decide.tySub := by
  intro a b T U ha hb
  refine Tt_decides ?_
  rw [Tt_tySub_iff]
  cases a <;> cases T <;> simp only [TyRep] at ha
  all_goals cases b <;> cases U <;> simp only [TyRep] at hb
  · unfold plan.types.ty_sub
    exact Tt_elem_sub ha hb
  · simp [plan.types.ty_sub, Tt_TySub]
  · simp [plan.types.ty_sub, Tt_TySub]
  · simp [plan.types.ty_sub, Tt_TySub]
  · unfold plan.types.ty_sub
    exact Tt_elem_sub ha hb
  · simp [plan.types.ty_sub, Tt_TySub]
  · simp [plan.types.ty_sub, Tt_TySub]
  · rename_i x ps A P' e F
    unfold plan.types.ty_sub
    simp only
    rw [Tt_to_vec core.clone.CloneUsize Tt_clone_usize x]
    simp only [Std.bind_ok]
    exact Tt_elem_sub (a := .Inst x) (E := .inst A) ha.1 hb
  · rename_i x ps A P' y qs B Q'
    unfold plan.types.ty_sub
    simp only
    obtain ⟨b1, hb1, hb1'⟩ := TypesSameKeyParts_proof (alloc.vec.Vec.deref ps)
      (alloc.vec.Vec.deref qs) P' Q' (by simpa [alloc.vec.Vec.deref] using ha.2)
      (by simpa [alloc.vec.Vec.deref] using hb.2)
    rw [hb1]
    simp only [Std.bind_ok]
    by_cases hb2 : b1 = true
    · simp only [hb2, ↓reduceIte]
      have hsub := TypesIsSubset_proof x y A B ha.1 hb.1
      refine spec_mono (Tt_spec_dec hsub) ?_
      intro r hr
      rw [hr, Tt_TySub]
      exact ⟨fun h => ⟨hb1'.mp hb2, h⟩, fun h => h.2⟩
    · have : (if b1 = true then plan.types.is_subset x.deref y.deref else ok false) = ok false := by
        simp [hb2]
      rw [this, spec_ok]
      simp only [Tt_TySub, Bool.false_eq_true, false_iff]
      intro h
      exact hb2 (hb1'.mpr h.1)

end Lemma.Link
