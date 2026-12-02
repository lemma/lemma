module
public import Specification.Link.Typing

/-! Subsumption is transitive, and every type of a typed expression is well formed (the first steps of
`PrincipalTypes`, `Specification/Link/Typing.lean`). -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir

theorem elemSub_trans {a b c : Elem} (h : Elem.Sub a b) (h' : Elem.Sub b c) : Elem.Sub a c := by
  cases h with
  | refl => exact h'
  | inst h1 =>
    cases h' with
    | refl => exact Elem.Sub.inst h1
    | inst h2 => exact Elem.Sub.inst (h1.trans h2)
  | row h1 =>
    cases h' with
    | refl => exact Elem.Sub.row h1
    | inst h2 => exact Elem.Sub.row (h2 h1)

theorem tySub_trans {a b c : Ty} (h : Ty.Sub a b) (h' : Ty.Sub b c) : Ty.Sub a c := by
  cases h with
  | refl => exact h'
  | elem h1 =>
    cases h' with
    | refl => exact Ty.Sub.elem h1
    | elem h2 => exact Ty.Sub.elem (elemSub_trans h1 h2)
  | list h1 =>
    cases h' with
    | refl => exact Ty.Sub.list h1
    | list h2 => exact Ty.Sub.list (elemSub_trans h1 h2)
  | keyed h1 =>
    cases h' with
    | refl => exact Ty.Sub.keyed h1
    | keyed h2 => exact Ty.Sub.keyed (h1.trans h2)
    | keyedList h2 => exact Ty.Sub.keyedList (elemSub_trans (Elem.Sub.inst h1) h2)
  | keyedList h1 =>
    cases h' with
    | refl => exact Ty.Sub.keyedList h1
    | list h2 => exact Ty.Sub.keyedList (elemSub_trans h1 h2)

/-- Only an element type that is no instance type is below itself alone. -/
theorem elemSub_noInstance {a b : Elem} (h : Elem.Sub a b) (hb : b.NoInstance) : a = b := by
  cases h with
  | refl => rfl
  | inst _ => exact hb.elim
  | row _ => exact hb.elim

theorem tySub_elem_noInstance {k : Ty} {b : Elem} (h : Ty.Sub k (.elem b)) (hb : b.NoInstance) :
    k = .elem b := by
  cases h with
  | refl => rfl
  | elem h => rw [elemSub_noInstance h hb]

theorem tySub_to_list {k : Ty} {E : Elem} (h : Ty.Sub k (.list E)) :
    (∃ e, k = .list e ∧ Elem.Sub e E) ∨ (∃ s ps, k = .keyed s ps ∧ Elem.Sub (.inst s) E) := by
  cases h with
  | refl => exact Or.inl ⟨E, rfl, Elem.Sub.refl _⟩
  | list h => exact Or.inl ⟨_, rfl, h⟩
  | keyedList h => exact Or.inr ⟨_, _, rfl, h⟩

theorem tySub_to_keyed {k : Ty} {s : Finset Nat} {ps : List KeyPart} (h : Ty.Sub k (.keyed s ps)) :
    ∃ s0, k = .keyed s0 ps ∧ s0 ⊆ s := by
  cases h with
  | refl => exact ⟨s, rfl, subset_rfl⟩
  | keyed h => exact ⟨_, rfl, h⟩

theorem check_refl (P : Program) (D : Nat) (T : Ty) : check P D T T := Or.inl rfl

theorem check_of_sub {P : Program} {D : Nat} {L T : Ty} (h : Ty.Sub L T) (hw : Ty.WF P D T) :
    check P D L T := Or.inr ⟨h, hw⟩

theorem check_sub {P : Program} {D : Nat} {L T : Ty} (h : check P D L T) : Ty.Sub L T := by
  rcases h with rfl | ⟨h, _⟩
  · exact Ty.Sub.refl _
  · exact h

theorem check_of_sub_wf {P : Program} {D : Nat} {L T : Ty} (h : Ty.Sub L T) (hw : Ty.WF P D T) :
    check P D L T := Or.inr ⟨h, hw⟩

theorem check_trans {P : Program} {D : Nat} {L M T : Ty} (h : check P D L M) (h' : Ty.Sub M T)
    (hw : Ty.WF P D T) : check P D L T :=
  Or.inr ⟨tySub_trans (check_sub h) h', hw⟩

theorem elemWf_range {P : Program} {D : Nat} (r : RangeOf) :
    Elem.WF P D r.elem ↔ Elem.WF P D (.range r) := by
  cases r <;> rfl

/-- The definitions of a table with keys are a non-empty set of definitions of the program. -/
theorem KeyParts.instWf {P : Program} {s : Finset Nat} {ps : List KeyPart} (h : KeyParts P s ps)
    (D : Nat) : Elem.WF P D (.inst s) :=
  ⟨h.1, fun d hd => by
    obtain ⟨_, hD, -, -⟩ := h.2 d hd
    exact (List.getElem?_eq_some_iff.mp hD).1⟩

theorem scopeWF_push {P : Program} {Γ : Scope} (h : Scope.WF P Γ) {E : Elem}
    (hE : Elem.WF P Γ.definition E) : Scope.WF P (Γ.push (.elem E)) := by
  intro T hT
  rcases List.mem_cons.mp hT with rfl | hT
  · exact hE
  · exact h T hT

/-- Every type of a typed expression is well formed. -/
theorem Typed.wf {P : Program} {Γ : Scope} {e : Expr} {T : Ty}
    (h : Typed P Γ e T) : Scope.WF P Γ → Ty.WF P Γ.definition T := by
  induction h with
  | sub _ _ hw _ => intro _; exact hw
  | boolean => intro _; trivial
  | number => intro _; trivial
  | text => intro _; trivial
  | given _ hw _ => intro _; exact hw
  | name _ hw => intro _; exact hw
  | binder hb => intro hΓ; exact hΓ _ (List.mem_of_getElem? hb)
  | self hw => intro _; exact hw
  | project _ _ hw _ => intro _; exact hw
  | apply _ _ hw => intro _; exact hw
  | unit _ _ _ _ _ _ _ hw => intro _; exact hw
  | prim _ _ _ hw => intro _; exact hw
  | range _ _ ihl _ =>
    intro hΓ
    exact (elemWf_range _).mp (ihl hΓ)
  | lower _ ih => intro hΓ; exact (elemWf_range _).mpr (ih hΓ)
  | upper _ ih => intro hΓ; exact (elemWf_range _).mpr (ih hΓ)
  | member => intro _; trivial
  | and => intro _; trivial
  | or => intro _; trivial
  | choose _ _ _ hw => intro _; exact hw
  | violate _ _ _ hw => intro _; exact hw
  | list _ hw => intro _; exact hw
  | append _ _ hw _ _ => intro _; exact hw
  | map _ _ ihl ihb =>
    intro hΓ
    exact ihb (scopeWF_push hΓ (ihl hΓ))
  | filter _ _ ihl _ => intro hΓ; exact ihl hΓ
  | sort _ _ _ ihl _ => intro hΓ; exact ihl hΓ
  | find _ _ ihl _ => intro hΓ; exact ihl hΓ
  | any => intro _; trivial
  | all => intro _; trivial
  | sum _ _ _ hw _ _ => intro _; exact hw
  | product _ _ hT _ _ =>
    intro _
    rcases hT with rfl | rfl <;> trivial
  | top _ _ ihl _ => intro hΓ; exact ihl hΓ
  | first _ ih => intro hΓ; exact ih hΓ
  | last _ ih => intro hΓ; exact ih hΓ
  | unique => intro _; trivial
  | index _ _ _ hw _ => intro _; exact hw
  | lookup _ _ _ hw _ _ => intro _; exact hw

end Lemma.Ir.Typing
