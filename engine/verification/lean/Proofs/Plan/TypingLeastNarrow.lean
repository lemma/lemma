module
public import Proofs.Plan.TypingNarrowPrincipal
public import Proofs.Plan.TypingMachineCount

/-! The least element types that `Ranked.unit` and `Ranked.keyed` ask (`Ranking.lean` 73, 96): an
expression typed at an element type has a least type, an element type below it, and so in a scope
below; the definitions of an element type below another are among those of the other. -/

@[expose] public section

namespace Lemma.Ir

open Lemma.Ir.Typing

/-- `listBase` of the least type of an operand is its least element type. -/
theorem Typed.leastElem_of_listBase {P : Program} {Γ : Scope} {l : Expr} {kl : Ty} {E0 : Elem}
    (hΓ : Scope.WF P Γ) (hk : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0) :
    Typed.LeastElem P Γ l E0 := by
  refine ⟨typed_of_listBase hk hE, fun E' h' => ?_⟩
  obtain ⟨E1, h1, h2, _⟩ := listBase_of_typed hΓ hk h'
  rw [hE] at h1
  cases h1
  exact h2

/-- An operand typed at some list has a least element type, and `listBase` finds it. -/
theorem Typed.exists_leastElem {P : Program} {Γ : Scope} {l : Expr} {E : Elem}
    (hΓ : Scope.WF P Γ) (h : Typed P Γ l (.list E)) :
    ∃ kl E0, Typed.Least P Γ l kl ∧ listBase P Γ.definition kl = some E0 ∧
      Typed.LeastElem P Γ l E0 := by
  obtain ⟨kl, hk⟩ := principalTypes_proof P Γ l _ hΓ h
  obtain ⟨E0, hE0, _, _⟩ := listBase_of_typed hΓ hk h
  exact ⟨kl, E0, hk, hE0, Typed.leastElem_of_listBase hΓ hk hE0⟩

theorem rkP_elemSub_instDefs {e E : Elem} {s : Finset Nat} (h : Elem.Sub e E)
    (hs : E.instDefs = some s) : ∃ s0, e.instDefs = some s0 ∧ s0 ⊆ s := by
  cases h with
  | refl => exact ⟨s, hs, subset_rfl⟩
  | inst h =>
    simp only [Elem.instDefs, Option.some.injEq] at hs
    subst hs
    exact ⟨_, rfl, h⟩
  | row h =>
    simp only [Elem.instDefs, Option.some.injEq] at hs
    subst hs
    exact ⟨{_}, rfl, Finset.singleton_subset_iff.mpr h⟩

/-- The least element type is unique. -/
theorem Typed.leastElem_unique {P : Program} {Γ : Scope} {l : Expr} {E0 E1 : Elem}
    (h0 : Typed.LeastElem P Γ l E0) (h1 : Typed.LeastElem P Γ l E1) : E0 = E1 :=
  Typing.elemSub_antisymm (h0.2 _ h1.1) (h1.2 _ h0.1)

end Lemma.Ir

namespace Lemma.Ir.Typing

open Lemma.Ir

/-- An expression typed at an element type has a least type, an element type below it. -/
theorem Typed.least_of_elem {P : Program} {Γ : Scope} {x : Expr} {E : Elem}
    (hΓ : Scope.WF P Γ) (h : Typed P Γ x (.elem E)) :
    ∃ E', Typed.Least P Γ x (.elem E') ∧ Elem.Sub E' E := by
  obtain ⟨L, hL⟩ := principalTypes_proof P Γ x _ hΓ h
  have hs := hL.2 _ h
  cases hs with
  | refl => exact ⟨E, hL, Elem.Sub.refl E⟩
  | elem h' => exact ⟨_, hL, h'⟩

/-- An expression typed at an element type with definitions has a least type, an element type
whose definitions are among them. -/
theorem Typed.least_instDefs {P : Program} {Γ : Scope} {x : Expr} {E : Elem} {s : Finset Nat}
    (hΓ : Scope.WF P Γ) (h : Typed P Γ x (.elem E)) (hs : E.instDefs = some s) :
    ∃ E' s', Typed.Least P Γ x (.elem E') ∧ E'.instDefs = some s' ∧ s' ⊆ s := by
  obtain ⟨E', hL, hsub⟩ := Typed.least_of_elem hΓ h
  obtain ⟨s', hs', hss⟩ := Lemma.Ir.rkP_elemSub_instDefs hsub hs
  exact ⟨E', s', hL, hs', hss⟩

/-- An operand typed at a list of an element type with definitions has a least element type, whose
definitions are among them. -/
theorem Typed.leastElem_instDefs {P : Program} {Γ : Scope} {x : Expr} {E : Elem} {s : Finset Nat}
    (hΓ : Scope.WF P Γ) (h : Typed P Γ x (.list E)) (hs : E.instDefs = some s) :
    ∃ E' s', Typed.LeastElem P Γ x E' ∧ E'.instDefs = some s' ∧ s' ⊆ s := by
  obtain ⟨_, E0, _, _, h0⟩ := Lemma.Ir.Typed.exists_leastElem hΓ h
  obtain ⟨s', hs', hss⟩ := Lemma.Ir.rkP_elemSub_instDefs (h0.2 E h) hs
  exact ⟨E0, s', h0, hs', hss⟩

/-- A property of each element of a list with some witness is one of a list of witnesses, element by
element. -/
theorem zip_choice {α β : Type} (Q : α → β → Prop) :
    ∀ fs : List α, (∀ f ∈ fs, ∃ s, Q f s) →
      ∃ ss : List β, ss.length = fs.length ∧ ∀ p ∈ fs.zip ss, Q p.1 p.2
  | [], _ => ⟨[], rfl, by simp⟩
  | f :: fs, h => by
    rw [List.forall_mem_cons] at h
    obtain ⟨s, hs⟩ := h.1
    obtain ⟨ss, hl, hss⟩ := zip_choice Q fs h.2
    refine ⟨s :: ss, by simp [hl], ?_⟩
    simp only [List.zip_cons_cons, List.forall_mem_cons]
    exact ⟨hs, hss⟩

/-- The converse: a list of witnesses, element by element, gives each element one. -/
theorem zip_choice_of {α β : Type} (Q : α → β → Prop) :
    ∀ (fs : List α) (ss : List β), ss.length = fs.length → (∀ p ∈ fs.zip ss, Q p.1 p.2) →
      ∀ f ∈ fs, ∃ s, Q f s
  | [], _, _, _ => by simp
  | _ :: _, [], hl, _ => by simp at hl
  | f :: fs, s :: ss, hl, h => by
    simp only [List.zip_cons_cons, List.forall_mem_cons] at h
    rw [List.forall_mem_cons]
    exact ⟨⟨s, h.1⟩, zip_choice_of Q fs ss (by simpa using hl) h.2⟩

end Lemma.Ir.Typing
