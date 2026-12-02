module
public import Proofs.Plan.RankingNarrow

/-! The witnesses of `Ranked` are what the least type of the operand says: the sets of a unit and the
elements of a keyed operand are those of the least type (`Ranked.unit`, `Ranked.keyed`), and the
element type of a body, which `Ranked.body` chooses, is decided at the least one, because what
`Ranked` asks of it is easier the smaller it is. -/

@[expose] public section

namespace Lemma.Ir

open Lemma.Ir.Typing

variable {P : Program}

/-- `plan::ranking::list_element`, in the Lean: the element type of a list that an operand of the
least type `t` is used as: the element of a list, and the instances of a table with keys. -/
def rkListElem : Ty → Option Elem
  | .list e => some e
  | .keyed s _ => some (.inst s)
  | .elem _ => none

/-- A least type that is a list or a table with keys types the operand as a list of the element
that `rkListElem` says. -/
theorem rkP_typed_listElem {Γ : Scope} {x : Expr} {T0 : Ty} {E0 : Elem}
    (hΓ : Scope.WF P Γ) (hL : Typed.Least P Γ x T0) (h : rkListElem T0 = some E0) :
    Typed P Γ x (.list E0) := by
  cases T0 with
  | elem e => simp [rkListElem] at h
  | list e =>
    simp only [rkListElem, Option.some.injEq] at h
    subst h
    exact hL.1
  | keyed s ps =>
    simp only [rkListElem, Option.some.injEq] at h
    subst h
    have hw := Typed.wf hL.1 hΓ
    exact Typed.sub hL.1 (Ty.Sub.keyedList (Elem.Sub.refl _)) (KeyParts.instWf hw.1 Γ.definition)

/-- The least element type of an operand is what `rkListElem` says of its least type, and an
operand whose least type `rkListElem` says nothing of has none. -/
theorem rkP_leastElem {Γ : Scope} {l : Expr} {T0 : Ty} (hΓ : Scope.WF P Γ)
    (hL : Typed.Least P Γ l T0) :
    (∀ E0, rkListElem T0 = some E0 → Typed.LeastElem P Γ l E0) ∧
      (rkListElem T0 = none → ∀ E0, ¬ Typed.LeastElem P Γ l E0) := by
  refine ⟨fun E0 h => ⟨rkP_typed_listElem hΓ hL h, fun E' hE' => ?_⟩, fun h E0 hE => ?_⟩
  · rcases tySub_to_list (hL.2 _ hE') with ⟨e, rfl, hs⟩ | ⟨s, ps, rfl, hs⟩
    · simp only [rkListElem, Option.some.injEq] at h
      subst h; exact hs
    · simp only [rkListElem, Option.some.injEq] at h
      subst h; exact hs
  · rcases tySub_to_list (hL.2 _ hE.1) with ⟨e, rfl, hs⟩ | ⟨s, ps, rfl, hs⟩
    · simp [rkListElem] at h
    · simp [rkListElem] at h

/-- The element type of a body is decided at the least one. -/
theorem rkP_body_witness {Γ : Scope} {l : Expr} {T0 : Ty} (hΓ : Scope.WF P Γ)
    (hL : Typed.Least P Γ l T0) {Φ : Elem → Prop}
    (hΦ : ∀ E E', Elem.Sub E E' → Typed P Γ l (.list E) → Typed P Γ l (.list E') → Φ E' → Φ E) :
    (∃ E, Typed P Γ l (.list E) ∧ Φ E) ↔ ∃ E0, rkListElem T0 = some E0 ∧ Φ E0 := by
  constructor
  · rintro ⟨E, hE, hΦE⟩
    rcases tySub_to_list (hL.2 _ hE) with ⟨e, rfl, hs⟩ | ⟨s, ps, rfl, hs⟩
    · exact ⟨e, rfl, hΦ e E hs hL.1 hE hΦE⟩
    · have h0 := rkP_typed_listElem hΓ hL (E0 := .inst s) rfl
      exact ⟨.inst s, rfl, hΦ _ E hs h0 hE hΦE⟩
  · rintro ⟨E0, h, hΦE⟩
    exact ⟨E0, rkP_typed_listElem hΓ hL h, hΦE⟩

/-- The elements of a keyed operand are those of its least element type, which `rkListElem` says of
its least type. -/
theorem rkP_keyed_witness {Γ : Scope} {x : Expr} {T0 : Ty} (hΓ : Scope.WF P Γ)
    (hL : Typed.Least P Γ x T0) {K : Finset Nat → Prop} :
    (∃ (E : Elem) (s : Finset Nat), Typed.LeastElem P Γ x E ∧ E.instDefs = some s ∧ K s) ↔
      ∃ (E0 : Elem) (s0 : Finset Nat), rkListElem T0 = some E0 ∧ E0.instDefs = some s0 ∧ K s0 := by
  obtain ⟨hk, hn⟩ := rkP_leastElem hΓ hL
  constructor
  · rintro ⟨E, s, hE, hs, hKs⟩
    cases h : rkListElem T0 with
    | none => exact (hn h E hE).elim
    | some E0 =>
      obtain rfl := Typed.leastElem_unique (hk E0 h) hE
      exact ⟨E0, s, rfl, hs, hKs⟩
  · rintro ⟨E0, s0, h, hs, hKs⟩
    exact ⟨E0, s0, hk E0 h, hs, hKs⟩

/-- The sets of definitions of the instances of a unit factor are those of its least type. -/
theorem rkP_unit_witness {Γ : Scope} {x : Expr} {T0 : Ty}
    (hL : Typed.Least P Γ x T0) {K : Finset Nat → Prop} :
    (∃ s, (∃ E, Typed.Least P Γ x (.elem E) ∧ E.instDefs = some s) ∧ K s) ↔
      ∃ s0, T0.instDefs = some s0 ∧ K s0 := by
  constructor
  · rintro ⟨s, ⟨E, hE, hs⟩, hKs⟩
    obtain rfl := least_unique hL hE
    exact ⟨s, hs, hKs⟩
  · rintro ⟨s0, h, hKs⟩
    cases T0 with
    | elem e => exact ⟨s0, ⟨e, hL, h⟩, hKs⟩
    | list e => simp [Ty.instDefs] at h
    | keyed s ps => simp [Ty.instDefs] at h

end Lemma.Ir
