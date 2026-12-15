module
public import Proofs.Plan.TypingFormsHead

/-! The tools of the forms: what a least type of a part says, `listBase`, and lists related item by
item. A form is right (`FormOk`) when the heads that type it are exactly the heads above `comb`. -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir
open Classical

/-- The value of a conditional whose condition holds. -/
theorem ite_of {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

/-- `comb` is the least head of `e`: every head is above it, and it is a head. -/
def FormOk (P : Program) (Γ : Scope) (e : Expr) (kids : List Ty) : Prop :=
  (∀ T0, Hd P Γ e T0 → ∃ L, comb P Γ e kids = some L ∧ Ty.Sub L T0) ∧
    (∀ L, comb P Γ e kids = some L → Hd P Γ e L)

/-- What a part typed at `T` has to be: the least type of the part is below `T`. -/
theorem typed_iff_check {P : Program} {Γ : Scope} {p : Expr} {k T : Ty} (hΓ : Scope.WF P Γ)
    (hk : Typed.Least P Γ p k) : Typed P Γ p T ↔ check P Γ.definition k T := by
  constructor
  · intro h
    exact check_of_sub (hk.2 _ h) (Typed.wf h hΓ)
  · rintro (rfl | ⟨hs, hw⟩)
    · exact hk.1
    · exact Typed.sub hk.1 hs hw

/-- A part typed at an element type that is no instance type has that element type as its least
type. -/
theorem least_noInstance {P : Program} {Γ : Scope} {p : Expr} {k : Ty} {E : Elem}
    (hk : Typed.Least P Γ p k) (hE : E.NoInstance) (h : Typed P Γ p (.elem E)) :
    k = .elem E :=
  tySub_elem_noInstance (hk.2 _ h) hE

/-- The part is typed at the element type `E` (no instance type) exactly when its least type is. -/
theorem typed_noInstance_iff {P : Program} {Γ : Scope} {p : Expr} {k : Ty} {E : Elem}
    (hk : Typed.Least P Γ p k) (hE : E.NoInstance) :
    Typed P Γ p (.elem E) ↔ k = .elem E :=
  ⟨least_noInstance hk hE, fun h => h ▸ hk.1⟩

/-- A list operand typed at `list E` has an element type `E0` below `E` that `listBase` finds. -/
theorem listBase_of_typed {P : Program} {Γ : Scope} {l : Expr} {kl : Ty} {E : Elem}
    (hΓ : Scope.WF P Γ) (hk : Typed.Least P Γ l kl) (h : Typed P Γ l (.list E)) :
    ∃ E0, listBase P Γ.definition kl = some E0 ∧ Elem.Sub E0 E ∧ Typed P Γ l (.list E0) := by
  have hw := Typed.wf hk.1 hΓ
  rcases tySub_to_list (hk.2 _ h) with ⟨e, rfl, hs⟩ | ⟨s, ps, rfl, hs⟩
  · exact ⟨e, rfl, hs, hk.1⟩
  · have hwi : Elem.WF P Γ.definition (.inst s) := KeyParts.instWf hw.1 _
    refine ⟨.inst s, ?_, hs, Typed.sub hk.1 (Ty.Sub.keyedList (Elem.Sub.refl _)) hwi⟩
    simp [listBase, hwi]

/-- The operand is typed at the list of the element type that `listBase` finds. -/
theorem typed_of_listBase {P : Program} {Γ : Scope} {l : Expr} {kl : Ty} {E0 : Elem}
    (hk : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0) :
    Typed P Γ l (.list E0) := by
  cases kl with
  | elem e => simp [listBase] at hE
  | list e =>
    simp only [listBase, Option.some.injEq] at hE
    subst hE; exact hk.1
  | keyed s ps =>
    simp only [listBase] at hE
    split at hE
    · rename_i hw
      simp only [Option.some.injEq] at hE
      subst hE
      exact Typed.sub hk.1 (Ty.Sub.keyedList (Elem.Sub.refl _)) hw
    · simp at hE

theorem wf_of_listBase {P : Program} {Γ : Scope} {l : Expr} {kl : Ty} {E0 : Elem}
    (hΓ : Scope.WF P Γ) (hk : Typed.Least P Γ l kl) (hE : listBase P Γ.definition kl = some E0) :
    Elem.WF P Γ.definition E0 :=
  Typed.wf (typed_of_listBase hk hE) hΓ

/-- A body typed with a larger element type as binder is typed with the least one. -/
theorem body_narrow {P : Program} {Γ : Scope} {l b : Expr} {E E0 : Elem} {T : Ty}
    (hΓ : Scope.WF P Γ) (hl : Typed P Γ l (.list E)) (hs : Elem.Sub E0 E)
    (hb : Typed P (Γ.push (.elem E)) b T) : Typed P (Γ.push (.elem E)) b T ∧
      Typed P (Γ.push (.elem E0)) b T := by
  refine ⟨hb, Typed.narrow hb _ (scopeLe_push ?_ hs) (scopeWF_push hΓ (Typed.wf hl hΓ))⟩
  exact scopeLe_refl Γ

/-- Related lists: a statement about every pair of two lists. -/
theorem zip_iff {α β : Type} {R : α → β → Prop} {S : α → β → Prop} {U : α → Prop}
    {as : List α} {ks : List β} (h : List.Forall₂ R as ks)
    (hSU : ∀ a k, R a k → (S a k ↔ U a)) :
    (∀ p ∈ as.zip ks, S p.1 p.2) ↔ ∀ a ∈ as, U a := by
  induction h with
  | nil => simp
  | @cons a k as ks hr _ ih =>
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, ih]
    rw [hSU a k hr]

theorem forall₂_exists {α β : Type} {R : α → β → Prop} (as : List α)
    (h : ∀ a ∈ as, ∃ k, R a k) : ∃ ks, List.Forall₂ R as ks := by
  induction as with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons a as ih =>
    obtain ⟨k, hk⟩ := h a (by simp)
    obtain ⟨ks, hks⟩ := ih fun a ha => h a (by simp [ha])
    exact ⟨k :: ks, List.Forall₂.cons hk hks⟩

theorem forall₂_map_left {α β γ : Type} {R : γ → β → Prop} {g : α → γ} {as : List α} {ks : List β}
    (h : List.Forall₂ R (as.map g) ks) : List.Forall₂ (fun a k => R (g a) k) as ks :=
  List.forall₂_map_left_iff.mp h


theorem forall₂_one {α β : Type} {R : α → β → Prop} {a : α} {ks : List β}
    (h : List.Forall₂ R [a] ks) : ∃ k, ks = [k] ∧ R a k := by
  cases ks with
  | nil => simp at h
  | cons k ks =>
    cases ks with
    | nil => exact ⟨k, rfl, by simpa using h⟩
    | cons _ _ => simp at h

theorem forall₂_two {α β : Type} {R : α → β → Prop} {a b : α} {ks : List β}
    (h : List.Forall₂ R [a, b] ks) : ∃ k1 k2, ks = [k1, k2] ∧ R a k1 ∧ R b k2 := by
  cases ks with
  | nil => simp at h
  | cons k ks =>
    cases ks with
    | nil => simp at h
    | cons k2 ks =>
      cases ks with
      | nil => exact ⟨k, k2, rfl, by simpa using h⟩
      | cons _ _ => simp at h

theorem forall₂_forall_right {α β : Type} {R : α → β → Prop} {Q : β → Prop} {U : α → Prop}
    {as : List α} {ks : List β} (h : List.Forall₂ R as ks)
    (hQU : ∀ a k, R a k → (Q k ↔ U a)) : (∀ k ∈ ks, Q k) ↔ ∀ a ∈ as, U a := by
  induction h with
  | nil => simp
  | @cons a k as ks hr _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp, ih]
    rw [hQU a k hr]

/-- The least types of the parts are element types: they are those of the typing of the parts. -/
theorem typed_zip_of_kids {P : Program} {Γ : Scope} {es : List Expr} {Es : List Elem}
    (h : List.Forall₂ (fun p k => Typed.Least P Γ p k) es (Es.map Ty.elem)) :
    Es.length = es.length ∧ ∀ p ∈ es.zip Es, Typed P Γ p.1 (.elem p.2) := by
  induction Es generalizing es with
  | nil => cases es <;> simp_all
  | cons E Es ih =>
    cases es with
    | nil => simp at h
    | cons e es =>
      simp only [List.map_cons, List.forall₂_cons] at h
      obtain ⟨hl, hr⟩ := ih h.2
      refine ⟨by simp [hl], ?_⟩
      intro p hp
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h.1.1
      · exact hr p hp

theorem kids_of_typed_zip {P : Program} {Γ : Scope} {es : List Expr} {kids : List Ty}
    (h : List.Forall₂ (fun p k => Typed.Least P Γ p k) es kids) (Es : List Elem)
    (hl : Es.length = es.length) (hz : ∀ p ∈ es.zip Es, Typed P Γ p.1 (.elem p.2))
    (hn : ∀ E ∈ Es, E.NoInstance) : kids = Es.map Ty.elem := by
  induction h generalizing Es with
  | nil => cases Es <;> simp_all
  | @cons e k es ks hr _ ih =>
    cases Es with
    | nil => simp at hl
    | cons E Es =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih Es (by simpa using hl) (fun p hp => hz p (by simp [hp])) (fun E' hE => hn E' (by simp [hE]))⟩
      exact least_noInstance hr (hn E (by simp)) (hz (e, E) (by simp))

theorem mapM_elemOf {kids : List Ty} {Es : List Elem} (h : kids.mapM elemOf = some Es) :
    kids = Es.map Ty.elem := by
  induction kids generalizing Es with
  | nil => simp at h; subst h; rfl
  | cons k ks ih =>
    cases k with
    | elem e =>
      simp only [List.mapM_cons, elemOf] at h
      cases h' : ks.mapM elemOf with
      | none => simp [h'] at h
      | some Es' =>
        simp [h'] at h; subst h
        simp [ih h']
    | list _ => simp [elemOf] at h
    | keyed _ _ => simp [elemOf] at h

theorem mapM_elemOf_map (Es : List Elem) : (Es.map Ty.elem).mapM elemOf = some Es := by
  induction Es with
  | nil => rfl
  | cons E Es ih => simp [List.mapM_cons, elemOf, ih]

theorem isArgument_noInstance {E : Elem} (h : E.IsArgument) : E.NoInstance := by
  cases E <;> first | exact h.elim | trivial

end Lemma.Ir.Typing
