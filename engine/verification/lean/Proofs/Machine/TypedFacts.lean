module
public import Proofs.Machine.Claimed
public import Proofs.TypeSound.Main5
public import Proofs.Cover.Main
public import Proofs.Machine.Found
public import Proofs.Common

/-! The two premises of the machine that type soundness gives: the amounts of an answer
have dimensions within the bound (`hDB`), and the instances inside the values of an answer have a
definition in the program (`hTF`). -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Ir Lemma.Link

open Classical

/-- A number that is typed is within the limit of exact arithmetic (`Typed.number`). -/
theorem typed_number_fits {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (h : Typed P Γ e T) :
    ∀ q, e = .number q → Fits q := by
  induction h with
  | sub _ _ _ ih => exact ih
  | number hf =>
    intro q hq
    cases hq
    exact hf
  | _ =>
    intro q hq
    cases hq

/-- `NumsFit` for an answer of a planned program: its places are typed. -/
theorem numsFit_answer {c : Ctx} {A : Annotations} (hS : Setup c A)
    {es : List Entry} (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    NumsFit es := by
  intro e he q hq
  rcases framed_all' hS hA hall e he with ⟨d, Γ, a, -, -, T, hT⟩ | ⟨m, u, j, hp, -⟩
  · exact typed_number_fits hT q hq
  · rw [hp] at hq
    cases hq

/-- An expression that occurs in a program is an expression of the program, or the `sizeOf` of a
unit. -/
theorem occ_hasExpr {P : Program} {A : Annotations} {d : Nat} {Γ : Scope}
    {e : Expr} {a : Ann} (h : Occ P A d Γ e a) :
    P.HasExpr e ∨ ∃ m u, e = .sizeOf m u := by
  induction h with
  | member hD hm =>
    exact Or.inl ⟨_, List.mem_of_getElem? hD, Or.inl ⟨_, hm, Relation.ReflTransGen.refl⟩⟩
  | size hD ht hr =>
    exact Or.inl ⟨_, List.mem_of_getElem? hD, Or.inr ⟨_, ht, _, hr, Or.inl Relation.ReflTransGen.refl⟩⟩
  | sizeOf hD ht hr => exact Or.inr ⟨_, _, rfl⟩
  | part ho hp hn hg ih =>
    have hp' := (List.of_mem_zip hp).1
    rcases ih with ih | ⟨m, u, rfl⟩
    · exact Or.inl (Lemma.Ir.hasExpr_part ih hp')
    · simp [Expr.parts] at hp'
  | operand ho hb hp ih =>
    rcases ih with ih | ⟨m, u, rfl⟩
    · exact Or.inl (Lemma.Ir.hasExpr_part ih (by rw [Expr.parts_of_bodyOp hb]; simp))
    · simp [Expr.bodyOp?] at hb
  | body ho hb hp hT hb' ih =>
    rcases ih with ih | ⟨m, u, rfl⟩
    · exact Or.inl (Lemma.Ir.hasExpr_part ih (by rw [Expr.parts_of_bodyOp hb]; simp))
    · simp [Expr.bodyOp?] at hb
  | fallback ho hp ih =>
    have hp' := (List.of_mem_zip hp).1
    exact Or.inl (Lemma.Ir.hasExpr_part (ih.resolve_right (by rintro ⟨m, u, h⟩; cases h)) hp')

/-- Every place of an answer of a planned program is an expression of the program, or the `sizeOf`
of a unit. -/
def PlacesInProgram (c : Ctx) (E : List Entry) : Prop :=
  ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u

theorem placesInProgram_answer {c : Ctx} {A : Annotations} (hS : Setup c A)
    {es : List Entry} (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    PlacesInProgram c es := by
  intro e he
  rcases framed_all' hS hA hall e he with ⟨d, Γ, a, -, ho, -⟩ | ⟨m, u, j, hp, -⟩
  · exact occ_hasExpr ho
  · exact Or.inr ⟨m, u, by rw [hp]⟩

/-- A value is made of instances of defined definitions: the instances inside it. -/
def InstDefinedIn (c : Ctx) (w : Value) : Prop :=
  ∀ j, Inside w (.inst j) → ∃ D, c.prog.definitions[j.definition]? = some D

/-- What a value is made of has a type, of a well-formed type. -/
theorem inside_valty {P : Program} {A : Annotations} {D : Nat} {v w : Value} (hin : Inside v w) :
    ∀ {Φ : Frame} {T : Ty}, ValTy P A Φ v T → T.WF P D →
      ∃ (Φ' : Frame) (T' : Ty), ValTy P A Φ' w T' ∧ T'.WF P D := by
  induction hin with
  | refl => intro Φ T h hw; exact ⟨Φ, T, h, hw⟩
  | ready h ht hr ih =>
    intro Φ T hv hw
    obtain ⟨Φ', T', h', hw'⟩ := ih hv hw
    cases h' with
    | list hth =>
      have := hth _ ht
      rw [hr] at this
      cases this with
      | ready hv' => exact ⟨_, _, hv', hw'⟩
    | scalar h => exact h.elim
  | row h hr ih =>
    intro Φ T hv hw
    obtain ⟨Φ', T', h', hw'⟩ := ih hv hw
    cases h' with
    | keyed hd ho hi hs hk =>
      refine ⟨Φ', .elem (.inst _), .inst (hi _ hr) (hs _ hr), ?_⟩
      exact ⟨hw'.1.1, fun d hd => by
        obtain ⟨_, hD, -, -⟩ := hw'.1.2 d hd
        exact (List.getElem?_eq_some_iff.mp hD).1⟩
    | keyedList hi hs =>
      exact ⟨Φ', .elem (.inst _), .inst (hi _ hr) (hs _ hr), hw'⟩
    | scalar h => exact h.elim

/-- Every instance inside a value of a type of a well-formed type is of a definition of the program. -/
theorem instDefined_of_valty {c : Ctx} {A : Annotations} {Φ : Frame} {w : Value} {D : Nat}
    {T : Ty} (h : ValTy c.prog A Φ w T) (hw : T.WF c.prog D) :
    InstDefinedIn c w := by
  intro j hj
  obtain ⟨Φ', T', h', hw'⟩ := inside_valty (D := D) hj h hw
  have hlt : j.definition < c.prog.definitions.length := by
    cases h' with
    | inst hi hs => exact hw'.2 _ hs
    | row hi hd hr => rw [hd]; exact hw'.2
    | scalar h => exact h.elim
  exact ⟨c.prog.definitions[j.definition], List.getElem?_eq_getElem hlt⟩

/-- `hTF` of the machine, for the answers of a planned program that are swept or read later. -/
theorem instDefined_answer {c : Ctx} {A : Annotations} (hS : Setup c A) :
    ∀ es : List Entry, IsAnswer c es → ClaimedSwept c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w := by
  intro es hA hcl e he w ho
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  obtain ⟨Φ, D, T, hv, hw⟩ := Lemma.F1.f1_entry_valty hS hA (fun i e h => (hcl i e h).imp_left swept_placedIn) i
    es[i] (List.getElem?_eq_getElem hi) w ho
  exact instDefined_of_valty hv hw

end Lemma.Machine
