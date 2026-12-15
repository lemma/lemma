module
public import Proofs.Plan.TypingRustForms10

/-! The branches of `Typing.comb` as the functions that the proofs of the forms give. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

variable (P : Program) (Γ : Scope) (x y : Expr)

theorem comb_range (K0 K1 : Ty) : Typing.comb P Γ (.range x y) [K0, K1] = typRange K0 K1 := by
  cases K0 <;> cases K1 <;> simp [Typing.comb, typRange]; rfl

theorem comb_lower (K : Ty) : Typing.comb P Γ (.lower x) [K] = typLower K := by
  cases K with
  | elem e => cases e <;> simp [Typing.comb, typLower]
  | list e => simp [Typing.comb, typLower]
  | keyed s ps => simp [Typing.comb, typLower]

theorem comb_upper (K : Ty) : Typing.comb P Γ (.upper x) [K] = typLower K := by
  cases K with
  | elem e => cases e <;> simp [Typing.comb, typLower]
  | list e => simp [Typing.comb, typLower]
  | keyed s ps => simp [Typing.comb, typLower]

theorem comb_member (K0 K1 : Ty) : Typing.comb P Γ (.member x y) [K0, K1] = typMember K0 K1 := by
  cases K0 <;> cases K1 <;> simp [Typing.comb, typMember]
  rename_i a r
  cases r <;> simp

theorem comb_withList (K : Nat) (KL KB : Ty) (hk : K = 0 ∨ K = 1 ∨ K = 2)
    (e : Expr) (he : (K = 0 → e = .filter x y) ∧ (K = 1 → e = .find x y) ∧
      (K = 2 → e = .any x y ∨ e = .all x y)) :
    Typing.comb P Γ e [KL, KB] = (match Typing.listBase P Γ.definition KL with
      | some e0 => if Typing.check P Γ.definition KB (.elem .boolean) then some (withRes K e0)
        else none
      | none => none) := by
  rcases hk with rfl | rfl | rfl
  · rw [he.1 rfl]
    cases h : Typing.listBase P Γ.definition KL <;> simp [Typing.comb, h, withRes]
  · rw [he.2.1 rfl]
    cases h : Typing.listBase P Γ.definition KL <;> simp [Typing.comb, h, withRes]
  · rcases he.2.2 rfl with rfl | rfl <;>
    cases h : Typing.listBase P Γ.definition KL <;> simp [Typing.comb, h, withRes]

theorem comb_unique (K : Ty) : Typing.comb P Γ (.unique x) [K] = uniqueRes P Γ.definition false K := by
  unfold uniqueRes
  cases h : Typing.listBase P Γ.definition K with
  | none => simp [Typing.comb, h]
  | some e0 =>
    cases h2 : e0.instDefs with
    | none => simp [Typing.comb, h, h2]
    | some s =>
      cases h3 : Typing.keyParts P s <;> simp [Typing.comb, h, h2, h3]

theorem comb_index (K : Ty) : Typing.comb P Γ (.index x) [K] = uniqueRes P Γ.definition true K := by
  unfold uniqueRes
  cases h : Typing.listBase P Γ.definition K with
  | none => simp [Typing.comb, h]
  | some e0 =>
    cases h2 : e0.instDefs with
    | none => simp [Typing.comb, h, h2]
    | some s =>
      cases h3 : Typing.keyParts P s <;> simp [Typing.comb, h, h2, h3]

end Lemma.Link
