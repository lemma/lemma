module
public import Proofs.Plan.TypingFormsParts

/-! `PrincipalTypes`: every typed expression has a least type, by induction on the size of the
expression (the parts are typed, so they have one, and `comb` is the least type of an expression of
the least types of its parts). -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir
open Classical

theorem parts_sizeOf_lt {e p : Expr} (hp : p ∈ e.parts) : sizeOf p < sizeOf e := by
  cases e with
  | given l fb =>
    simp only [Expr.parts, Option.mem_toList] at hp
    subst hp; first | (simp; done) | (simp; omega)
  | apply f n args =>
    simp only [Expr.parts, List.mem_map] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    have := List.sizeOf_lt_of_mem ha
    obtain ⟨x, y⟩ := a
    simp at this ⊢; omega
  | unit fs =>
    simp only [Expr.parts, List.mem_map] at hp
    obtain ⟨f, hf, rfl⟩ := hp
    have := List.sizeOf_lt_of_mem hf
    obtain ⟨x, y, z, w⟩ := f
    simp at this ⊢; omega
  | choose d bs T =>
    simp only [Expr.parts, List.mem_cons, List.mem_flatMap,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ⟨b, hb, rfl | rfl⟩
    · simp; omega
    · have := List.sizeOf_lt_of_mem hb
      obtain ⟨x, y⟩ := b
      simp at this ⊢; omega
    · have := List.sizeOf_lt_of_mem hb
      obtain ⟨x, y⟩ := b
      simp at this ⊢; omega
  | boolean _ | number _ | text _ | self | name _ | binder _ | sizeOf _ _ =>
    simp [Expr.parts] at hp
  | project e _ _ _ | lower e | upper e | first e | last e | unique e | index e =>
    simp only [Expr.parts, List.mem_singleton] at hp; subst hp; first | (simp; done) | (simp; omega)
  | range a b | member a b | append a b | map a b | filter a b | sort a b _ | find a b
  | any a b | all a b | sum a b _ | product a b | top a b =>
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp <;> omega
  | prim _ es | and es | or es | violate _ es _ | list es _ =>
    have := List.sizeOf_lt_of_mem hp
    simp only [Expr.parts] at hp
    have := List.sizeOf_lt_of_mem hp
    simp; omega
  | lookup t ks =>
    simp only [Expr.parts, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp; omega
    · have := List.sizeOf_lt_of_mem hp
      simp; omega

theorem bodyOp_mem {e l b : Expr} (h : e.bodyOp? = some (l, b)) : l ∈ e.parts ∧ b ∈ e.parts := by
  cases e <;> simp_all [Expr.bodyOp?, Expr.parts]

theorem principal_aux (n : Nat) : ∀ (P : Program) (Γ : Scope) (e : Expr) (T : Ty),
    sizeOf e = n → Scope.WF P Γ → Typed P Γ e T → ∃ L, Typed.Least P Γ e L := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P Γ e T hn hΓ h
    obtain ⟨T0, h0, _⟩ := Typed.hd h
    have finish : ∀ kids, KidTys P Γ e kids → ∃ L, Typed.Least P Γ e L := fun kids hk => by
      obtain ⟨L, hL, _⟩ := (comb_iff hΓ hk T).mp h
      exact ⟨L, (combCorrect_proof P Γ e kids hΓ hk).1 L hL⟩
    cases hb : e.bodyOp? with
    | none =>
      have hpt := hd_parts h0 hb
      obtain ⟨kids, hkids⟩ := forall₂_exists (R := fun p k => Typed.Least P Γ p k) e.parts
        (fun p hp => by
          obtain ⟨T', hT'⟩ := hpt p hp
          exact ih _ (hn ▸ parts_sizeOf_lt hp) P Γ p T' rfl hΓ hT')
      exact finish kids (KidTys.parts hb hkids)
    | some lb =>
      obtain ⟨l, b⟩ := lb
      obtain ⟨E, T', h1, h2⟩ := hd_body h0 hb
      obtain ⟨hlm, hbm⟩ := bodyOp_mem hb
      obtain ⟨kl, hkl⟩ := ih _ (hn ▸ parts_sizeOf_lt hlm) P Γ l _ rfl hΓ h1
      obtain ⟨E0, hE0, _, _⟩ := listBase_of_typed hΓ hkl h1
      obtain ⟨_, h3⟩ := body_facts hΓ hkl hE0 h1 h2
      obtain ⟨kb, hkb⟩ := ih _ (hn ▸ parts_sizeOf_lt hbm) P (Γ.push (.elem E0)) b _ rfl
        (scopeWF_body hΓ hkl hE0) h3
      exact finish [kl, kb] (KidTys.body hb hkl hE0 hkb)

theorem principalTypes_proof : PrincipalTypes := by
  intro P Γ e T hΓ h
  exact principal_aux _ P Γ e T rfl hΓ h

end Lemma.Ir.Typing
