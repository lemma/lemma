module
public import Proofs.Plan.TypingFormsMain

/-! `PartsFail`: a typed expression has typed parts, and a typed list operator has a list operand and
a typed body in the scope of the least element type of its operand. -/

@[expose] public section

namespace Lemma.Ir.Typing

open Lemma.Ir
open Classical

variable {P : Program} {Γ : Scope}

theorem exists_mem_zip {α β : Type} {l : List α} {l' : List β} (h : l.length = l'.length) {a : α}
    (ha : a ∈ l) : ∃ b, (a, b) ∈ l.zip l' := by
  induction l generalizing l' with
  | nil => simp at ha
  | cons x l ih =>
    cases l' with
    | nil => simp at h
    | cons y l' =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, by simp⟩
      · obtain ⟨b, hb⟩ := ih (by simpa using h) ha
        exact ⟨b, by simp [hb]⟩

/-- The parts of an expression with no body that a head types are typed. -/
theorem hd_parts {e : Expr} {T0 : Ty} (h : Hd P Γ e T0) (hn : e.bodyOp? = none) :
    ∀ p ∈ e.parts, ∃ T, Typed P Γ p T := by
  intro p hp
  cases e with
  | boolean _ | number _ | text _ | name _ | binder _ | self | sizeOf _ _ =>
    simp [Expr.parts] at hp
  | given l fb =>
    obtain ⟨_, _, h3⟩ := h
    simp only [Expr.parts, Option.mem_toList] at hp
    exact ⟨_, h3 p hp⟩
  | project e l s T =>
    obtain ⟨h1, _⟩ := h
    simp only [Expr.parts, List.mem_singleton] at hp; subst hp; exact ⟨_, h1⟩
  | apply f n args =>
    obtain ⟨h1, h2, _⟩ := h
    simp only [Expr.parts, List.mem_map] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨⟨T, hT⟩, _⟩ := h1 a ha
    exact ⟨T, h2 a ha T hT⟩
  | unit fs =>
    obtain ⟨_, _, ⟨ss, hl, h4, _⟩, _⟩ := h
    simp only [Expr.parts, List.mem_map] at hp
    obtain ⟨f, hf, rfl⟩ := hp
    obtain ⟨s, hs⟩ := exists_mem_zip hl.symm hf
    exact ⟨_, h4 _ hs⟩
  | prim op es =>
    obtain ⟨ts, E, hl, hts, _⟩ := h
    simp only [Expr.parts] at hp
    obtain ⟨t, ht⟩ := exists_mem_zip hl hp
    exact ⟨_, hts _ ht⟩
  | range lo hi =>
    obtain ⟨r, h1, h2, _⟩ := h
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [⟨_, h1⟩, ⟨_, h2⟩]
  | isVeto e =>
    obtain ⟨r, h1, _⟩ := h
    simp only [Expr.parts, List.mem_singleton] at hp; subst hp; exact ⟨_, h1⟩
  | lower e =>
    obtain ⟨r, h1, _⟩ := h
    simp only [Expr.parts, List.mem_singleton] at hp; subst hp; exact ⟨_, h1⟩
  | upper e =>
    obtain ⟨r, h1, _⟩ := h
    simp only [Expr.parts, List.mem_singleton] at hp; subst hp; exact ⟨_, h1⟩
  | member x r =>
    obtain ⟨r, h1, h2, _⟩ := h
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [⟨_, h1⟩, ⟨_, h2⟩]
  | and es =>
    obtain ⟨h1, _⟩ := h
    exact ⟨_, h1 p hp⟩
  | or es =>
    obtain ⟨h1, _⟩ := h
    exact ⟨_, h1 p hp⟩
  | choose d bs T =>
    obtain ⟨h1, h2, h3, _⟩ := h
    simp only [Expr.parts, List.mem_cons, List.mem_flatMap,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ⟨b, hb, rfl | rfl⟩
    · exact ⟨_, h1⟩
    · exact ⟨_, h2 b hb⟩
    · exact ⟨_, h3 b hb⟩
  | violate g es T =>
    obtain ⟨⟨Es, hl, hz, _⟩, _⟩ := h
    simp only [Expr.parts] at hp
    obtain ⟨t, ht⟩ := exists_mem_zip hl.symm hp
    exact ⟨_, hz _ ht⟩
  | list es E =>
    obtain ⟨h1, _⟩ := h
    exact ⟨_, h1 p hp⟩
  | append a b =>
    obtain ⟨E, h1, h2, _⟩ := h
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [⟨_, h1⟩, ⟨_, h2⟩]
  | top l c =>
    obtain ⟨E, h1, h2, _⟩ := h
    simp only [Expr.parts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [⟨_, h1⟩, ⟨_, h2⟩]
  | first l =>
    obtain ⟨E, h1, _⟩ := h
    simp only [Expr.parts, List.mem_singleton] at hp; subst hp; exact ⟨_, h1⟩
  | last l =>
    obtain ⟨E, h1, _⟩ := h
    simp only [Expr.parts, List.mem_singleton] at hp; subst hp; exact ⟨_, h1⟩
  | unique l =>
    obtain ⟨E, s, ps, h1, _⟩ := h
    simp only [Expr.parts, List.mem_singleton] at hp; subst hp; exact ⟨_, h1⟩
  | index l =>
    obtain ⟨E, s, ps, h1, _⟩ := h
    simp only [Expr.parts, List.mem_singleton] at hp; subst hp; exact ⟨_, h1⟩
  | lookup t ks =>
    obtain ⟨s, ps, h1, hl, hz, _⟩ := h
    simp only [Expr.parts, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨_, h1⟩
    · obtain ⟨q, hq⟩ := exists_mem_zip hl hp
      exact ⟨_, hz _ hq⟩
  | map l b | filter l b | sort l b _ | find l b | any l b | all l b | sum l b _ | product l b =>
    simp [Expr.bodyOp?] at hn

/-- A head of a list operator with a body types its operand as a list and its body. -/
theorem hd_body {e : Expr} {T0 : Ty} (h : Hd P Γ e T0) {l b : Expr} (hb : e.bodyOp? = some (l, b)) :
    ∃ E T', Typed P Γ l (.list E) ∧ Typed P (Γ.push (.elem E)) b T' := by
  cases e with
  | map l' b' =>
    obtain ⟨E, E', h1, h2, _⟩ := h
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb; exact ⟨E, _, h1, h2⟩
  | filter l' b' =>
    obtain ⟨E, h1, h2, _⟩ := h
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb; exact ⟨E, _, h1, h2⟩
  | sort l' b' d =>
    obtain ⟨E, K, h1, h2, _⟩ := h
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb; exact ⟨E, _, h1, h2⟩
  | find l' b' =>
    obtain ⟨E, h1, h2, _⟩ := h
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb; exact ⟨E, _, h1, h2⟩
  | any l' b' =>
    obtain ⟨E, h1, h2, _⟩ := h
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb; exact ⟨E, _, h1, h2⟩
  | all l' b' =>
    obtain ⟨E, h1, h2, _⟩ := h
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb; exact ⟨E, _, h1, h2⟩
  | sum l' b' T =>
    obtain ⟨E, h1, h2, _⟩ := h
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb; exact ⟨E, _, h1, h2⟩
  | product l' b' =>
    obtain ⟨E, T, h1, h2, _⟩ := h
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb; exact ⟨E, _, h1, h2⟩
  | _ => simp [Expr.bodyOp?] at hb

theorem partsFail_proof : PartsFail := by
  intro P Γ e hΓ
  refine ⟨fun hn p hp hp' T hT => ?_, fun l b hb => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨T0, h0, _⟩ := Typed.hd hT
    obtain ⟨T', hT'⟩ := hd_parts h0 hn p hp
    exact hp' T' hT'
  · intro hl T hT
    obtain ⟨T0, h0, _⟩ := Typed.hd hT
    obtain ⟨E, T', h1, _⟩ := hd_body h0 hb
    exact hl _ h1
  · intro kl hkl hE T hT
    obtain ⟨T0, h0, _⟩ := Typed.hd hT
    obtain ⟨E, T', h1, _⟩ := hd_body h0 hb
    obtain ⟨E0, hE0, _⟩ := listBase_of_typed hΓ hkl h1
    rw [hE] at hE0
    cases hE0
  · intro kl E0 hkl hE hbn T hT
    obtain ⟨T0, h0, _⟩ := Typed.hd hT
    obtain ⟨E, T', h1, h2⟩ := hd_body h0 hb
    obtain ⟨_, h3⟩ := body_facts hΓ hkl hE h1 h2
    exact hbn _ h3

theorem typedOfLeast_proof : TypedOfLeast := by
  intro P Γ e L T hΓ hL
  exact typed_iff_check hΓ hL

end Lemma.Ir.Typing
