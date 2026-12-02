module
public import Proofs.TypeSound.Main5

/-! Package R4: the binders in scope at a place of an answer are fewer than 2^32: a scope of an
occurrence has a binder for some of the expressions that enclose it, which are distinct expressions
of the program, and the program has fewer than 2^32 of them (`Program.Counted`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem hasExpr_part {P : Program} {e p : Expr} (h : P.HasExpr e) (hp : p ∈ e.parts) :
    P.HasExpr p := by
  obtain ⟨D, hD, h⟩ := h
  refine ⟨D, hD, ?_⟩
  rcases h with ⟨m, hm, hs⟩ | ⟨t, ht, r, hr, hs | rfl⟩
  · exact Or.inl ⟨m, hm, Relation.ReflTransGen.head hp hs⟩
  · exact Or.inr ⟨t, ht, r, hr, Or.inl (Relation.ReflTransGen.head hp hs)⟩
  · simp [Expr.parts] at hp

theorem occ_depth {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} (h : Occ P A d Γ ns e a) :
    (∃ S : Finset Expr, (∀ x ∈ S, P.HasExpr x ∧ SizeOf.sizeOf e < SizeOf.sizeOf x) ∧
      Γ.binders.length ≤ S.card) ∧ (¬ e.IsSizeOf → P.HasExpr e) := by
  induction h with
  | @member D m hD hm =>
    refine ⟨⟨∅, by simp, by simp⟩, fun _ => ?_⟩
    exact ⟨D, List.mem_of_getElem? hD, Or.inl ⟨m, hm, Relation.ReflTransGen.refl⟩⟩
  | sizeOf hD ht hr => exact ⟨⟨∅, by simp, by simp⟩, fun h => absurd trivial h⟩
  | @size D t r hD ht hr =>
    refine ⟨⟨∅, by simp, by simp⟩, fun _ => ?_⟩
    exact ⟨D, List.mem_of_getElem? hD, Or.inr ⟨t, ht, r, hr, Or.inl Relation.ReflTransGen.refl⟩⟩
  | @part Γ ns e p a pa ho hp hn hg ih =>
    obtain ⟨⟨S, hS, hc⟩, hh⟩ := ih
    have hpe : p ∈ e.parts := (List.of_mem_zip hp).1
    have hsz := Expr.sizeOf_lt_of_mem_parts hpe
    have hne : ¬ e.IsSizeOf := by
      intro hs
      cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hpe
    refine ⟨⟨S, fun x hx => ⟨(hS x hx).1, by have := (hS x hx).2; omega⟩, hc⟩, fun _ => ?_⟩
    exact hasExpr_part (hh hne) hpe
  | @operand Γ ns e l b a al ab ho hb hp ih =>
    obtain ⟨⟨S, hS, hc⟩, hh⟩ := ih
    have hpe : l ∈ e.parts := by rw [Expr.parts_of_bodyOp hb]; simp
    have hsz := Expr.sizeOf_lt_of_mem_parts hpe
    have hne : ¬ e.IsSizeOf := by
      intro hs
      cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hpe
    refine ⟨⟨S, fun x hx => ⟨(hS x hx).1, by have := (hS x hx).2; omega⟩, hc⟩, fun _ => ?_⟩
    exact hasExpr_part (hh hne) hpe
  | @body Γ ns e l b a al ab E ho hb hp hT T₀ hb' ih =>
    obtain ⟨⟨S, hS, hc⟩, hh⟩ := ih
    have hpe : b ∈ e.parts := by rw [Expr.parts_of_bodyOp hb]; simp
    have hsz := Expr.sizeOf_lt_of_mem_parts hpe
    have hne : ¬ e.IsSizeOf := by
      intro hs
      cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hpe
    have hee := hh hne
    have hnot : e ∉ S := by
      intro hm
      have := (hS e hm).2
      omega
    refine ⟨⟨insert e S, fun x hx => ?_, ?_⟩, fun _ => hasExpr_part hee hpe⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨hee, hsz⟩
      · exact ⟨(hS x hx).1, by have := (hS x hx).2; omega⟩
    · rw [Finset.card_insert_of_notMem hnot]
      simp only [Scope.push, List.length_cons]
      omega
  | @fallback Γ ns l fb a pa f ho hp ih =>
    obtain ⟨⟨S, hS, hc⟩, hh⟩ := ih
    have hpe : f ∈ (Expr.given l fb).parts := (List.of_mem_zip hp).1
    have hsz := Expr.sizeOf_lt_of_mem_parts hpe
    have hne : ¬ (Expr.given l fb).IsSizeOf := by simp [Expr.IsSizeOf]
    refine ⟨⟨S, fun x hx => ⟨(hS x hx).1, by have := (hS x hx).2; omega⟩, hc⟩, fun _ => ?_⟩
    exact hasExpr_part (hh hne) hpe

/-- The binders of the scope of an occurrence are fewer than 2^32 in a program whose expressions
are counted. -/
theorem occ_binders_lt {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} (h : Occ P A d Γ ns e a)
    (hc : ∃ es : List Expr, (∀ e, P.HasExpr e → e ∈ es) ∧ es.length < nameLimit) :
    Γ.binders.length < nameLimit := by
  obtain ⟨⟨S, hS, hcard⟩, -⟩ := occ_depth h
  obtain ⟨es, hes, hlen⟩ := hc
  have hsub : S ⊆ es.toFinset := fun x hx => List.mem_toFinset.mpr (hes x (hS x hx).1)
  have := Finset.card_le_card hsub
  have := List.toFinset_card_le es
  omega

/-- The binders of the scope of an occurrence are at most 2^28 in a program of at most 2^28
expressions (`Program.Counted`). -/
theorem occ_binders_le {P : Program} {A : Annotations} {d : Nat} {Γ : Scope} {ns : List Nat}
    {e : Expr} {a : Ann} (h : Occ P A d Γ ns e a)
    (hc : ∃ es : List Expr, (∀ e, P.HasExpr e → e ∈ es) ∧ es.length ≤ 2 ^ 28) :
    Γ.binders.length ≤ 2 ^ 28 := by
  obtain ⟨⟨S, hS, hcard⟩, -⟩ := occ_depth h
  obtain ⟨es, hes, hlen⟩ := hc
  have hsub : S ⊆ es.toFinset := fun x hx => List.mem_toFinset.mpr (hes x (hS x hx).1)
  have := Finset.card_le_card hsub
  have := List.toFinset_card_le es
  omega

end Lemma.Ir

namespace Lemma.Link

open Lemma.Ir Classical

/-- A place of an answer that is no size is typed, in the scope of its frame. -/
theorem framed_place {c : Ctx} {L : Limits} {E : List Entry} {π : Place}
    (hS : Setup c c.ann L) (hA : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → Swept c (Memo.ofEntries E) e.place ∨ ReadLater E i)
    (hent : HasEntry E π) (hne : ∀ m u, π.expr ≠ .sizeOf m u) :
    ∃ (d' : Nat) (Γ' : Scope) (a' : Ann) (ns' : List Nat),
      FrameTy c.prog c.ann π.frame Γ' ns' ∧ Occ c.prog c.ann d' Γ' ns' π.expr a' ∧
      ∃ T', Typed c.prog Γ' π.expr T' := by
  obtain ⟨e, he, hpl⟩ := hent
  have := framed_all' hS hA hall e he
  rw [hpl] at this
  rcases this with h | ⟨m, u, j, hr, -⟩
  · exact h
  · exact absurd (by rw [hr]) (hne m u)

end Lemma.Link
