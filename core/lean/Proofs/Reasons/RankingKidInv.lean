module
public import Proofs.Reasons.RankingPath

/-! What a child of a position keeps of it: the shape of the evidence, the well formedness of the
scope, and the bound. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

theorem rk_fits_part {t : Ann} {e : Expr} (h : Ann.Fits t e) {i : Nat} {e' : Expr} {a' : Ann}
    (he : e.parts[i]? = some e') (ha : t.parts[i]? = some a') : Ann.Fits a' e' := by
  obtain ⟨hl, hz⟩ := rkB_fits_parts h
  have hmem : (a', e') ∈ t.parts.zip e.parts :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨ha, he⟩)
  exact hz _ hmem

theorem leastElemOf_wf {P : Program} {Γ : Scope} {l : Expr} {E : Elem} (hΓ : Scope.WF P Γ)
    (h : leastElemOf P Γ l = some E) : Scope.WF P (Γ.push (.elem E)) :=
  scopeWF_push hΓ (Typed.wf (leastElemOf_spec h).1 hΓ)

/-- The part of a tree of the shape of an expression at the index of a part of the expression. -/
theorem rk_fits_part_exists {t : Ann} {e : Expr} (h : Ann.Fits t e) {i : Nat} {e' : Expr}
    (he : e.parts[i]? = some e') : ∃ t', t.parts[i]? = some t' ∧ Ann.Fits t' e' := by
  have hl := (rkB_fits_parts h).1
  have hi : i < e.parts.length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨t', ht'⟩ : ∃ t', t.parts[i]? = some t' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  exact ⟨t', ht', rk_fits_part h he ht'⟩

/-- A child of a position has a smaller tree of the shape, and keeps the shape and the scope. -/
theorem rkKid_inv {P : Program} {p q : RPos} {i : Nat} (hΓ : Scope.WF P p.Γ)
    (hf : Ann.Fits p.t p.e) (h : rkKid P p i = some q) :
    q.path = p.path ++ [i] ∧ Ann.Fits q.t q.e ∧ Scope.WF P q.Γ ∧ q.t.size + 1 ≤ p.t.size ∧
      ∀ S, p.Within S → q.Within S := by
  obtain ⟨Γ, ops, e, a, t, path, named⟩ := p
  simp only at hΓ hf
  unfold rkKid at h
  simp only at h
  rcases hpe : e.parts[i]? with _ | e'
  · rw [hpe] at h; simp at h
  rcases hpa : a.parts[i]? with _ | a'
  · rw [hpe, hpa] at h; simp at h
  rw [hpe, hpa] at h
  simp only at h
  obtain ⟨t', hpt, hfit'⟩ := rk_fits_part_exists hf hpe
  have hgd : t.parts.getD i default = t' := by simp [List.getD_eq_getElem?_getD, hpt]
  have hsz := rk_child_size_le (List.mem_of_getElem? hpt)
  rcases hb : e.bodyOp? with _ | ⟨l, b⟩
  · rw [hb] at h
    simp only [Option.some.injEq] at h
    subst h
    simp only [hgd]
    refine ⟨trivial, hfit', hΓ, hsz, ?_⟩
    intro S hS
    simp only [RPos.Within, List.length_append, List.length_singleton] at hS ⊢
    omega
  · rw [hb] at h
    simp only at h
    by_cases hi : i = 1
    · subst hi
      simp only [↓reduceIte] at h
      rcases hE : leastElemOf P Γ l with _ | E
      · rw [hE] at h; simp at h
      rcases hal : a.parts[0]? with _ | al
      · rw [hE, hal] at h; simp at h
      rw [hE, hal] at h
      simp only [Option.some.injEq] at h
      subst h
      simp only [hgd]
      have hsum : t'.size + 1 ≤ t.size := hsz
      refine ⟨trivial, hfit', leastElemOf_wf hΓ hE, hsz, ?_⟩
      intro S hS
      simp only [RPos.Within, List.length_append, List.length_nil, Scope.push,
        List.length_cons] at hS ⊢
      omega
    · simp only [hi, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [hgd]
      refine ⟨trivial, hfit', hΓ, hsz, ?_⟩
      intro S hS
      simp only [RPos.Within, List.length_append, List.length_singleton] at hS ⊢
      omega

end Lemma.Link
