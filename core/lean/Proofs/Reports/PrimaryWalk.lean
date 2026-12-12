module

public import Specification.Ir.Reports
public import Proofs.TypeSound.P_OccB

/-! `ReportsPrimary`: the walks. A premise that fails at the root of a finite expression fails
innermost at the end of a walk; the evidence has the shape of the expression along a walk of the
parts; a fact of the names that fails at the end of a walk is a scope cause that is not secondary. -/

@[expose] public section

namespace Lemma.Ir

namespace Primary

open Classical

/-- A relation that fails at a node fails innermost at the end of a walk, when every step shrinks a
measure of the node. -/
theorem exists_failsAt {C N : Type} (step : C → N → Nat → C → N → Prop) (R : C → N → Prop)
    (μ : N → Nat) (hμ : ∀ c n i c' n', step c n i c' n' → μ n' < μ n) (c : C) (n : N)
    (h : ¬ R c n) : ∃ path, Walk.FailsAt step R c n path := by
  suffices key : ∀ k (c : C) (n : N), μ n = k → ¬ R c n → ∃ path, Walk.FailsAt step R c n path from
    key _ c n rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro c n hk h
  by_cases hall : ∀ i c' n', step c n i c' n' → R c' n'
  · exact ⟨[], h, c, n, ⟨rfl, rfl⟩, h, hall⟩
  · push Not at hall
    obtain ⟨i, c', n', hs, hn⟩ := hall
    obtain ⟨p, _, c'', n'', hw, hi⟩ := ih (μ n') (hk ▸ hμ _ _ _ _ _ hs) c' n' rfl hn
    exact ⟨i :: p, h, c'', n'', ⟨c', n', hs, hw⟩, hi⟩

theorem sizeOf_getElem? {e p : Expr} {i : Nat} (h : e.parts[i]? = some p) :
    SizeOf.sizeOf p < SizeOf.sizeOf e :=
  Expr.sizeOf_lt_of_mem_parts (List.mem_of_getElem? h)

/-- The evidence that fits an expression fits each part of it. -/
theorem fits_part {a p : Ann} {e q : Expr} {i : Nat} (h : Ann.Fits a e)
    (ha : a.parts[i]? = some p) (he : e.parts[i]? = some q) : Ann.Fits p q := by
  obtain ⟨hl, hall⟩ := h
  have hm : (p, q) ∈ a.parts.zip e.parts := by
    apply List.mem_of_getElem?
    rw [List.getElem?_zip_eq_some]
    exact ⟨ha, he⟩
  exact hall (p, q) hm

/-- Along a walk that goes to the parts of an expression and of its evidence, the evidence that fits
the root fits the end. -/
theorem fits_walk {C : Type} {step : C → Expr × Ann → Nat → C → Expr × Ann → Prop}
    (hs : ∀ c n i c' n', step c n i c' n' → n.1.parts[i]? = some n'.1 ∧ n.2.parts[i]? = some n'.2) :
    ∀ {ns : List Nat} {c : C} {n : Expr × Ann} {c' : C} {n' : Expr × Ann},
      Walk step ns c n c' n' → Ann.Fits n.2 n.1 → Ann.Fits n'.2 n'.1
  | [], c, n, c', n', hw, hf => by
    obtain ⟨rfl, rfl⟩ := hw
    exact hf
  | i :: ns, c, n, c', n', hw, hf => by
    obtain ⟨c₁, n₁, h1, h2⟩ := hw
    obtain ⟨hp, hq⟩ := hs _ _ _ _ _ h1
    exact fits_walk hs h2 (fits_part hf hq hp)

/-- The evidence does not fit at the end of a walk, so it does not fit the root. -/
theorem not_fits_root {C : Type} {step : C → Expr × Ann → Nat → C → Expr × Ann → Prop}
    (hs : ∀ c n i c' n', step c n i c' n' → n.1.parts[i]? = some n'.1 ∧ n.2.parts[i]? = some n'.2)
    {ns : List Nat} {c : C} {n : Expr × Ann} {c' : C} {n' : Expr × Ann}
    (hw : Walk step ns c n c' n') (hn : n'.2.parts.length ≠ n'.1.parts.length) :
    ¬ Ann.Fits n.2 n.1 := fun hf => by
  obtain ⟨hl, -⟩ := fits_walk hs hw hf
  exact hn hl

/-- The evidence does not fit the root: the shape cause holds at some path. -/
theorem annotationShape_of {d : Nat} {P : Program} {e : Expr} {a : Ann} (h : ¬ Ann.Fits a e) :
    ∃ ns, P.ScopeFails A d e a (.annotationShape ns) := by
  have := exists_failsAt (C := Bool) Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1)
    (fun n => SizeOf.sizeOf n.1)
    (fun b n i b' n' hs => sizeOf_getElem? hs.1) false (e, a) h
  obtain ⟨ns, hns⟩ := this
  exact ⟨ns, hns⟩

/-- The evidence of the expression at a spot does not fit it: the shape cause holds at the spot of
the scope. -/
theorem shape_fails {P : Program} {A : Annotations} {L : Limits} {s : Spot}
    (h : ¬ Spot.RootFits P A s) : ∃ ns, Spot.Fails P A L .scope s (.annotationShape ns) := by
  cases s with
  | member d l =>
    simp only [Spot.RootFits, not_forall] at h
    obtain ⟨D, m, hD, hm, hn⟩ := h
    obtain ⟨ns, hns⟩ := annotationShape_of (d := d) (P := P) hn
    exact ⟨ns, D, m, hD, hm, hns⟩
  | size d m u =>
    simp only [Spot.RootFits, not_forall] at h
    obtain ⟨D, t, r, hD, ht, hm, hr, hu, hn⟩ := h
    obtain ⟨ns, hns⟩ := annotationShape_of (d := d) (P := P) hn
    exact ⟨ns, D, t, r, hD, ht, hm, hr, hu, hns⟩
  | program => exact absurd trivial h
  | measure _ => exact absurd trivial h
  | definition _ => exact absurd trivial h

/-- A fact of the names that fails somewhere on a walk is a scope cause of the expression that is
primary: at that path, a name that does not resolve, an application of a definition that the program
does not have, or an argument that is no `given`. -/
theorem nameBreaks_scope {P : Program} {d : Nat} {e : Expr} {ns : List Nat} {Q : Expr → Prop}
    (a : Ann) (h : P.NameBreaks ⟨d, []⟩ e ns Q) :
    ∃ c, c.InExpression ∧ P.ScopeFails A d e a c := by
  obtain ⟨Γ, x, hw, -, hn⟩ := h
  cases x with
  | apply f n args =>
    by_cases hf : f < P.definitions.length
    · have hg : ¬ ∀ a ∈ args, ((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven) := by
        intro hg
        exact hn ⟨hf, hg⟩
      exact ⟨.argumentNotGiven ns, trivial, Γ, .apply f n args, f, n, args, hw, rfl, hg⟩
    · exact ⟨.unknownDefinition ns, trivial, Or.inl ⟨Γ, .apply f n args, f, n, args, hw, rfl, hf⟩⟩
  | _ =>
    exact ⟨.unresolvedName ns, trivial, Γ, _, hw, hn, fun f n args h => nomatch h⟩

end Primary

end Lemma.Ir
