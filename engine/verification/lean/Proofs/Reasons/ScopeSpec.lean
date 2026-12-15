module
public import Proofs.Reasons.ScopeExpr

/-! The reasons of an expression, as the clauses of `Program.ScopeFails` that hold of it, and not those
of a walk over an expression alone where the evidence does not fit it. -/

@[expose] public section

open Lemma.Ir Lemma.Link

namespace Lemma.Link.SC

open Classical

/-- A walk of the names that reaches an expression is a path of the walk of the evidence, to the same
expression. -/
theorem nameFollow_follow_eq (P : Program) {a : Ann} {e : Expr} (hf : Ann.Fits a e)
    (ns : List Nat) (Γ0 Γ : Scope) (x : Expr) (h : nameFollow P ns Γ0 e = some (Γ, x))
    (n : Nd) (hn : follow kidsB ns (e, a, false) = some n) : n.1 = x := by
  obtain ⟨xa, b, hf'⟩ := nameFollow_follow P ns Γ0 e Γ x hf false h
  rw [hn] at hf'
  exact (Option.some.inj hf' ▸ rfl : n.1 = x)


/-- A position that gives a reason of another form than the one asked for is no position of it. -/
theorem posQ_cases {P : Program} {A : Annotations} {dl : Nat} {e0 : Expr} {fit : Bool} {x : Expr}
    {xa : Ann} {b : Bool} {ns : List Nat} {c : Reason}
    (h : PosQ P A dl e0 fit ((x, xa, b), ns) c) :
    (fit = false ∧ c = .annotationShape ns ∧
      Walk.Innermost Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1) b (x, xa)) ∨
    (fit = true ∧ c = .unknownDefinition ns ∧
      ∃ f m args, x = .apply f m args ∧ ¬ f < P.definitions.length) ∨
    (b = true ∧ c = .applicationOpen ns ∧
      ∃ f m args, x = .apply f m args ∧ ¬ P.ClosedBelow A f args) ∨
    (fit = true ∧ ∃ Γ x', nameFollow P ns ⟨dl, []⟩ e0 = some (Γ, x') ∧
      ((c = .unresolvedName ns ∧ ¬ P.NameOk Γ x ∧ ∀ f m args, x ≠ .apply f m args) ∨
       (c = .duplicateArgument ns ∧ ∃ f m args, x = .apply f m args ∧
          ¬ (args.map Prod.fst).Nodup) ∨
       (c = .argumentNotGiven ns ∧ ∃ f m args, x = .apply f m args ∧
          ¬ ∀ a ∈ args, ((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven)))) := by
  rcases h with (h | h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- The converse of `posQ_cases`. -/
theorem posQ_mk {P : Program} {A : Annotations} {dl : Nat} {e0 : Expr} {fit : Bool} {x : Expr}
    {xa : Ann} {b : Bool} {ns : List Nat} {c : Reason}
    (h : (fit = false ∧ c = .annotationShape ns ∧
      Walk.Innermost Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1) b (x, xa)) ∨
    (fit = true ∧ c = .unknownDefinition ns ∧
      ∃ f m args, x = .apply f m args ∧ ¬ f < P.definitions.length) ∨
    (b = true ∧ c = .applicationOpen ns ∧
      ∃ f m args, x = .apply f m args ∧ ¬ P.ClosedBelow A f args) ∨
    (fit = true ∧ ∃ Γ x', nameFollow P ns ⟨dl, []⟩ e0 = some (Γ, x') ∧
      ((c = .unresolvedName ns ∧ ¬ P.NameOk Γ x ∧ ∀ f m args, x ≠ .apply f m args) ∨
       (c = .duplicateArgument ns ∧ ∃ f m args, x = .apply f m args ∧
          ¬ (args.map Prod.fst).Nodup) ∨
       (c = .argumentNotGiven ns ∧ ∃ f m args, x = .apply f m args ∧
          ¬ ∀ a ∈ args, ((P.definitions[f]?).bind (·.member a.1)).any (·.expr.IsGiven))))) :
    PosQ P A dl e0 fit ((x, xa, b), ns) c := by
  rcases h with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr h
  · exact Or.inl (Or.inr (Or.inr h))

theorem exprQ_iff (P : Program) (A : Annotations) (dl : Nat) (e0 : Expr) (a0 : Ann) (fit : Bool) (Fall : Prop)
    (hfit : fit = true ↔ Fall) (hrow : Fall → Ann.Fits a0 e0) (c : Reason) :
    ExprQ P A dl e0 a0 fit c ↔ P.ScopeFails A dl e0 a0 c ∧ (c.WalksExpression → Fall) := by
  cases c with
  | annotationShape ns =>
    have hW : Reason.WalksExpression (.annotationShape ns) ↔ False := Iff.rfl
    simp only [hW, false_implies, and_true, Program.ScopeFails, Walk.FailsAt]
    constructor
    · rintro ⟨ns', ⟨x, xa, b⟩, hf, h⟩
      rcases posQ_cases h with ⟨hfit', hc, hin⟩ | ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨-, Γ, x', -, hcs⟩
      · injection hc with hc
        subst hc
        exact ⟨fun hf0 => hin.1 (fits_follow hf0 _ false x xa b hf), b, (x, xa),
          (walk_iff _ _ _ _ _ _ _).mpr hf, hin⟩
      · cases hc
      · cases hc
      · rcases hcs with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ <;> cases hc
    · rintro ⟨hn, b, ⟨x, xa⟩, hw, hin⟩
      refine ⟨ns, (x, xa, b), (walk_iff _ _ _ _ _ _ _).mp hw, posQ_mk (Or.inl ⟨?_, rfl, hin⟩)⟩
      cases hf : fit
      · rfl
      · exact absurd (hrow (hfit.mp hf)) hn
  | unknownDefinition ns =>
    have hW : Reason.WalksExpression (.unknownDefinition ns) ↔ True := Iff.rfl
    simp only [hW, true_implies, Program.ScopeFails]
    constructor
    · rintro ⟨ns', ⟨x, xa, b⟩, hf, h⟩
      rcases posQ_cases h with ⟨-, hc, -⟩ | ⟨hfit', hc, f, m, args, hx, hnf⟩ | ⟨-, hc, -⟩ |
        ⟨-, Γ, x', -, hcs⟩
      · cases hc
      · injection hc with hc
        subst hc
        exact ⟨Or.inr ⟨b, x, xa, f, m, args, (walk_iff _ _ _ _ _ _ _).mpr hf, hx, hnf⟩,
          hfit.mp hfit'⟩
      · cases hc
      · rcases hcs with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ <;> cases hc
    · rintro ⟨hs, hFall⟩
      have hfit' : fit = true := hfit.mpr hFall
      have hF : Ann.Fits a0 e0 := hrow hFall
      rcases hs with ⟨Γ, x, f, m, args, hw, hx, hnf⟩ | ⟨b, x, xa, f, m, args, hw, hx, hnf⟩
      · obtain ⟨xa, b, hf⟩ := nameFollow_follow P ns _ e0 Γ x hF false
          ((walk_name_iff P ns _ e0 Γ x).mp hw)
        exact ⟨ns, (x, xa, b), hf, posQ_mk (Or.inr (Or.inl ⟨hfit', rfl, f, m, args, hx, hnf⟩))⟩
      · exact ⟨ns, (x, xa, b), (walk_iff _ _ _ _ _ _ _).mp hw,
          posQ_mk (Or.inr (Or.inl ⟨hfit', rfl, f, m, args, hx, hnf⟩))⟩
  | applicationOpen ns =>
    have hW : Reason.WalksExpression (.applicationOpen ns) ↔ False := Iff.rfl
    simp only [hW, false_implies, and_true, Program.ScopeFails]
    constructor
    · rintro ⟨ns', ⟨x, xa, b⟩, hf, h⟩
      rcases posQ_cases h with ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨hb, hc, f, m, args, hx, hcl⟩ |
        ⟨-, Γ, x', -, hcs⟩
      · cases hc
      · cases hc
      · injection hc with hc
        subst hc
        subst hb
        exact ⟨x, xa, f, m, args, (walk_iff _ _ _ _ _ _ _).mpr hf, hx, hcl⟩
      · rcases hcs with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ <;> cases hc
    · rintro ⟨x, xa, f, m, args, hw, hx, hcl⟩
      exact ⟨ns, (x, xa, true), (walk_iff _ _ _ _ _ _ _).mp hw,
        posQ_mk (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, f, m, args, hx, hcl⟩)))⟩
  | unresolvedName ns =>
    have hW : Reason.WalksExpression (.unresolvedName ns) ↔ True := Iff.rfl
    simp only [hW, true_implies, Program.ScopeFails]
    constructor
    · rintro ⟨ns', ⟨x, xa, b⟩, hf, h⟩
      rcases posQ_cases h with ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨hfit', Γ, x', hnf, hcs⟩
      · cases hc
      · cases hc
      · cases hc
      · have hFall : Fall := hfit.mp hfit'
        have hF : Ann.Fits a0 e0 := hrow hFall
        have hxx := nameFollow_follow_eq P hF ns' _ Γ x' hnf (x, xa, b) hf
        simp only at hxx
        subst hxx
        rcases hcs with ⟨hc, hno, hall⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
        · injection hc with hc
          subst hc
          exact ⟨⟨Γ, x, (walk_name_iff P ns _ e0 Γ x).mpr hnf, hno, hall⟩, hFall⟩
        · cases hc
        · cases hc
    · rintro ⟨⟨Γ, x, hw, hno, hall⟩, hFall⟩
      have hF : Ann.Fits a0 e0 := hrow hFall
      have hn := (walk_name_iff P ns _ e0 Γ x).mp hw
      obtain ⟨xa, b, hf⟩ := nameFollow_follow P ns _ e0 Γ x hF false hn
      exact ⟨ns, (x, xa, b), hf, posQ_mk (Or.inr (Or.inr (Or.inr ⟨hfit.mpr hFall, Γ, x, hn,
        Or.inl ⟨rfl, hno, hall⟩⟩)))⟩
  | duplicateArgument ns =>
    have hW : Reason.WalksExpression (.duplicateArgument ns) ↔ True := Iff.rfl
    simp only [hW, true_implies, Program.ScopeFails]
    constructor
    · rintro ⟨ns', ⟨x, xa, b⟩, hf, h⟩
      rcases posQ_cases h with ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨hfit', Γ, x', hnf, hcs⟩
      · cases hc
      · cases hc
      · cases hc
      · have hFall : Fall := hfit.mp hfit'
        have hF : Ann.Fits a0 e0 := hrow hFall
        have hxx := nameFollow_follow_eq P hF ns' _ Γ x' hnf (x, xa, b) hf
        simp only at hxx
        subst hxx
        rcases hcs with ⟨hc, -⟩ | ⟨hc, f, m, args, hx, hnd⟩ | ⟨hc, -⟩
        · cases hc
        · injection hc with hc
          subst hc
          exact ⟨⟨Γ, x, f, m, args, (walk_name_iff P ns _ e0 Γ x).mpr hnf, hx, hnd⟩, hFall⟩
        · cases hc
    · rintro ⟨⟨Γ, x, f, m, args, hw, hx, hnd⟩, hFall⟩
      have hF : Ann.Fits a0 e0 := hrow hFall
      have hn := (walk_name_iff P ns _ e0 Γ x).mp hw
      obtain ⟨xa, b, hf⟩ := nameFollow_follow P ns _ e0 Γ x hF false hn
      exact ⟨ns, (x, xa, b), hf, posQ_mk (Or.inr (Or.inr (Or.inr ⟨hfit.mpr hFall, Γ, x, hn,
        Or.inr (Or.inl ⟨rfl, f, m, args, hx, hnd⟩)⟩)))⟩
  | argumentNotGiven ns =>
    have hW : Reason.WalksExpression (.argumentNotGiven ns) ↔ True := Iff.rfl
    simp only [hW, true_implies, Program.ScopeFails]
    constructor
    · rintro ⟨ns', ⟨x, xa, b⟩, hf, h⟩
      rcases posQ_cases h with ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨hfit', Γ, x', hnf, hcs⟩
      · cases hc
      · cases hc
      · cases hc
      · have hFall : Fall := hfit.mp hfit'
        have hF : Ann.Fits a0 e0 := hrow hFall
        have hxx := nameFollow_follow_eq P hF ns' _ Γ x' hnf (x, xa, b) hf
        simp only at hxx
        subst hxx
        rcases hcs with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, f, m, args, hx, hng⟩
        · cases hc
        · cases hc
        · injection hc with hc
          subst hc
          exact ⟨⟨Γ, x, f, m, args, (walk_name_iff P ns _ e0 Γ x).mpr hnf, hx, hng⟩, hFall⟩
    · rintro ⟨⟨Γ, x, f, m, args, hw, hx, hng⟩, hFall⟩
      have hF : Ann.Fits a0 e0 := hrow hFall
      have hn := (walk_name_iff P ns _ e0 Γ x).mp hw
      obtain ⟨xa, b, hf⟩ := nameFollow_follow P ns _ e0 Γ x hF false hn
      exact ⟨ns, (x, xa, b), hf, posQ_mk (Or.inr (Or.inr (Or.inr ⟨hfit.mpr hFall, Γ, x, hn,
        Or.inr (Or.inr ⟨rfl, f, m, args, hx, hng⟩)⟩)))⟩
  | _ =>
    constructor
    · rintro ⟨ns', ⟨x, xa, b⟩, hf, h⟩
      rcases posQ_cases h with ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨-, hc, -⟩ | ⟨-, Γ, x', -, hcs⟩
      · cases hc
      · cases hc
      · cases hc
      · rcases hcs with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨hc, -⟩ <;> cases hc
    · rintro ⟨h, -⟩
      simp [Program.ScopeFails] at h

end Lemma.Link.SC
