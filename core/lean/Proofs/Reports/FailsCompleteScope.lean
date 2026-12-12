module

public import Proofs.Reports.FailsCompleteOcc

/-! `FailsComplete`: the premises of the scope of an expression fail at a cause. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem Program.inScope_walk {P : Program} {Γ Γ' : Scope} {e u : Expr}
    (h : Program.InScope P Γ e Γ' u) : ∃ ns, Walk P.NameStep ns Γ e Γ' u := by
  induction h with
  | refl => exact ⟨[], rfl, rfl⟩
  | part h hn hp ih =>
    obtain ⟨ns, hw⟩ := ih
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    refine ⟨ns ++ [i], Walk.snoc hw ?_⟩
    simp only [Program.NameStep, hn]
    exact ⟨hi, trivial⟩
  | operand h hb ih =>
    obtain ⟨ns, hw⟩ := ih
    refine ⟨ns ++ [0], Walk.snoc hw ?_⟩
    simp [Program.NameStep, hb, Expr.bodyOp_parts hb]
  | @body _ _ _ _ _ E h hb hl ih =>
    obtain ⟨ns, hw⟩ := ih
    refine ⟨ns ++ [1], Walk.snoc hw ?_⟩
    simp only [Program.NameStep, hb, Expr.bodyOp_parts hb]
    exact ⟨rfl, E, hl, rfl⟩

theorem Program.walk_inScope {P : Program} : ∀ (ns : List Nat) (Γ0 : Scope) (e0 : Expr) (Γ : Scope)
    (u : Expr), Walk P.NameStep ns Γ0 e0 Γ u → ∀ (Γ00 : Scope) (e00 : Expr),
    Program.InScope P Γ00 e00 Γ0 e0 → Program.InScope P Γ00 e00 Γ u
  | [], Γ0, e0, Γ, u, hw, Γ00, e00, hin => by
    obtain ⟨rfl, rfl⟩ := hw
    exact hin
  | i :: ns, Γ0, e0, Γ, u, hw, Γ00, e00, hin => by
    obtain ⟨Γ1, e1, hs, hw'⟩ := hw
    refine Program.walk_inScope ns Γ1 e1 Γ u hw' Γ00 e00 ?_
    obtain ⟨hp, hm⟩ := hs
    cases hb : e0.bodyOp? with
    | none =>
      simp only [hb] at hm
      subst hm
      exact .part hin hb (List.mem_of_getElem? hp)
    | some lb =>
      obtain ⟨l, bd⟩ := lb
      have hps := Expr.bodyOp_parts hb
      rw [hps] at hp
      simp only [hb] at hm
      rcases i with _ | _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        simp only [Nat.zero_ne_one, ↓reduceIte] at hm
        subst hm
        exact .operand hin hb
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        simp only [↓reduceIte] at hm
        obtain ⟨E, hl, rfl⟩ := hm
        exact .body hin hb hl
      · simp at hp

theorem Program.resolves_iff (P : Program) (Γ : Scope) (e : Expr) :
    P.Resolves Γ e ↔ ∀ ns Γ' u, Walk P.NameStep ns Γ e Γ' u → P.NameOk Γ' u := by
  constructor
  · intro h ns Γ' u hw
    exact h Γ' u (Program.walk_inScope ns Γ e Γ' u hw Γ e .refl)
  · intro h Γ' u hin
    obtain ⟨ns, hw⟩ := Program.inScope_walk hin
    exact h ns Γ' u hw

theorem Ann.fits_failsAt {e : Expr} {a : Ann} (h : ¬ Ann.Fits a e) :
    ∃ ns, Walk.FailsAt Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1) false (e, a) ns :=
  Walk.failsAt_exists Expr.AnnStep (fun _ n => Ann.Fits n.2 n.1) (fun n => SizeOf.sizeOf n.1)
    (fun _ _ _ _ _ hs => Expr.sizeOf_lt_of_getElem? hs.1) false (e, a) h

theorem Program.not_scopeOk_iff (P : Program) (A : Annotations) (d : Nat) (e : Expr) (a : Ann) :
    ¬ P.ScopeOk A d e a ↔ ∃ c, P.ScopeFails A d e a c := by
  constructor
  · intro hn
    by_cases hf : Ann.Fits a e
    · by_cases hr : P.Resolves ⟨d, []⟩ e
      · have h3 : ¬ ∀ o ∈ Expr.occ 0 a e, ∀ f n args, o.1 = .apply f n args →
            f < P.definitions.length ∧ (o.2.2.1 = true → P.ClosedBelow A f args) :=
          fun h => hn ⟨hf, hr, h⟩
        obtain ⟨o, ho, f, n, args, h1, h2⟩ : ∃ o ∈ Expr.occ 0 a e, ∃ f n args,
            o.1 = .apply f n args ∧ ¬ (f < P.definitions.length ∧
              (o.2.2.1 = true → P.ClosedBelow A f args)) := by
          by_contra hc
          apply h3
          intro o ho f n args h1
          by_contra hh
          exact hc ⟨o, ho, f, n, args, h1, hh⟩
        obtain ⟨ns, b, x, xa, hw, hx, hb, _⟩ := Expr.occ_walk ho
        by_cases hl : f < P.definitions.length
        · have hbt : o.2.2.1 = true := by
            by_contra hbt
            exact h2 ⟨hl, fun h => absurd h hbt⟩
          have hnc : ¬ P.ClosedBelow A f args := fun hc => h2 ⟨hl, fun _ => hc⟩
          rw [hb] at hbt
          subst hbt
          exact ⟨.applicationOpen ns, x, xa, f, n, args, hw, hx.symm.trans h1, hnc⟩
        · exact ⟨.unknownDefinition ns, Or.inr ⟨b, x, xa, f, n, args, hw, hx.symm.trans h1, hl⟩⟩
      · rw [Program.resolves_iff] at hr
        push Not at hr
        obtain ⟨ns, Γ', u, hw, hno⟩ := hr
        by_cases hap : ∃ f n args, u = .apply f n args
        · obtain ⟨f, n, args, rfl⟩ := hap
          simp only [Program.NameOk] at hno
          by_cases h1 : f < P.definitions.length
          · by_cases h2 : (args.map Prod.fst).Nodup
            · exact ⟨.argumentNotGiven ns, Γ', _, f, n, args, hw, rfl, fun h => hno ⟨h1, h2, h⟩⟩
            · exact ⟨.duplicateArgument ns, Γ', _, f, n, args, hw, rfl, h2⟩
          · exact ⟨.unknownDefinition ns, Or.inl ⟨Γ', _, f, n, args, hw, rfl, h1⟩⟩
        · exact ⟨.unresolvedName ns, Γ', u, hw, hno, fun f n args h => hap ⟨f, n, args, h⟩⟩
    · obtain ⟨ns, hns⟩ := Ann.fits_failsAt hf
      exact ⟨.annotationShape ns, hns⟩
  · rintro ⟨c, hc⟩ ⟨hf, hr, h3⟩
    cases c with
    | annotationShape ns => exact hc.1 hf
    | unresolvedName ns =>
      obtain ⟨Γ, x, hw, hno, _⟩ := hc
      exact hno ((Program.resolves_iff _ _ _).mp hr ns Γ x hw)
    | unknownDefinition ns =>
      rcases hc with ⟨Γ, x, f, n, args, hw, rfl, hl⟩ | ⟨b, x, xa, f, n, args, hw, rfl, hl⟩
      · have := (Program.resolves_iff _ _ _).mp hr ns Γ _ hw
        simp only [Program.NameOk] at this
        exact hl this.1
      · obtain ⟨F', hm⟩ := Expr.walk_occ (F := 0) hw
        exact hl (h3 _ hm f n args rfl).1
    | duplicateArgument ns =>
      obtain ⟨Γ, x, f, n, args, hw, rfl, hl⟩ := hc
      have := (Program.resolves_iff _ _ _).mp hr ns Γ _ hw
      simp only [Program.NameOk] at this
      exact hl this.2.1
    | argumentNotGiven ns =>
      obtain ⟨Γ, x, f, n, args, hw, rfl, hl⟩ := hc
      have := (Program.resolves_iff _ _ _).mp hr ns Γ _ hw
      simp only [Program.NameOk] at this
      exact hl this.2.2
    | applicationOpen ns =>
      obtain ⟨x, xa, f, n, args, hw, rfl, hl⟩ := hc
      obtain ⟨F', hm⟩ := Expr.walk_occ (F := 0) hw
      exact hl ((h3 _ hm f n args rfl).2 rfl)
    | _ => exact False.elim hc

end Lemma.Ir
