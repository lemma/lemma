module
public import Proofs.Reports.ScopeWalk
public import Proofs.Plan.RankingWitness
public import Specification.Link.Plan

/-! The walk of `Program.RankStep` as a function of the position: the children of a position of the
walk of `rank_paths` (`engine/src/core/plan/ranking_reasons.rs`), with the scope of the least element type
of the operand of a body, the ranks of the operands, the path and the bit of the names. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing

open Classical

/-- A position of the walk of the ranking: the context (the scope and the ranks and layers of the
operands), the expression and its evidence, the path from the root, and whether the walk of the names
reaches it (`Program.NameStep`). -/
structure RPos where
  Γ : Scope
  ops : List (Nat × Nat)
  e : Expr
  a : Ann
  /-- A tree of the shape of the expression (`Ann.Fits t e`): the evidence may not have it. -/
  t : Ann
  path : List Nat
  named : Bool

/-- The least element type of the operand `l` in `Γ`, when there is one. -/
noncomputable def leastElemOf (P : Program) (Γ : Scope) (l : Expr) : Option Elem :=
  if h : ∃ E, Typed.LeastElem P Γ l E then some h.choose else none

/-- The child of the position at the part `i`, as the step of the ranking and the names make it. -/
noncomputable def rkKid (P : Program) (p : RPos) (i : Nat) : Option RPos :=
  match p.e.parts[i]?, p.a.parts[i]? with
  | some e', some a' =>
    match p.e.bodyOp? with
    | some (l, _) =>
      if i = 1 then
        match leastElemOf P p.Γ l, p.a.parts[0]? with
        | some E, some al =>
          some ⟨p.Γ.push (.elem E), (al.rank, al.layer) :: p.ops, e', a', p.t.parts.getD i default,
            p.path ++ [i], p.named⟩
        | _, _ => none
      else some ⟨p.Γ, p.ops, e', a', p.t.parts.getD i default, p.path ++ [i], p.named⟩
    | none => some ⟨p.Γ, p.ops, e', a', p.t.parts.getD i default, p.path ++ [i], p.named⟩
  | _, _ => none

/-- The children of the position at the parts below `n`, each with its index. -/
noncomputable def rkKids (P : Program) (p : RPos) (n : Nat) : List (Nat × RPos) :=
  (List.range n).filterMap fun i => (rkKid P p i).map (i, ·)

theorem leastElemOf_some {P : Program} {Γ : Scope} {l : Expr} {E : Elem}
    (h : Typed.LeastElem P Γ l E) : leastElemOf P Γ l = some E := by
  have hex : ∃ E, Typed.LeastElem P Γ l E := ⟨E, h⟩
  unfold leastElemOf
  simp only [hex, dite_true]
  exact congrArg some (Typed.leastElem_unique hex.choose_spec h)

theorem leastElemOf_none {P : Program} {Γ : Scope} {l : Expr}
    (h : ¬ ∃ E, Typed.LeastElem P Γ l E) : leastElemOf P Γ l = none := by
  unfold leastElemOf
  simp only [h, dite_false]

theorem leastElemOf_spec {P : Program} {Γ : Scope} {l : Expr} {E : Elem}
    (h : leastElemOf P Γ l = some E) : Typed.LeastElem P Γ l E := by
  unfold leastElemOf at h
  split at h
  · rename_i hex
    cases h
    exact hex.choose_spec
  · cases h

/-- The step of the ranking from a position is the child that `rkKid` makes. -/
theorem rankStep_iff_rkKid (P : Program) (p : RPos) (i : Nat) (c' : Scope × List (Nat × Nat))
    (n' : Expr × Ann) :
    P.RankStep (p.Γ, p.ops) (p.e, p.a) i c' n' ↔
      ∃ q, rkKid P p i = some q ∧ c' = (q.Γ, q.ops) ∧ n' = (q.e, q.a) := by
  obtain ⟨Γ, ops, e, a, t, path, named⟩ := p
  simp only [Program.RankStep]
  unfold rkKid
  simp only
  rcases hpe : e.parts[i]? with _ | e'
  · simp
  rcases hpa : a.parts[i]? with _ | a'
  · simp
  simp only [Option.some.injEq]
  rcases hb : e.bodyOp? with _ | ⟨l, b⟩
  · simp only
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨_, rfl, h3, Prod.ext h1.symm h2.symm⟩
    · rintro ⟨q, hq, h3, h4⟩
      cases hq
      simp only [Prod.ext_iff] at h4
      exact ⟨h4.1.symm, h4.2.symm, h3⟩
  · simp only
    by_cases hi : i = 1
    · simp only [hi, ↓reduceIte]
      constructor
      · rintro ⟨h1, h2, E, al, hal, hE, hc1, hc2⟩
        rw [leastElemOf_some hE, hal]
        exact ⟨_, rfl, Prod.ext hc1 hc2, Prod.ext h1.symm h2.symm⟩
      · rintro ⟨q, hq, h3, h4⟩
        revert hq
        rcases hE : leastElemOf P Γ l with _ | E
        · simp
        rcases hal : a.parts[0]? with _ | al
        · simp
        simp only [Option.some.injEq]
        intro hq
        subst hq
        have hq1 := leastElemOf_spec hE
        simp only [Prod.ext_iff] at h3 h4
        exact ⟨h4.1.symm, h4.2.symm, E, al, rfl, hq1, h3.1, h3.2⟩
    · simp only [hi, ↓reduceIte]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨_, rfl, h3, Prod.ext h1.symm h2.symm⟩
      · rintro ⟨q, hq, h3, h4⟩
        cases hq
        simp only [Prod.ext_iff] at h4
        exact ⟨h4.1.symm, h4.2.symm, h3⟩

end Lemma.Link
