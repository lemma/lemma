module
public import Proofs.Encode.TyReps

/-! The expression that a node stands for is unique: `ExprRep` is functional. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lean Elab Tactic Meta in
/-- Case analysis on the last hypothesis. -/
elab "cases_lastE" : tactic => do
  let g ← getMainGoal
  let decl := (← g.getDecl).lctx.lastDecl.get!
  let subgoals ← g.cases decl.fvarId
  replaceMainGoal (subgoals.map (·.mvarId)).toList

open Lemma.Ir

theorem natRep_fun' {u : Usize} {a b : Nat} (ha : NatRep u a) (hb : NatRep u b) : a = b :=
  ha.1.symm.trans hb.1

theorem intRep_fun' {u : I64} {a b : Int} (ha : IntRep u a) (hb : IntRep u b) : a = b :=
  ha.1.symm.trans hb.1

open Lean Elab Tactic Meta in
macro "efun_close" : tactic => `(tactic| (
  try (repeat' apply And.intro)
  all_goals first
    | assumption
    | (apply natRep_fun' <;> assumption)
    | (apply intRep_fun' <;> assumption)
    | (apply TyRep.functional <;> assumption)
    | (apply ElemRep.functional <;> assumption)
    | (apply SetRep.functional <;> assumption)
    | (apply_assumption; assumption)
    | (apply_assumption; apply_assumption; assumption)))

theorem exprRep_functional (nodes : List ir.program.Node) :
    ∀ i e, ExprRep nodes i e → ∀ e', ExprRep nodes i e' → e = e' := by
  intro i e h
  refine ExprRep.rec
    (motive_1 := fun i e _ => ∀ e', ExprRep nodes i e' → e = e')
    (motive_2 := fun a b _ => ∀ b', ArgsRep nodes a b' → b = b')
    (motive_3 := fun a b _ => ∀ b', FactorsRep nodes a b' → b = b')
    (motive_4 := fun a b _ => ∀ b', BranchesRep nodes a b' → b = b')
    (motive_5 := fun a b _ => ∀ b', List.Forall₂ (ExprRep nodes) a b' → b = b')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;>
    intros <;> cases_lastE <;> simp_all <;> efun_close


end Lemma.Link.Encode
