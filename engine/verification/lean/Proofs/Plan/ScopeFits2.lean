module
public import Proofs.Plan.ScopeFits

/-! `fits` of `engine/src/core/plan/scope.rs`: the queue of expressions and evidence. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem scopeA_len_le_sum {es : List Expr} {ns : List Nat}
    (h : List.Forall₂ scopeA_Cnt es ns) : ns.length ≤ ns.sum := by
  induction h with
  | nil => simp
  | cons hc _ ih => have := hc.pos; simp; omega

/-- The weight of the items of the queue that are left. -/
def scopeA_msr (st : List (Usize × plan.AnnRef)) (next : Nat) : Nat :=
  ((st.drop next).map (fun r => wt r.1.val)).sum

end Lemma.Link
