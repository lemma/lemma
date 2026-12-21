module
public import Proofs.Plan.ScopeFits

/-! A bound on the number of operands used by name resolution. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem scopeA_len_le_sum {es : List Expr} {ns : List Nat}
    (h : List.Forall₂ scopeA_Cnt es ns) : ns.length ≤ ns.sum := by
  induction h with
  | nil => simp
  | cons hc _ ih => have := hc.pos; simp; omega

end Lemma.Link
