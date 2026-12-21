module
public import Proofs.Plan.TypesOp7

/-! `Decide.opType` for the literals that `literal_of` makes.

`Decide.opType` (`Specification/Link/Plan.lean`) holds of every `Literal.Whole k` that `LitRep` allows,
and that is more than the Rust makes: `literal_of` gives `Whole` only for a number of at most 64
bits, and for `k` with `2^64 ≤ |k|` the multiplication `k * exponent` of `dim_scale` overflows an
`i128` and the Rust fails instead of giving a value. `TypesOpType` is `Decide.opType` for the
literals `Whole k` with `|k| < 2^64`. It is `Decide.opType` as soon as `LitRep` says that of `Whole`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

def TypesOpType : Prop :=
  ∀ (op : ir.syntax.Op) (elems : Slice ir.syntax.Elem)
    (lits : Slice plan.types.Literal) (Es : List Elem) (ls : List (Option ℚ)),
    List.Forall₂ ElemRep elems.val Es → List.Forall₂ LitRep lits.val ls → Es.length = ls.length →
    (∀ lit ∈ lits.val, ∀ k, lit = .Whole k → k.val.natAbs < 2 ^ 64) →
    ∃ o, plan.types.op_type op elems lits = .ok o ∧
      match o with
      | some e => ∃ E, ElemRep e E ∧ Lemma.Ir.opType (opIr op) (Es.zip ls) = some E
      | none => Lemma.Ir.opType (opIr op) (Es.zip ls) = none ∨
          ∀ E, Lemma.Ir.opType (opIr op) (Es.zip ls) = some E →
            ∃ d, E = .measure (.dimension d) ∧ ¬ d.Fits64

theorem TypesOpType_proof : TypesOpType := by
  intro op elems lits Es ls hF hL hlen hk
  obtain ⟨o, ho, hr⟩ := Lemma.Proofs.spec_imp_exists (Tt_op_type_shape op elems lits Es ls hF hL hlen hk)
  rcases o with ⟨o,⟨⟩⟩
  cases o with
  | Err => contradiction
  | Ok e =>
    refine ⟨e,?_,hr⟩
    unfold plan.types.op_type
    unfold dimBuffer at ho
    simp only [ho,bind_ok,uncurry,plan.types.copied]

/-- `Decide.opType` follows when every literal of `LitRep` is bounded, as the ones of
`literal_of` are. -/
theorem opType_of_bounded
    (hb : ∀ (lit : plan.types.Literal) (l : Option ℚ), LitRep lit l →
      ∀ k, lit = .Whole k → k.val.natAbs < 2 ^ 64) : Decide.opType := by
  intro op elems lits Es ls hF hL hlen
  refine TypesOpType_proof op elems lits Es ls hF hL hlen ?_
  intro lit hlit k hk
  obtain ⟨i, hi⟩ := List.getElem_of_mem hlit
  obtain ⟨l, _, hrep⟩ := Tt_F2_get' hL i lit (by rw [List.getElem?_eq_getElem hi.1, hi.2])
  exact hb lit l hrep k hk

end Lemma.Link
