module
public import Specification.Link.Plan

/-! The reasons of the kind `lengths` (`Reports.lean`: `Spot.Fails`, `Spot.Secondary`, `Long.FailsAt`,
`Long.SecondaryAt`), as `plan::reasons::lengths_reasons` finds them at one spot.

What the function reads of `Shared` is the occurrences of every definition (the count of
`TooManyOccurrences`), the applications (`Lengths.apps`) and the frames of every definition. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The part of `Shared` that `lengths_reasons` reads stands for the Lean data: the occurrences of
each definition with no frames, the applications of the program, and the frames of each definition,
saturated at `planCap`. -/
def LengthsShared (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (L : Limits) (sh : plan.Shared) : Prop :=
  List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
      List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val P.definitions.zipIdx ∧
    List.Forall₂ (ApplicationRep rp ra) sh.facts.applications.val (P.applications A) ∧
    List.Forall₂ (fun (f : U128) (d : Nat) => f.val = Nat.min (P.framesOf A L.rows d) planCap)
      sh.frames.val (List.range P.definitions.length)

/-- The positions of a walk of the Rust (`plan::lengths_reasons::Walked`, the worklist `nodes`): the
position `j` is of the expression `e` at the path `ns` from the root position `0`. The root is the
position `0`; a position after it is the part `index` of the expression of its parent, which is
earlier. Only the expression, the parent and the index of a position are read. -/
inductive WalkedPath (rp : ir.program.Program) (nodes : List plan.lengths_reasons.Walked) :
    Nat → Expr → List Nat → Prop
  | root {w : plan.lengths_reasons.Walked} {e : Expr} :
      nodes[0]? = some w → ExprRep rp.exprs.nodes.val w.expr.val e → WalkedPath rp nodes 0 e []
  | step {j pj : Nat} {w : plan.lengths_reasons.Walked} {e pe : Expr} {ns : List Nat} :
      nodes[j]? = some w → 0 < j → w.parent.val = pj → pj < j →
      WalkedPath rp nodes pj pe ns → pe.parts[w.index.val]? = some e →
      ExprRep rp.exprs.nodes.val w.expr.val e → WalkedPath rp nodes j e (ns ++ [w.index.val])

/-- The flag of a failure of the lengths: `Long.SecondaryAt` asks, at a `given` of a member that the
definition has not, that the evidence of the root fits the root expression (`Ann.Fits`) and that the
path of the position is reached by the walk of the names (`Program.NameStep`: the operand of every
list operator that the path enters the body of has a least element type, `Typed.LeastElem`). The Rust asks
the second with `plan::lengths_reasons::reachable`, which types each such operand with
`typing::least_type`, and only where the first holds. For a walk `nodes` of the root expression `e0`
of a definition `dl`, whose evidence `a0` fits it, at the position `j` of the expression at the path
`ns`: `reachable` ends, and it holds exactly when `NameStep` walks `ns` from the empty scope of `dl`
at `e0`. -/
def FlagLengths : Prop :=
  ∀ (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program) (A : Annotations)
    (d : Usize) (dl : Nat) (nodes : Slice plan.lengths_reasons.Walked) (j : Usize) (e0 ej : Expr)
    (ns : List Nat) (a0 : Ann),
    PlanInputs rp ra P A → NatRep d dl → Ann.Fits a0 e0 → a0.size < nameLimit →
    WalkedPath rp nodes.val 0 e0 [] → WalkedPath rp nodes.val j.val ej ns →
    ∃ b, plan.lengths_reasons.reachable rp d nodes j = .ok b ∧
      (b = true ↔ ∃ Γ' x, Walk P.NameStep ns ⟨dl, []⟩ e0 Γ' x)

/-- `lengths_reasons` appends to `out` reports that stand for exactly the reports of `Reports P A L`
of the kind `lengths` at the spot, each once. The reports found at all the spots are fewer than
`2^62`, so that none is lost to a full `Vec`. -/
def Decide.reasonsLengths : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep d P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    ∀ (sh : plan.Shared), LengthsShared d.program d.annotations P A L sh →
    ∀ (crowded : Bool), (crowded = true ↔ P.TooManyOccurrences A) →
    ∀ (s : plan.reports.Spot) (x : Spot), SpotRep s x →
    ∀ out : alloc.vec.Vec plan.reports.Report, out.val.length ≤ 2 ^ 62 →
      ∃ out', plan.reasons.lengths_reasons d.program d.annotations d.limits sh crowded s out = .ok out' ∧
        ∃ new : List plan.reports.Report, out'.val = out.val ++ new ∧
          (∀ r ∈ new, ∃ y ∈ Reports P A L, y.kind = .lengths ∧ y.spot = x ∧ ReportRep r y) ∧
          (∀ y ∈ Reports P A L, y.kind = .lengths → y.spot = x → ∃ r ∈ new, ReportRep r y) ∧
          new.Pairwise (fun r r' => ∀ y, ReportRep r y → ¬ ReportRep r' y)

end Lemma.Link
