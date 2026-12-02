module
public import Specification.Link.Plan

/-! What the assembly of `plan.reports` needs of `Facts::new` beyond `Decisions`, and the statement
that the assembly proof proves.

`Decisions` has `Decide.memberOk` for `member_ok`, which builds its own `Facts`; the assembly calls
`member_ok_with` and `Facts::request_rows` on the `Facts` that `Shared::new` builds once, and takes
`Facts::applications` as the applications of `Lengths` and of `acyclic`. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir

namespace Lemma.Link

/-- `Decide.reports` with the one premise that `Decide.ranked` needs and `Decide.reports` does not
state: `AnnRepAll` (`Ranked` reads `A.member` and `A.unitRank` where `AnnRep` says nothing, and the
Rust reads its entries there). -/
def Decide.reportsFit : Prop :=
  ∀ (d : PlanData) (P : Program) (A : Annotations) (L : Limits), PlanRep d P A L →
    P.Representable → Annotations.Representable P A → L.Representable →
    AnnRepAll d.annotations A →
    ∃ v, plan.reports d.program d.annotations d.limits = .ok v ∧
      (∃ xs, List.Forall₂ ReportRep v.val xs) ∧
      ∀ xs, List.Forall₂ ReportRep v.val xs → xs.Nodup ∧ ∀ x, x ∈ xs ↔ x ∈ Reports P A L

end Lemma.Link
