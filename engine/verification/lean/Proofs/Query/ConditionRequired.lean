module
public import Proofs.Query.InspectionReported
public import Proofs.Query.NegativeProbe

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {π : Place} {k : Key}

theorem RequiredKey.bounds (setup : Setup c A) :
    (Must c A π k → RequiredKey c A π k) ∧ (RequiredKey c A π k → SemanticMust c A π k) :=
  (conditional_bounds setup Set.univ).2.2

theorem RequiredKey.required (h : RequiredKey c A π k) (setup : Setup c A) :
    SemanticMust c A π k := (bounds setup).2 h

theorem RequiredKey.probe (setup : Setup c A) (test : Lemma.Link.QueryContract.probe π.expr = true) :
    RequiredKey c A π = ReportedMust c A π := by
  ext key
  refine ⟨?_,fun h => h.refined⟩
  rcases π with ⟨Φ,x⟩
  cases x <;> try contradiction
  case isVeto => exact InspectionScan.refined_iff.mp
  case prim op args =>
    simp only [Lemma.Link.QueryContract.probe] at test
    obtain ⟨rfl,x,rfl⟩ := negativeProbe_iff.mp test
    rintro (base | ⟨g,_,all⟩)
    · exact (ReportedMust.bounds setup).1 base
    · have hit := all (.decision true)
      cases hit with
      | base old => exact (ReportedMust.bounds setup).1 old
      | strict part child =>
        simp only [Expr.strictParts,List.mem_singleton] at part
        subst part
        exact (ReportedMust.negated _ _).mpr (InspectionScan.split_iff.mp child)

end Lemma.Ir
