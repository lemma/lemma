module
public import Proofs.Veto.ScalarBoundary

@[expose] public section

namespace Lemma.Link.QueryContract

open Lemma.Ir Lemma.Ir.ScalarRoutes Lemma.Ir.PatternWitness.Work

variable [DecidableEq Place] {c : Ctx} {es : List Entry}
  {answers : Place → RequiredKeys} {sources : Place → List Key}

/-- The global passes keep the unanswered guard in this family for
every guard schedule. This is a conservative result outside the
fragment with compatible witnesses, even with exact source rows. -/
theorem supplied_zero_calls {D : Definition} {m n : MemberDecl} {l i owner goal : Nat} {ty : Ty}
    (empty : Setup c.empty c.ann) (setup : Setup c c.ann)
    (law : TotalLaw c es)
    (seeds : ∀ k y, HasEntry es y → ((answers y).test k = true ↔ ReportedRequired c c.ann y k))
    (rows : ∀ y, HasEntry es y → PendingKeys c es y (sources y))
    (root : RootGuard c D l m) (missing : c.req [.label l] = none)
    (member : D.member i = some n) (input : n.expr = .given i none)
    (number : n.ty = .elem .number) (zero : c.req [.label i] = some (.num 0))
    (target : c.RootPlace ⟨c.rootInstance.frame owner,
      .choose (.prim .div [.number 1,.name i]) [(.name l,.violate goal [] ty)] ty⟩)
    (guards : List Place) :
    let π : Place := ⟨c.rootInstance.frame owner,
      .choose (.prim .div [.number 1,.name i]) [(.name l,.violate goal [] ty)] ty⟩
    (∃ p ∈ sources π, Key.Matches p [.label l] ∧
      select (summary c.prog es sources answers) c.prog (es.map Entry.place)
        guards π p = true) ∧ (∀ k, ¬ SemanticOpen c c.ann π k) := by
  intro π
  have entry := law.2.1 π (.root target)
  obtain ⟨selection,_⟩ := conditional_calls (c := c) setup law seeds rows entry guards
  obtain ⟨refined,_,_,never⟩ := supplied_zero_boundary setup empty root missing member
    input number zero target {g | g ∈ guards}
  obtain ⟨_,_,_,_,_,_,_,hin,cl,rep⟩ := rows π entry
  obtain ⟨p,mem,hit⟩ := (rep.patterns hin cl [.label l]).mp refined.1.1
  refine ⟨⟨p,mem,hit,(selection p).mpr (PatternOpen.active ?_)⟩,never⟩
  intro g hg
  refine ⟨[.label l],hit,refined.1,?_⟩
  intro h hh
  obtain rfl : h = g := Set.mem_singleton_iff.mp hh
  exact refined.2 h hg

end Lemma.Link.QueryContract
