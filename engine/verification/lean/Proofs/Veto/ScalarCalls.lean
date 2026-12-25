module
public import Proofs.Veto.ScalarExact
public import Proofs.Veto.ScalarPublicRequired

@[expose] public section

namespace Lemma.Link.QueryContract

open Lemma.Ir Lemma.Ir.ScalarRoutes Lemma.Ir.PatternWitness.Work

variable [DecidableEq Place] {c : Ctx} {es : List Entry}
  {answers : Place → RequiredKeys} {sources : Place → List Key}

/-- The worklist can use the actual pending rows, with any additional
guards and any order of passes. It selects a matching source exactly
for relevant keys and reports exactly the globally indispensable keys.
No paths from the structural proof are enumerated by either decision. -/
theorem scalar_calls {D : Definition} {m : MemberDecl} {l owner : Nat} {x : Expr}
    {ranges : Bool → Set Value} {routes : Bool → Paths}
    (setup : Setup c.empty c.ann)
    (law : TotalLaw c.empty es)
    (seeds : ∀ k y, HasEntry es y → ((answers y).test k = true ↔ ReportedRequired c.empty c.ann y k))
    (rows : ∀ y, HasEntry es y → PendingKeys c.empty es y (sources y))
    (root : RootGuard c D l m) (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d))
    (guards : List Place) (active : guardPlace c l ∈ guards) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame owner,x⟩
    ((∃ p ∈ sources π, Key.Matches p k ∧
      select (summary c.prog es sources answers) c.prog (es.map Entry.place)
        guards π p = true) ↔ SemanticOpen c.empty c.ann π k) ∧
    (mandatory c.prog es (fun y => (answers y).test k) π guards = true ↔
      SemanticRequired c.empty c.ann π k) := by
  intro π
  have entry := law.2.1 π (.root target)
  obtain ⟨selection,required⟩ := conditional_calls (c := c.empty) setup law seeds rows entry guards
  have member : guardPlace c l ∈ {g | g ∈ guards} := active
  have result := exact_inputs setup root target regions member k
  refine ⟨⟨?_,?_⟩,(required k).trans result.2.2.2.1⟩
  · rintro ⟨p,_,matched,keep⟩
    obtain ⟨d,pass⟩ := ((selection p).mp keep).2 _ (Set.mem_insert_of_mem π member)
    exact result.2.2.2.2.1.mpr ⟨d,(regions d).retained root matched pass⟩
  · intro needed
    have refined := result.2.2.1.mpr needed
    obtain ⟨_,_,_,_,_,_,_,hin,cl,rep⟩ := rows π entry
    obtain ⟨p,mem,hit⟩ := (rep.patterns hin cl k).mp refined.1.1
    refine ⟨p,mem,hit,(selection p).mpr (PatternOpen.active ?_)⟩
    intro g hg
    refine ⟨k,hit,refined.1,?_⟩
    intro h hh
    obtain rfl : h = g := Set.mem_singleton_iff.mp hh
    exact refined.2 h hg

omit [DecidableEq Place] in
theorem scalar_public_required {D : Definition} {m : MemberDecl} {l owner : Nat} {x : Expr}
    {ranges : Bool → Set Value} {routes : Bool → Paths}
    (setup : Setup c.empty c.ann)
    (root : RootGuard c D l m) (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d)) :
    ExactRequired c.empty ⟨c.rootInstance.frame owner,x⟩ := by
  apply ExactRequired.of_root setup target
  intro k
  exact (exact_inputs setup root target regions (Set.mem_univ _) k).2.2.2.1

end Lemma.Link.QueryContract
