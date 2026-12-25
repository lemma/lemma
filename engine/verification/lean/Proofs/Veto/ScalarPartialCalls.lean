module
public import Proofs.Veto.ScalarPartialExact

@[expose] public section

namespace Lemma.Link.QueryContract

open Lemma.Ir Lemma.Ir.ScalarRoutes Lemma.Ir.PatternWitness.Work

variable [DecidableEq Place] {c : Ctx} {es : List Entry}
  {answers : Place → RequiredKeys} {sources : Place → List Key}

/-- The two worklist decisions on a partial request with compatible
structural witnesses for the missing keys left by both bounds. -/
theorem scalar_partial_calls {D : Definition} {m : MemberDecl} {l owner : Nat} {x : Expr}
    {r : Set Key} {ranges : Bool → Set Value} {routes : Bool → Paths}
    (empty : Setup c.empty c.ann) (bound : Bounded c routes r)
    (setup : Setup c c.ann)
    (law : TotalLaw c es)
    (seeds : ∀ k y, HasEntry es y → ((answers y).test k = true ↔ ReportedRequired c c.ann y k))
    (rows : ∀ y, HasEntry es y → PendingKeys c es y (sources y))
    (root : RootGuard c D l m) (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d))
    (residual : Remaining c D x r) (cover : Covered c D x routes r)
    (guards : List Place) (active : guardPlace c l ∈ guards) (k : Key) :
    let π : Place := ⟨c.rootInstance.frame owner,x⟩
    ((∃ p ∈ sources π, Key.Matches p k ∧
      select (summary c.prog es sources answers) c.prog (es.map Entry.place)
        guards π p = true) ↔ SemanticOpen c c.ann π k) ∧
    (mandatory c.prog es (fun y => (answers y).test k) π guards = true ↔
      SemanticRequired c c.ann π k) := by
  intro π
  have entry := law.2.1 π (.root target)
  obtain ⟨selection,required⟩ := conditional_calls (c := c) setup law seeds rows entry guards
  have member : guardPlace c l ∈ {g | g ∈ guards} := active
  have result := partial_inputs empty setup bound root target regions residual cover member k
  refine ⟨⟨?_,?_⟩,(required k).trans result.2.2.2.1⟩
  · rintro ⟨p,mem,matched,keep⟩
    obtain ⟨_,_,_,_,_,_,_,hin,cl,rep⟩ := rows π entry
    have source := (rep.patterns hin cl k).mpr ⟨p,mem,matched⟩
    exact result.2.2.2.2.1.mpr (candidate_of_selected empty setup bound root regions residual
      member source matched ((selection p).mp keep))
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
theorem scalar_partial_public_required {D : Definition} {m : MemberDecl} {l owner : Nat} {x : Expr}
    {r : Set Key} {ranges : Bool → Set Value} {routes : Bool → Paths}
    (empty : Setup c.empty c.ann) (bound : Bounded c routes r)
    (setup : Setup c c.ann)
    (root : RootGuard c D l m) (target : c.RootPlace ⟨c.rootInstance.frame owner,x⟩)
    (regions : ∀ d, Region c D l d x (ranges d) (routes d))
    (residual : Remaining c D x r) (cover : Covered c D x routes r) :
    ExactRequired c ⟨c.rootInstance.frame owner,x⟩ := by
  apply ExactRequired.of_root setup target
  intro k
  exact (partial_inputs empty setup bound root target regions residual cover (Set.mem_univ _) k).2.2.2.1

end Lemma.Link.QueryContract
