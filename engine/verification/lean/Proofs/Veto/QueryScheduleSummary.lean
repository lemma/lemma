module
public import Proofs.Veto.QueryScheduleRegion

@[expose] public section

namespace Lemma.Ir.QuerySchedule

open Execution.Conditions PatternWitness PatternWitness.Work Lemma.Link.QueryContract

variable {c : Ctx} {es : List Entry} {d : Region c} {p : Key} {guards : List Place}
  {sources : Place → List Key} {answers : Place → RequiredKeys}

private theorem pending_hits (setup : Setup c c.ann) (law : TotalLaw c es)
    (rows : ∀ q, HasEntry es q → d.active q → PendingKeys c es q (sources q))
    (q : Place) (entry : HasEntry es q) (inside : d.active q) {f : Facts}
    (given : f.sources = sources) :
    f.hits p q = true ↔ PathSource c c.ann p q := by
  classical
  obtain ⟨full,correct⟩ := facts_exist setup law
  let extended : Facts := { full with sources := fun y => if d.active y then sources y else full.sources y }
  have ok : extended.Correct c c.ann es [] := by
    intro y mem
    refine ⟨?_,(correct [] y mem).2⟩
    by_cases active : d.active y
    · obtain ⟨_,_,_,_,_,_,_,input,cl,rep⟩ := rows y mem active
      simpa only [extended,active,↓reduceIte] using rep.patterns input cl
    · simpa only [extended,active,↓reduceIte] using (correct [] y mem).1
  simpa only [Facts.hits,extended,inside,↓reduceIte,given] using ok.hits (p := p) entry

/-- An empty-key column and the pending paths of active rows supply
all the summary facts. No source representation is assumed for other rows. -/
theorem local_summary [DecidableEq Place] (setup : Setup c c.ann) (law : TotalLaw c es)
    (rows : ∀ q, HasEntry es q → d.active q → PendingKeys c es q (sources q))
    (seeds : ∀ q, HasEntry es q → ((answers q).test [] = true ↔ d.seed q [])) :
    LocalFacts d es c.ann guards p (summary c.prog es sources answers) := by
  constructor
  · intro q entry inside
    exact pending_hits setup law rows q entry inside rfl
  · intro q entry inside
    simp only [summary,Bool.not_eq_true',← Bool.not_eq_true,seeds _ entry,Region.seed,
      inside,true_implies,ReportedRequired.empty_iff setup,not_not]
  · intro g _ q entry _
    simp only [summary,decide_eq_true_eq,(ConditionAt.flags_spec law.1 g).2,entry,true_and]
  · intro g _ b q entry
    let same := fun y => decide (y ∈ ConditionAt.flags es g)
    have aligned : ∀ y, HasEntry es y → (same y = true ↔ ConditionAt c.prog g y) := by
      intro y mem
      simp only [same,decide_eq_true_eq,(ConditionAt.flags_spec law.1 g).2,mem,true_and]
    have rules := d.closure (b := b) setup law seeds aligned
    simp only [summary,decide_eq_true_eq]
    exact (finished rules (indexed _ law.1.1) _ _ [] (Nat.le_refl _)
      (initial law.1.1) .nil (List.nil_subset _) (by simp)).2.2 q entry

end Lemma.Ir.QuerySchedule
