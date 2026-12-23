module
public import Proofs.Query.PatternRounds
public import Proofs.Query.PathDemand

@[expose] public section

namespace Lemma.Ir.PatternWitness

variable {c : Ctx} {A : Annotations} {π g : Place} {p : Key} {es : List Entry}
    {guards : List Place} {facts : Facts}

/-- Intersect two patterns once. Any shared position can be filled with
one to obtain a concrete match, irrespective of how many rows are open. -/
theorem Facts.Correct.hits (ok : facts.Correct c A es guards) (entry : HasEntry es π) :
    facts.hits p π = true ↔ PathSource c A p π := by
  rw [Facts.hits,List.any_eq_true]
  constructor
  · rintro ⟨q,hq,over⟩
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp over
    obtain ⟨hit,other⟩ := overlap_spec.mp ⟨d,hd,fill_matches d (index := 1) le_rfl⟩
    exact ⟨_,hit,((ok π entry).1 _).mpr ⟨q,hq,other⟩⟩
  · rintro ⟨k,hit,need⟩
    obtain ⟨q,hq,other⟩ := ((ok π entry).1 k).mp need
    obtain ⟨d,hd,_⟩ := overlap_spec.mpr ⟨hit,other⟩
    exact ⟨q,hq,Option.isSome_iff_exists.mpr ⟨d,hd⟩⟩

theorem Facts.Correct.retain [DecidableEq Place] (ok : facts.Correct c A es (π :: guards))
    (law : TotalLaw c es) (entry : HasEntry es π) :
    facts.retain c.prog (es.map Entry.place) guards π p = true ↔
      PathActive c A π {g | g ∈ guards} p := by
  rw [Facts.retain,Bool.and_eq_true,ok.viable (fun h => ok.hits h) law entry,
    List.all_eq_true,PathActive]
  refine and_congr_right (fun _ => ?_)
  have mem : ∀ g, g ∈ insert π {g | g ∈ guards} ↔ g ∈ π :: guards := by simp
  simp only [mem]
  apply forall_congr'
  intro g
  apply forall_congr'
  intro active
  simp only [Bool.or_eq_true,decide_eq_true_eq,ok.rounds (fun h => ok.hits h) law entry active,
    Bool.exists_bool]

end Lemma.Ir.PatternWitness
