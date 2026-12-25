module
public import Proofs.Query.ConditionKey
public import Proofs.Query.PublicLaws

@[expose] public section

namespace Lemma.Ir

def RequiredKeys.test : RequiredKeys → Key → Bool
  | .all, _ => true
  | .keys ks,k => decide (k ∈ ks)

/-- The public answer has already incorporated every required split.
Only the call at the queried place is needed to read its membership bit. -/
theorem Answering.required_test {F : Functions} {W : Works} {c : Ctx} {A : Annotations}
    {es : List Entry} {π : Place} {reply : RequiredKeys}
    (a : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned es)
    (entry : HasEntry es π) (call : F.required c A π = .returned reply) (k : Key) :
    reply.test k = true ↔ Required c A π k := by
  have required := (a.2.2.2.2.2 c A es π precision fits setup total entry).2.2.sound
    _ call
  cases reply with
  | all =>
    exact iff_of_true rfl (required k)
  | keys keys =>
    simpa only [RequiredKeys.test,decide_eq_true_eq] using (required.2 k).symm

/-- The bits read back from public answers characterize the final
predicate. The accepting solver's initial columns are specified below. -/
theorem Answering.seed {F : Functions} {W : Works} {c : Ctx} {A : Annotations}
    {es : List Entry} {answers : Place → RequiredKeys}
    (a : Answering F W) (precision : c.δ = F.precision)
    (fits : c.Representable) (setup : Setup c A) (total : F.total c A = .returned es)
    (calls : ∀ π, HasEntry es π → F.required c A π = .returned (answers π))
    (k : Key) (π : Place) (entry : HasEntry es π) :
    (answers π).test k = true ↔ Required c A π k :=
  a.required_test precision fits setup total entry (calls π entry) k

namespace PatternWitness.Work

variable [DecidableEq Place] {c : Ctx} {A : Annotations} {π g : Place}
  {es : List Entry} {sources : Place → List Key} {answers : Place → RequiredKeys}

/-- The empty key detects impossibility. Both decision passes reuse
the accepting answers, including their universal result. -/
def summary (P : Program) (es : List Entry) (sources : Place → List Key)
    (answers : Place → RequiredKeys) : Facts :=
  let blocked := fun y => (answers y).test []
  ⟨sources,fun y => !blocked y,fun g b =>
    let impossible := restrict P es blocked g b
    fun y => decide (y ∈ impossible),fun g =>
    let same := ConditionAt.flags es g
    fun y => decide (y ∈ same)⟩

theorem summary_correct (setup : Setup c A) (law : TotalLaw c es)
    (patterns : ∀ y, HasEntry es y → ∀ k, SourceDemand c A y k ↔
      ∃ p ∈ sources y, Key.Matches p k)
    (seeds : ∀ y, HasEntry es y → ((answers y).test [] = true ↔ ReportedRequired c A y []))
    (guards : List Place) :
    (summary c.prog es sources answers).Correct c A es guards := by
  intro y inside
  refine ⟨patterns _ inside,?_,fun g _ => ⟨fun b => ?_,?_⟩⟩
  · simp only [summary,Bool.not_eq_true',← Bool.not_eq_true,seeds _ inside,
      ReportedRequired.empty_iff setup,not_not]
  · simp only [summary,decide_eq_true_eq,restrict_spec setup law seeds inside,SplitRequired.accepting]
  · simp only [summary,decide_eq_true_eq,(ConditionAt.flags_spec law.1 g).2,inside,true_and]

end PatternWitness.Work
end Lemma.Ir
