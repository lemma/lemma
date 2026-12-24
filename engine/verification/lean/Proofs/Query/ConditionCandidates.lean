module
public import Proofs.Query.ConditionSummary

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {π g : Place} {k : Key} {guards : Set Place}

theorem MustFor.empty_all {R : Place → Instance → Prop} (h : MustFor c R π []) :
    MustFor c R π k := .never fun can => h.nonempty_key can rfl

theorem SplitMust.empty_all {r : GuardResult} (h : SplitMust c A g r π []) :
    SplitMust c A g r π k := by
  generalize eq : ([] : Key) = x at h
  induction h with
  | base old => rw [← eq] at old; exact .base old.empty_all
  | strict part _ ih => exact .strict part (ih eq)
  | «name» hd hm _ ih => exact .name hd hm (ih eq)
  | inspect hit => exact (hit.nonempty_key eq.symm).elim
  | guard _ ih => exact .guard (ih eq)
  | ways _ _ yes no => exact .ways (yes eq) (no eq)
  | branch aligned _ _ yes no =>
    exact .branch aligned (fun test => yes test eq) (fun test => no test eq)

theorem RefinedMust.empty_all (h : RefinedMust c A π guards []) :
    RefinedMust c A π guards k := by
  rw [RefinedMust.decisions] at h ⊢
  rcases h with old | ⟨guard,inside,yes,no⟩
  · exact .inl old.empty_all
  · exact .inr ⟨guard,inside,yes.empty_all,no.empty_all⟩

namespace PatternWitness.Work

variable [DecidableEq Place] {es : List Entry} {answers : Place → MustKeys}
  {choices : List Place} {keys : List Key}

/-- The keys of finite answers are the only candidates. Universal rows
supply the same bit for every candidate, including the empty path. -/
def Candidates (es : List Entry) (answers : Place → MustKeys) (keys : List Key) :=
  ∀ y, HasEntry es y → ∀ ks, answers y = .keys ks → ∀ k ∈ ks, k ∈ keys

theorem finite_origin (setup : Setup c A) (law : TotalLaw c es)
    (entry : HasEntry es π) (finite : ¬ RefinedMust c A π {g | g ∈ choices} [])
    (hit : RefinedMust c A π {g | g ∈ choices} k) :
    ∃ y, HasEntry es y ∧ ReportedMust c A y k ∧ ¬ ReportedMust c A y [] := by
  classical
  by_contra absent
  let base := fun y => decide (ReportedMust c A y [])
  have universal : ∀ y, HasEntry es y → (base y = true ↔ ReportedMust c A y []) :=
    fun _ _ => decide_eq_true_eq.to_iff
  have same : ∀ y, HasEntry es y → (base y = true ↔ ReportedMust c A y k) := by
    intro y mem
    rw [universal _ mem]
    constructor
    · intro yes
      have impossible := (ReportedMust.empty_iff setup).mp yes
      exact (ReportedMust.bounds setup).1 (.never fun can =>
        impossible (CanValueFor.program (c := c) (t := (c.accepting A).ctx) rfl can))
    · exact fun need => Classical.byContradiction fun no => absent ⟨y,mem,need,no⟩
  apply finite
  exact (mandatory_spec setup law universal entry).mp ((mandatory_spec setup law same entry).mpr hit)

theorem candidate_required (setup : Setup c A) (law : TotalLaw c es)
    (seeds : ∀ j y, HasEntry es y → ((answers y).test j = true ↔ ReportedMust c A y j))
    (entry : HasEntry es π) (cover : Candidates es answers keys)
    (finite : ¬ RefinedMust c A π {g | g ∈ choices} [])
    (hit : RefinedMust c A π {g | g ∈ choices} k) : k ∈ keys := by
  obtain ⟨y,mem,need,no⟩ := finite_origin setup law entry finite hit
  have yes := (seeds k y mem).mpr need
  cases answer : answers y with
  | all => exact (no ((seeds _ y mem).mp (by rw [answer]; rfl))).elim
  | keys ks =>
    rw [answer] at yes
    exact cover y mem ks answer k (by simpa [MustKeys.test] using yes)

/-- Filter the stable candidate order once. A successful empty-key
decision stands for all paths, including paths absent from the table. -/
def collect (P : Program) (es : List Entry) (answers : Place → MustKeys) (π : Place)
    (choices : List Place) (keys : List Key) : MustKeys :=
  let check := fun k => mandatory P es (fun y => (answers y).test k) π choices
  if check [] then .all else .keys (keys.filter check)

theorem collect_exact (setup : Setup c A) (law : TotalLaw c es)
    (seeds : ∀ j y, HasEntry es y → ((answers y).test j = true ↔ ReportedMust c A y j))
    (entry : HasEntry es π) (cover : Candidates es answers keys) :
    (collect c.prog es answers π choices keys).Spells k ↔
      RefinedMust c A π {g | g ∈ choices} k := by
  simp only [collect]
  split
  · rename_i all
    exact iff_of_true trivial ((mandatory_spec setup law (seeds []) entry).mp all).empty_all
  · rename_i finite
    simp only [MustKeys.Spells,List.mem_filter,mandatory_spec setup law (seeds _) entry]
    exact ⟨And.right,fun hit => ⟨candidate_required setup law seeds entry cover (mt (mandatory_spec setup law (seeds []) entry).mpr finite) hit,hit⟩⟩

end PatternWitness.Work
end Lemma.Ir
