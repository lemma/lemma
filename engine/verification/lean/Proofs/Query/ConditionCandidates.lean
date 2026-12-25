module
public import Proofs.Query.ConditionSummary

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {π g : Place} {k : Key} {guards : Set Place}

theorem RequiredByFormFor.empty_all {R : Place → Instance → Prop} (h : RequiredByFormFor c R π []) :
    RequiredByFormFor c R π k := .never fun can => h.nonempty_key can rfl

theorem SplitRequired.empty_all {r : GuardResult} (h : SplitRequired c A g r π []) :
    SplitRequired c A g r π k := by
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

theorem RefinedRequired.empty_all (h : RefinedRequired c A π guards []) :
    RefinedRequired c A π guards k := by
  rw [RefinedRequired.decisions] at h ⊢
  rcases h with old | ⟨guard,inside,yes,no⟩
  · exact .inl old.empty_all
  · exact .inr ⟨guard,inside,yes.empty_all,no.empty_all⟩

namespace PatternWitness.Work

variable [DecidableEq Place] {es : List Entry} {answers : Place → RequiredKeys}
  {choices : List Place} {keys : List Key}

/-- The keys of finite answers are the only candidates. Universal rows
supply the same bit for every candidate, including the empty path. -/
def Candidates (es : List Entry) (answers : Place → RequiredKeys) (keys : List Key) :=
  ∀ y, HasEntry es y → ∀ ks, answers y = .keys ks → ∀ k ∈ ks, k ∈ keys

theorem finite_origin (setup : Setup c A) (law : TotalLaw c es)
    (entry : HasEntry es π) (finite : ¬ RefinedRequired c A π {g | g ∈ choices} [])
    (hit : RefinedRequired c A π {g | g ∈ choices} k) :
    ∃ y, HasEntry es y ∧ ReportedRequired c A y k ∧ ¬ ReportedRequired c A y [] := by
  classical
  by_contra absent
  let base := fun y => decide (ReportedRequired c A y [])
  have universal : ∀ y, HasEntry es y → (base y = true ↔ ReportedRequired c A y []) :=
    fun _ _ => decide_eq_true_eq.to_iff
  have same : ∀ y, HasEntry es y → (base y = true ↔ ReportedRequired c A y k) := by
    intro y mem
    rw [universal _ mem]
    constructor
    · intro yes
      have impossible := (ReportedRequired.empty_iff setup).mp yes
      exact (ReportedRequired.bounds setup).1 (.never fun can =>
        impossible (CanValueFor.program (c := c) (t := (c.accepting A).ctx) rfl can))
    · exact fun need => Classical.byContradiction fun no => absent ⟨y,mem,need,no⟩
  apply finite
  exact (mandatory_spec setup law universal entry).mp ((mandatory_spec setup law same entry).mpr hit)

theorem candidate_required (setup : Setup c A) (law : TotalLaw c es)
    (seeds : ∀ j y, HasEntry es y → ((answers y).test j = true ↔ ReportedRequired c A y j))
    (entry : HasEntry es π) (cover : Candidates es answers keys)
    (finite : ¬ RefinedRequired c A π {g | g ∈ choices} [])
    (hit : RefinedRequired c A π {g | g ∈ choices} k) : k ∈ keys := by
  obtain ⟨y,mem,need,no⟩ := finite_origin setup law entry finite hit
  have yes := (seeds k y mem).mpr need
  cases answer : answers y with
  | all => exact (no ((seeds _ y mem).mp (by rw [answer]; rfl))).elim
  | keys ks =>
    rw [answer] at yes
    exact cover y mem ks answer k (by simpa [RequiredKeys.test] using yes)

/-- Filter the stable candidate order once. A successful empty-key
decision stands for all paths, including paths absent from the table. -/
def collect (P : Program) (es : List Entry) (answers : Place → RequiredKeys) (π : Place)
    (choices : List Place) (keys : List Key) : RequiredKeys :=
  let check := fun k => mandatory P es (fun y => (answers y).test k) π choices
  if check [] then .all else .keys (keys.filter check)

theorem collect_exact (setup : Setup c A) (law : TotalLaw c es)
    (seeds : ∀ j y, HasEntry es y → ((answers y).test j = true ↔ ReportedRequired c A y j))
    (entry : HasEntry es π) (cover : Candidates es answers keys) :
    (collect c.prog es answers π choices keys).Spells k ↔
      RefinedRequired c A π {g | g ∈ choices} k := by
  simp only [collect]
  split
  · rename_i all
    exact iff_of_true trivial ((mandatory_spec setup law (seeds []) entry).mp all).empty_all
  · rename_i finite
    simp only [RequiredKeys.Spells,List.mem_filter,mandatory_spec setup law (seeds _) entry]
    exact ⟨And.right,fun hit => ⟨candidate_required setup law seeds entry cover (mt (mandatory_spec setup law (seeds []) entry).mpr finite) hit,hit⟩⟩

end PatternWitness.Work
end Lemma.Ir
