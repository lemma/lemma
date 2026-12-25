module
public import Proofs.Query.ConditionPrefix
public import Proofs.Query.RequiredNeeds

@[expose] public section

namespace Lemma.Ir.Execution.Conditions

open PatternWitness PatternWitness.Work

/-- All gate inputs lie in the same region. The conditional pass uses
    dependencies common to every receiver relation. Projection members
    are settled in the solver's own world before this pass. -/
structure Region (c : Ctx) where
  active : Place → Prop
  closed : ∀ {π σ}, active π → RequiredRule.Needs c (fun _ _ => False) π σ → active σ

namespace Region

variable {c : Ctx} {es : List Entry} {g π : Place} {k : Key}
  {base same : Place → Bool} {b : Bool}

def of_receiver (active : Place → Prop) {R : Place → Instance → Prop}
    (closed : ∀ {y z}, active y → RequiredRule.Needs c R y z → active z) : Region c :=
  ⟨active,fun inside need => closed inside (Lemma.Link.RequiredLoop.needs_map
    (fun _ _ _ _ _ _ _ impossible => impossible.elim) need)⟩

def seed (d : Region c) (π : Place) (k : Key) := d.active π → ReportedRequired c c.ann π k

def split (d : Region c) (g : Place) (b : Bool) (π : Place) (k : Key) :=
  d.active π → SplitRequired c c.ann g (.decision b) π k

variable [DecidableEq Place]

/-- Every input that can fire a gate inside the region is itself inside. -/
private theorem restrict_marks (d : Region c) {marks kept : List Place}
    (inside : d.active π) (keep : ∀ y, d.active y → y ∈ marks → y ∈ kept)
    (fire : (gate c.prog base same b π).Fires marks) :
    (gate c.prog base same b π).Fires kept := by
  rcases π with ⟨Φ,e⟩
  unfold gate at *
  dsimp only at fire ⊢
  revert fire
  split
  · simp [Gate.Fires,Work.pending]
  split
  · split
    · simp [Gate.Fires,Work.pending]
    · rename_i m bind
      obtain ⟨D,hd,hm⟩ := Option.bind_eq_some_iff.mp bind
      intro fire
      simp only [Gate.any_iff,List.mem_singleton,exists_eq_left] at fire ⊢
      exact keep _ (d.closed inside (.name hd hm)) fire
  · rename_i defaultExpr test body ty eq
    have guard : d.active ⟨Φ,test⟩ := d.closed inside (.choose (by simp))
    have yes : d.active ⟨Φ,body⟩ := d.closed inside (.choose (by simp))
    have no : d.active ⟨Φ,defaultExpr⟩ := d.closed inside (.choose (.inl rfl))
    simp only [Gate.choice_iff]
    intro fire
    rcases fire with hit | arms
    · exact .inl (keep _ guard hit)
    right
    revert arms
    split
    · split
      · exact keep _ yes
      · exact keep _ no
    · exact fun arms => ⟨keep _ yes arms.1,keep _ no arms.2⟩
  · simp only [Gate.any_iff]
    intro fire
    obtain ⟨y,mem,seen⟩ := fire
    refine ⟨y,mem,keep _ ?_ seen⟩
    obtain ⟨x,part,rfl⟩ := List.mem_map.mp mem
    exact d.closed inside (.strict part)

/-- Seeding every key outside the region leaves the split computation exact
    on the region, even if the accepting round did not finish other rows. -/
theorem closure (d : Region c) (setup : Setup c c.ann) (law : TotalLaw c es)
    (required : ∀ q, HasEntry es q → (base q = true ↔ d.seed q k))
    (aligned : ∀ q, HasEntry es q → (same q = true ↔ ConditionAt c.prog g q)) :
    Closure es (inputs (gate c.prog base same b)) (allowanceAt (gate c.prog base same b))
      (fun x => d.split g b x k) := by
  classical
  let plain := fun q => decide (ReportedRequired c c.ann q k)
  have meaning : Inputs c c.ann es g k plain same :=
    ⟨setup,law,fun q _ => decide_eq_true_iff,aligned⟩
  have agree : ∀ q, HasEntry es q → d.active q →
      gate c.prog base same b q = gate c.prog plain same b q := by
    intro q entry inside
    have eq : base q = true ↔ plain q = true := by
      rw [required q entry,meaning.required q entry]
      exact ⟨fun hit => hit inside,fun hit _ => hit⟩
    simp only [gate,eq]
  constructor
  · intro q marks entry sound fire inside
    change (gate c.prog base same b q).Fires marks at fire
    rw [agree q entry inside] at fire
    apply meaning.sound (marks := marks.filter fun y => decide (d.active y)) entry
    · intro y mem
      obtain ⟨hit,active⟩ := List.mem_filter.mp mem
      exact sound y hit (of_decide_eq_true active)
    · exact d.restrict_marks inside (fun y active hit => List.mem_filter.mpr
        ⟨hit,decide_eq_true active⟩) fire
  · intro q marks entry stable req
    have outside : ∀ y, HasEntry es y → ¬ d.active y → y ∈ marks := by
      intro y mem absent
      have seedHit := (required y mem).mpr (fun active => (absent active).elim)
      apply stable _ mem
      simp [inputs,allowanceAt,gate,seedHit,Work.pending]
    by_cases inside : d.active q
    · apply meaning.least entry _ (req inside)
      intro y mem fire
      by_cases active : d.active y
      · apply stable _ mem
        change (gate c.prog base same b y).Fires marks
        rwa [agree y mem active]
      · exact outside y mem active
    · exact outside q entry inside

end Region
end Lemma.Ir.Execution.Conditions
