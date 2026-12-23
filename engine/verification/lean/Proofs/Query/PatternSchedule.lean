module
public import Proofs.Query.PatternSupport

@[expose] public section

namespace Lemma.Ir.PatternWitness

open QueryFinitePattern DecisionSchedule

variable {c : Ctx} {A : Annotations} {π g : Place} {k p : Key} {es : List Entry}
  {support supplied paths : List Key} {guards : List Place} {b : Bool}

/-- The pointwise pass does not quantify over matching keys. It tests
the actual representative, including missingness and row sites. -/
def Point (c : Ctx) (A : Annotations) (π g : Place) (b : Bool) (k : Key) : Prop :=
  ViableDemand c A π k ∧ ¬ SplitExclusion c A g (.decision b) k π

theorem finite_witness (law : TotalLaw c es) (entry : HasEntry es π)
    (basis : Supports c A es support)
    (covered : ∀ j, c.req j ≠ none → j ∈ supplied) (family : Represents p support paths) :
    Witness c A π g b p ↔ ∃ q ∈ paths, Point c A π g b (fill (fresh supplied) q) := by
  constructor
  · rintro ⟨k,hit,viable,keep⟩
    obtain ⟨q,mem,matchKey,all⟩ := family.2 k hit
    have filled := fill_matches q (index := fresh supplied) (Nat.succ_pos _)
    obtain ⟨_,_,_,_,_,absent,sited⟩ := viable.1
    have missing := fill_missing covered matchKey absent
    have sites := finP_rowsSited_move
      ((finP_matches matchKey).1.trans (finP_matches filled).1.symm)
      (finP_matches filled).2 sited
    have move : ∀ ρ, HasEntry es ρ → SourceDemand c A ρ k →
        SourceDemand c A ρ (fill (fresh supplied) q) := by
      intro ρ reached need
      obtain ⟨a,ha,hk,transport⟩ := basis ρ reached k need
      exact transport _ (all a ha hk _ filled) missing sites
    exact ⟨q,mem,viable_move law entry move viable,
      fun drop => keep (exclusion_move law entry move drop)⟩
  · rintro ⟨q,mem,point⟩
    exact ⟨_,family.1 q mem _ (fill_matches q (Nat.succ_pos _)),point⟩

/-- Only point tests at the finite representatives are required. No
pointwise test of a different path, guard or decision is assumed. -/
theorem scheduled {point : Place → Bool → Key → Bool}
    (law : TotalLaw c es) (entry : HasEntry es π)
    (basis : Supports c A es support)
    (covered : ∀ j, c.req j ≠ none → j ∈ supplied)
    (correct : ∀ h ∈ π :: guards, ∀ d, ∀ a ∈ paths, ∀ q ∈ representatives support a,
      point h d (fill (fresh supplied) q) = true ↔
        Point c A π h d (fill (fresh supplied) q)) :
    p ∈ needed (test point (fresh supplied) (representatives support)) paths π guards ↔
      p ∈ paths ∧ PatternNeeded c A π {h | h ∈ guards} p := by
  apply needed_iff
  intro h active d a mem
  rw [test,List.any_eq_true,finite_witness law entry basis covered (representatives_spec a support)]
  exact exists_congr fun q => and_congr_right (correct h active d a mem q)

/-- A finite family works for all target entries, all path lists and
every guard. No finite bound on the caller's row indices is assumed. -/
theorem finite_schedule (setup : Setup c A) (law : TotalLaw c es) :
    ∃ support supplied : List Key, ∀ target, HasEntry es target → ∀ h d a,
      Witness c A target h d a ↔ ∃ q ∈ representatives support a,
        Point c A target h d (fill (fresh supplied) q) := by
  obtain ⟨patterns,basis⟩ := finite_support setup law
  let keys := setup.intake.finite.toFinset.toList
  have covered : ∀ j, c.req j ≠ none → j ∈ keys := by
    intro j present
    simpa [keys] using present
  exact ⟨patterns,keys,fun _ entry _ _ a =>
    finite_witness law entry basis covered (representatives_spec a patterns)⟩

end Lemma.Ir.PatternWitness
