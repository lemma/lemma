module
public import Proofs.Query.PatternPass

@[expose] public section

namespace Lemma.Ir.PatternWitness

open DecisionSchedule

variable {c : Ctx} {A : Annotations} {π g : Place} {k p : Key} {es : List Entry}
  {guards : List Place} {b : Bool} {facts : Facts}

section
variable [DecidableEq Place]
variable {has : Place → Bool} {src : Place → Prop}

/-- Every unfinished round adds at least one place. Counting distinct
places allows the answer to repeat a place. No acyclicity is needed. -/

theorem Facts.Correct.rounds (ok : facts.Correct c A es guards)
    (detects : ∀ {ρ}, HasEntry es ρ → (has ρ = true ↔ src ρ))
    (law : TotalLaw c es) (entry : HasEntry es π) (active : g ∈ guards) :
    π ∈ facts.rounds c.prog (es.map Entry.place) g b has (es.map Entry.place).length ↔
      ExcludesSources c A g (.decision b) src π := by
  let places := es.map Entry.place
  let marks := facts.rounds c.prog places g b has
  have reached : ∀ ρ, ρ ∈ places ↔ HasEntry es ρ := fun _ => List.mem_map
  have next : ∀ n ρ, ρ ∈ marks (n+1) ↔ HasEntry es ρ ∧
      (ρ ∈ marks n ∨ facts.step c.prog g b has (marks n) ρ = true) := by
    intro n ρ
    simp only [marks,Facts.rounds,Facts.advance,List.mem_filter,reached,
      Bool.or_eq_true,decide_eq_true_eq]
  have contained : ∀ n ρ, ρ ∈ marks n → HasEntry es ρ := by
    rintro (_|n) ρ mem
    · cases mem
    · exact ((next n ρ).mp mem).1
  have mono : ∀ n ρ, ρ ∈ marks n → ρ ∈ marks (n+1) := by
    intro n ρ mem
    exact (next n ρ).mpr ⟨contained n ρ mem,.inl mem⟩
  constructor
  · have sound : ∀ n ρ, ρ ∈ marks n → ExcludesSources c A g (.decision b) src ρ := by
      intro n
      induction n with
      | zero => intro ρ mem; cases mem
      | succ n ih =>
        intro ρ mem
        obtain ⟨inside,old|step⟩ := (next n ρ).mp mem
        · exact ih ρ old
        · exact ok.step_sound detects law inside active ih step
    exact sound places.length π
  · intro excluded
    have grow : ∀ n, π ∉ marks n →
        (marks n).toFinset.card < (marks (n+1)).toFinset.card := by
      intro n missing
      apply Finset.card_lt_card
      constructor
      · intro ρ mem
        exact List.mem_toFinset.mpr (mono n ρ (List.mem_toFinset.mp mem))
      · intro stuck
        apply missing
        apply ok.step_complete detects law entry active _ excluded
        intro ρ inside step
        exact List.mem_toFinset.mp (stuck (List.mem_toFinset.mpr
          ((next n ρ).mpr ⟨inside,.inr step⟩)))
    have bound : ∀ n, π ∉ marks n → n < (marks (n+1)).toFinset.card := by
      intro n
      induction n with
      | zero => exact fun h => lt_of_le_of_lt (Nat.zero_le _) (grow 0 h)
      | succ n ih =>
        intro missing
        exact lt_of_le_of_lt (ih (fun h => missing (mono n π h))) (grow (n+1) missing)
    by_contra missing
    have subset : (marks (places.length+1)).toFinset ⊆ places.toFinset := by
      intro ρ mem
      exact List.mem_toFinset.mpr ((reached ρ).mpr (contained _ ρ (List.mem_toFinset.mp mem)))
    exact (Nat.not_lt_of_le ((Finset.card_le_card subset).trans places.toFinset_card_le))
      (bound places.length missing)

theorem Facts.Correct.point (ok : facts.Correct c A es guards)
    (law : TotalLaw c es) (entry : HasEntry es π) (active : g ∈ guards) :
    facts.point c.prog (es.map Entry.place) π g b k = true ↔ Point c A π g b k := by
  simp only [Facts.point,Bool.and_eq_true,decide_eq_true_eq,ok.viable (fun h => ok.has h) law entry,
    ok.rounds (fun h => ok.has h) law entry active,Point,ViableDemand,SplitExclusion]

/-- A schedule reads source patterns and three Boolean facts per
place and decision. The witness test no longer assumes an oracle
for a single key or quantifies over unspecified positions. -/
theorem Facts.Correct.needed_iff {paths supplied : List Key}
    (ok : facts.Correct c A es (π :: guards))
    (law : TotalLaw c es) (entry : HasEntry es π)
    (covered : ∀ j, c.req j ≠ none → j ∈ supplied) :
    p ∈ needed (test (facts.point c.prog (es.map Entry.place) π)
      (fresh supplied) (representatives (facts.support es))) paths π guards ↔
      p ∈ paths ∧ PatternOpen c A π {h | h ∈ guards} p :=
  scheduled law entry ok.support covered (fun _ active _ _ _ _ _ => ok.point law entry active)

end

open Classical in
/-- Existence of the summary is separate from its implementation.
The source patterns use finiteness of the widening analysis. -/
theorem facts_exist (setup : Setup c A) (law : TotalLaw c es) :
    ∃ summary : Facts, ∀ gs, summary.Correct c A es gs := by
  have sources : ∀ ρ, ∃ ps : List Key, HasEntry es ρ →
      ∀ j, SourceDemand c A ρ j ↔ ∃ a ∈ ps, Key.Matches a j := by
    intro ρ
    by_cases h : HasEntry es ρ
    · obtain ⟨e,he,rfl⟩ := h
      obtain ⟨ps,spec⟩ := QueryFinite.demand_pattern setup law he
      refine ⟨ps.toList,fun _ j => ?_⟩
      simpa only [Finset.mem_toList] using spec j
    · exact ⟨[],fun entry => (h entry).elim⟩
  choose paths exactPaths using sources
  refine ⟨⟨paths,fun ρ => decide (CanValue (c.accepting A).ctx A ρ),
    fun h d ρ => decide (SplitRequired (c.accepting A).ctx A h (.decision d) ρ []),
    fun h ρ => decide (ConditionAt c.prog h ρ)⟩,?_⟩
  intro gs ρ entry
  refine ⟨exactPaths ρ entry,?_,?_⟩
  · simp
  · simp

end Lemma.Ir.PatternWitness
