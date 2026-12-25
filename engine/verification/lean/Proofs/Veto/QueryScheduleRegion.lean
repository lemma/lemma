module
public import Proofs.Veto.QueryScheduleDemand

/-! Only the active rows need facts about their paths. A missing row
outside the region is marked blocked for every decision. -/

@[expose] public section

namespace Lemma.Ir.QuerySchedule

open Execution.Conditions PatternWitness PatternWitness.Work ScalarSchedule

variable {c : Ctx} {A : Annotations} {π g : Place} {p : Key} {guards : List Place}
  {es : List Entry} {d : Region c} {f full : Facts} {b : Bool}

structure LocalFacts (d : Region c) (es : List Entry) (A : Annotations)
    (guards : List Place) (p : Key) (f : Facts) : Prop where
  hits : ∀ q, HasEntry es q → d.active q → (f.hits p q = true ↔ PathSource c A p q)
  can : ∀ q, HasEntry es q → d.active q → (f.can q = true ↔ CanValue (c.accepting A).ctx A q)
  same : ∀ g ∈ guards, ∀ q, HasEntry es q → d.active q → (f.aligned g q = true ↔ ConditionAt c.prog g q)
  blocked : ∀ g ∈ guards, ∀ b q, HasEntry es q →
    (f.blocked g b q = true ↔ (d.active q → SplitRequired c A g (.decision b) q []))

private theorem hits_eq (localFacts : LocalFacts d es A guards p f)
    (ok : full.Correct c A es guards) : ∀ q, HasEntry es q → d.active q → f.hits p q = full.hits p q := by
  intro q mem active
  exact Bool.eq_iff_iff.mpr ((localFacts.hits q mem active).trans (ok.hits mem).symm)

private theorem viable (localFacts : LocalFacts d es A guards p f)
    (ok : full.Correct c A es guards) (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π) :
    f.viable π (f.hits p) = true ↔ ViableSources c A π (PathSource c A p) := by
  have hits := hits_eq localFacts ok
  have can : ∀ q, HasEntry es q → d.active q → f.can q = full.can q := by
    intro q mem active
    exact Bool.eq_iff_iff.mpr ((localFacts.can q mem active).trans (ok q mem).2.1.symm)
  rw [← ok.viable (has := full.hits p) (fun h => ok.hits h) law entry]
  rcases π with ⟨Φ,e⟩
  simp only [Facts.viable,hits _ entry inside,can _ entry inside]
  split
  · rename_i x test y ty
    have testEntry := part_entry law entry (p := test)
      (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])
    have left := part_entry law entry (p := x)
      (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])
    have right := part_entry law entry (p := y)
      (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])
    have guard : d.active ⟨Φ,test⟩ := d.closed inside (.choose (by simp))
    have no : d.active ⟨Φ,x⟩ := d.closed inside (.choose (.inl rfl))
    have yes : d.active ⟨Φ,y⟩ := d.closed inside (.choose (by simp))
    rw [hits _ testEntry guard,hits _ left no,hits _ right yes,can _ left no,can _ right yes]
  · rfl

variable [DecidableEq Place]

private theorem step {marks kept : List Place} (localFacts : LocalFacts d es A guards p f)
    (ok : full.Correct c A es guards) (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π) (scheduled : g ∈ guards)
    (agree : ∀ q, d.active q → (q ∈ marks ↔ q ∈ kept)) :
    f.step c.prog g b (f.hits p) marks π = true ↔
      full.step c.prog g b (full.hits p) kept π = true := by
  have hits := hits_eq localFacts ok
  have blocked : f.blocked g b π = full.blocked g b π := by
    apply Bool.eq_iff_iff.mpr
    rw [localFacts.blocked g scheduled b _ entry,((ok _ entry).2.2 g scheduled).1 b,
      SplitRequired.accepting]
    exact ⟨fun h => h inside,fun h _ => h⟩
  rcases π with ⟨Φ,e⟩
  simp only [Facts.step,hits _ entry inside,blocked,Bool.or_eq_true]
  apply or_congr_right
  split
  · simp only [List.all_eq_true,decide_eq_true_eq]
    exact forall_congr' fun q => forall_congr' fun mem => agree _ (d.closed inside (.strict mem))
  · split
    · rfl
    · rename_i m bind
      obtain ⟨D,hd,hm⟩ := Option.bind_eq_some_iff.mp bind
      simp only [decide_eq_true_eq]
      exact agree _ (d.closed inside (.name hd hm))
  · rename_i x test y ty
    have testEntry := part_entry law entry (p := test)
      (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])
    have guard : d.active ⟨Φ,test⟩ := d.closed inside (.choose (by simp))
    have no : d.active ⟨Φ,x⟩ := d.closed inside (.choose (.inl rfl))
    have yes : d.active ⟨Φ,y⟩ := d.closed inside (.choose (by simp))
    have same : f.aligned g ⟨Φ,test⟩ = full.aligned g ⟨Φ,test⟩ := Bool.eq_iff_iff.mpr
      ((localFacts.same g scheduled _ testEntry guard).trans ((ok _ testEntry).2.2 g scheduled).2.symm)
    simp only [same,hits _ testEntry guard,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      agree _ yes,agree _ no]
  · rfl

theorem closure (localFacts : LocalFacts d es A guards p f)
    (setup : Setup c A) (law : TotalLaw c es) (scheduled : g ∈ guards) :
    Closure es (f.requires c.prog g b (f.hits p)) (fun _ => 0)
      (fun q => d.active q → ExcludesSources c A g (.decision b) (PathSource c A p) q) := by
  classical
  obtain ⟨full,correct⟩ := facts_exist setup law
  have ok := correct guards
  constructor
  · intro q marks entry sound fires inside
    let kept := marks.filter fun y => decide (d.active y)
    have agree : ∀ y, d.active y → (y ∈ marks ↔ y ∈ kept) := by
      intro y active
      simp [kept,active]
    apply ok.step_sound (has := full.hits p) (fun h => ok.hits h) law entry scheduled
      (marks := kept)
    · intro y mem
      obtain ⟨hit,active⟩ := List.mem_filter.mp mem
      exact sound y hit (of_decide_eq_true active)
    · exact (step localFacts ok law inside entry scheduled agree).mp
        ((ready _ _ _ _ _ _ _).mp fires)
  · intro q marks entry stable need
    have outside : ∀ x, HasEntry es x → ¬ d.active x → x ∈ marks := by
      intro x mem inactive
      have seed := (localFacts.blocked g scheduled b x mem).mpr fun hit => absurd hit inactive
      apply stable _ mem
      simp [Facts.requires,seed,Work.pending]
    by_cases inside : d.active q
    · apply ok.step_complete (has := full.hits p) (fun h => ok.hits h) law entry scheduled _ (need inside)
      intro x mem fire
      by_cases active : d.active x
      · exact stable _ mem ((ready _ _ _ _ _ _ _).mpr
          ((step localFacts ok law active mem scheduled (fun _ _ => Iff.rfl)).mpr fire))
      · exact outside x mem active
    · exact outside q entry inside


theorem excluded (localFacts : LocalFacts d es A guards p f)
    (setup : Setup c A) (law : TotalLaw c es) (scheduled : g ∈ guards)
    (inside : d.active π) (entry : HasEntry es π) :
    π ∈ run (f.requires c.prog g b (f.hits p)) (es.map Entry.place) ↔
      ExcludesSources c A g (.decision b) (PathSource c A p) π := by
  have rules := closure (b := b) localFacts setup law scheduled
  exact ((finished rules (indexed _ law.1.1) _ _ [] (Nat.le_refl _)
    (initial law.1.1) .nil (List.nil_subset _) (by simp)).2.2 π entry).trans
      ⟨fun h => h inside,fun h _ => h⟩

theorem select_complete (setup : Setup c A) (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π)
    (localFacts : LocalFacts d es A (π :: guards) p f)
    (cover : ∀ g, Repeated d es g → Terminal c.prog g → g ∈ guards) :
    select f c.prog (es.map Entry.place) guards π p = true ↔ PathActive c A π Set.univ p := by
  obtain ⟨full,correct⟩ := facts_exist setup law
  have schedule := covers_terminal (π := π) (guards := {g | g ∈ guards}) law cover
  rw [← active setup law inside entry schedule,select,Bool.and_eq_true,
    viable localFacts (correct _) law inside entry,List.all_eq_true,PathActive]
  refine and_congr_right (fun _ => ?_)
  have mem : ∀ g, g ∈ insert π {g | g ∈ guards} ↔ g ∈ π :: guards := fun g => by simp
  simp only [mem]
  apply forall_congr'
  intro g
  apply forall_congr'
  intro scheduled
  simp only [Bool.or_eq_true,decide_eq_true_eq,
    excluded localFacts setup law scheduled inside entry,Bool.exists_bool]

end Lemma.Ir.QuerySchedule
