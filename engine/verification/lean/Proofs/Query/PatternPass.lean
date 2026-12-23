module
public import Proofs.Query.PatternSchedule
public import Specification.Ir.PatternPass

@[expose] public section

namespace Lemma.Ir.PatternWitness

variable {c : Ctx} {A : Annotations} {π g : Place} {k p : Key} {es : List Entry}
  {guards : List Place} {b : Bool} {facts : Facts}

theorem matchesKey_iff : matchesKey p k = true ↔ Key.Matches p k := by
  induction p generalizing k with
  | nil => cases k <;> simp [matchesKey,Key.Matches]
  | cons a p ih =>
    unfold Key.Matches at *
    cases a with
    | position i =>
      cases i <;> cases k with
      | nil => simp [matchesKey]
      | cons j ks => cases j <;> simp [matchesKey,Segment.Matches,ih]
    | label | application => cases k <;> simp [matchesKey,Segment.Matches,ih]

theorem Facts.Correct.has (ok : facts.Correct c A es guards) (entry : HasEntry es π) :
    facts.has π k = true ↔ SourceDemand c A π k := by
  rw [Facts.has,List.any_eq_true,(ok π entry).1]
  simp only [matchesKey_iff]

theorem Facts.Correct.support (ok : facts.Correct c A es guards) :
    Supports c A es (facts.support es) := by
  rintro π ⟨e,he,rfl⟩ k source
  have patterns := (ok _ ⟨e,he,rfl⟩).1
  obtain ⟨a,ha,hit⟩ := (patterns k).mp source
  exact ⟨a,List.mem_flatMap.mpr ⟨e,he,ha⟩,hit,
    fun j hj _ _ => (patterns j).mpr ⟨a,ha,hj⟩⟩

variable {has : Place → Bool} {src : Place → Prop}

theorem Facts.Correct.viable (ok : facts.Correct c A es guards)
    (detects : ∀ {ρ}, HasEntry es ρ → (has ρ = true ↔ src ρ))
    (law : TotalLaw c es) (entry : HasEntry es π) :
    facts.viable π has = true ↔ ViableSources c A π src := by
  rcases π with ⟨Φ,expr⟩
  simp only [Facts.viable,Bool.and_eq_true,detects entry,(ok _ entry).2.1,ViableSources,and_assoc]
  apply and_congr_right
  intro source
  apply and_congr_right
  intro hyp
  split
  · rename_i d test body ty
    have parts : ∀ a ∈ [test,body,d], HasEntry es ⟨Φ,a⟩ := by
      intro a ha
      apply part_entry law entry
      simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]
      simp at ha
      tauto
    simp only [Bool.and_eq_true,Bool.or_eq_true,detects (parts test (by simp)),detects (parts body (by simp)),detects (parts d (by simp)),
      (ok _ (parts body (by simp))).2.1,(ok _ (parts d (by simp))).2.1,or_assoc]
    constructor
    · rintro hit _ _ _ _ _ eq
      cases eq
      exact hit
    · exact fun h => h _ _ _ _ _ rfl
  · constructor
    · rintro _ _ _ _ _ _ eq
      cases eq
      rename_i impossible
      exact (impossible _ _ _ _ rfl).elim
    · exact fun _ => rfl

variable [DecidableEq Place] {marks : List Place}

private theorem arms {test yes no : Place} (ok : facts.Correct c A es guards)
    (detects : ∀ {ρ}, HasEntry es ρ → (has ρ = true ↔ src ρ))
    (entry : HasEntry es test) (active : g ∈ guards) :
    ((!has test &&
      ((facts.aligned g test && !b) || decide (yes ∈ marks)) &&
      ((facts.aligned g test && b) || decide (no ∈ marks))) = true) ↔
    ¬src test ∧
    ((ConditionAt c.prog g test → GuardResult.decision b = .decision true) → yes ∈ marks) ∧
    ((ConditionAt c.prog g test → GuardResult.decision b = .decision false) → no ∈ marks) := by
  cases b <;> simp [← Bool.not_eq_true,detects entry,((ok _ entry).2.2 g active).2,
    and_assoc,imp_iff_not_or]

theorem Facts.Correct.step_sound (ok : facts.Correct c A es guards)
    (detects : ∀ {ρ}, HasEntry es ρ → (has ρ = true ↔ src ρ))
    (law : TotalLaw c es) (entry : HasEntry es π) (active : g ∈ guards)
    (sound : ∀ ρ ∈ marks, ExcludesSources c A g (.decision b) src ρ)
    (step : facts.step c.prog g b has marks π = true) : ExcludesSources c A g (.decision b) src π := by
  rcases π with ⟨Φ,expr⟩
  simp only [Facts.step,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,detects entry,
    ((ok _ entry).2.2 g active).1 b] at step
  rcases step with (absent | blocked) | marked
  · exact .absent absent
  · exact .blocked blocked
  split at marked
  · exact .prim fun p hp => sound _ (of_decide_eq_true (List.all_eq_true.mp marked p hp))
  · split at marked
    · contradiction
    · rename_i m bind
      obtain ⟨D,hd,hm⟩ := Option.bind_eq_some_iff.mp bind
      exact .name hd hm (sound _ (of_decide_eq_true marked))
  · rename_i d test body ty
    have guardEntry := part_entry law entry (p := test) (by
      simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])
    obtain ⟨guard,yes,no⟩ := (arms ok detects guardEntry active).mp marked
    exact .branch guard (fun h => sound _ (yes h)) (fun h => sound _ (no h))
  · contradiction

theorem Facts.Correct.step_complete (ok : facts.Correct c A es guards)
    (detects : ∀ {ρ}, HasEntry es ρ → (has ρ = true ↔ src ρ))
    (law : TotalLaw c es) (entry : HasEntry es π) (active : g ∈ guards)
    (closed : ∀ ρ, HasEntry es ρ → facts.step c.prog g b has marks ρ = true → ρ ∈ marks)
    (excluded : ExcludesSources c A g (.decision b) src π) : π ∈ marks := by
  induction excluded with
  | absent h =>
    apply closed _ entry
    simp [Facts.step,← Bool.not_eq_true,detects entry,h]
  | blocked h =>
    apply closed _ entry
    simp [Facts.step,((ok _ entry).2.2 g active).1 b,h]
  | prim _ ih =>
    apply closed _ entry
    simp only [Facts.step,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq]
    exact .inr fun p hp => ih p hp (part_entry law entry hp)
  | «name» definition member _ ih =>
    apply closed _ entry
    simp [Facts.step,definition,member,ih (name_entry law entry definition member)]
  | @branch Φ test d body ty guard _ _ yes no =>
    apply closed _ entry
    rw [Facts.step,Bool.or_eq_true]
    right
    apply (arms ok detects (part_entry law entry (p := test) (by
      simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])) active
      (yes := ⟨Φ,body⟩) (no := ⟨Φ,d⟩) (b := b) (src := src) (marks := marks)).mpr
    refine ⟨guard,fun h => yes h (part_entry law entry ?_),fun h => no h (part_entry law entry ?_)⟩
    all_goals simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]

end Lemma.Ir.PatternWitness
