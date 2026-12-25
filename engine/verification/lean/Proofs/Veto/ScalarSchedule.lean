module
public import Proofs.Query.WideSplitSeed
public import Proofs.Query.ConditionDecision
public import Proofs.Query.ConditionRegion

@[expose] public section

namespace Lemma.Ir.ScalarSchedule

open Execution.Conditions PatternWitness PatternWitness.Work

variable {c : Ctx} {A : Annotations} {π g h : Place} {k : Key}
  {es : List Entry} {b : Bool} {r : GuardResult} {d : Region c}

/-- A condition use is a singleton choice, identified by its entire
place. The test can be an alias of the guard being counted. -/
def Uses (P : Program) (g π : Place) : Prop :=
  ∃ Φ x test y ty, π = ⟨Φ,.choose x [(test,y)] ty⟩ ∧ ConditionAt P g ⟨Φ,test⟩

/-- Count distinct choice places in the dependency-closed region of
the target. A shared subtree does not count twice merely because it
has several parents. -/
def Repeated (d : Region c) (es : List Entry) (g : Place) : Prop :=
  ∃ π ρ, π ≠ ρ ∧ d.active π ∧ HasEntry es π ∧ Uses c.prog g π ∧
    d.active ρ ∧ HasEntry es ρ ∧ Uses c.prog g ρ

/-- It suffices to select a common forwarded identity for each
repetition. The target pass is always available. -/
def Covers (d : Region c) (es : List Entry) (π : Place) (guards : Set Place) : Prop :=
  ∀ g, Repeated d es g → ∃ h ∈ insert π guards, ConditionAt c.prog h g

theorem forward {P : Program} (outer : ConditionAt P h g) (inner : ConditionAt P g π) :
    ConditionAt P h π := by
  induction inner with
  | here => exact outer
  | «name» defn member _ ih => exact .name defn member ih
  | argument binding _ ih => exact .argument binding ih
  | binder binding _ ih => exact .binder binding ih

theorem rebase (same : ConditionAt c.prog h g) (req : SplitRequired c A g r π k) :
    SplitRequired c A h r π k := by
  induction req with
  | base old => exact .base old
  | inspect old => exact .inspect old
  | strict part _ ih => exact .strict part ih
  | «name» defn member _ ih => exact .name defn member ih
  | guard _ ih => exact .guard ih
  | ways _ _ yes no => exact .ways yes no
  | branch aligned _ _ yes no => exact .branch (forward same aligned) yes no

def Neutral (c : Ctx) (A : Annotations) (π : Place) (k : Key) : Prop :=
  ∀ h r, SplitRequired c A h r π k

/-- The first genuinely decision-dependent step from the leaves.
Its chosen arm already has a proof independent of the guard. -/
def Boundary (d : Region c) (es : List Entry) (A : Annotations)
    (g : Place) (b : Bool) (k : Key) : Prop :=
  ∃ Φ x test y ty, let p : Place := ⟨Φ,.choose x [(test,y)] ty⟩
    d.active p ∧ HasEntry es p ∧ ConditionAt c.prog g ⟨Φ,test⟩ ∧
      ¬ Neutral c A p k ∧ Neutral c A ⟨Φ,if b then y else x⟩ k

variable {seed : Place → Prop}

def NeutralBlock (c : Ctx) (seed : Place → Prop) (π : Place) : Prop :=
  ∀ h r, SplitBlocked c.prog seed h r π

def BlockBoundary (d : Region c) (es : List Entry) (seed : Place → Prop)
    (g : Place) (b : Bool) : Prop :=
  ∃ Φ x test y ty, let p : Place := ⟨Φ,.choose x [(test,y)] ty⟩
    d.active p ∧ HasEntry es p ∧ ConditionAt c.prog g ⟨Φ,test⟩ ∧
      ¬ NeutralBlock c seed p ∧ NeutralBlock c seed ⟨Φ,if b then y else x⟩

theorem block_boundary {base aligned : Place → Bool}
    (input : BlockedInputs c es g seed base aligned) (inside : d.active π) (entry : HasEntry es π)
    (req : SplitBlocked c.prog seed g (.decision b) π) :
    NeutralBlock c seed π ∨ BlockBoundary d es seed g b := by
  induction req with
  | base old => exact .inl fun _ _ => .base old
  | strict part _ ih =>
    exact (ih (d.closed inside (.strict part)) (input.strict_entry entry part)).imp_left
      (fun child h r => .strict part (child h r))
  | «name» defn member _ ih =>
    exact (ih (d.closed inside (.name defn member))
      (name_entry input.law entry defn member)).imp_left
      (fun child h r => .name defn member (child h r))
  | guard _ ih =>
    exact (ih (d.closed inside (.choose (by simp)))
      (part_entry input.law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))).imp_left
      (fun child h r => .guard (child h r))
  | ways _ _ yes no =>
    rcases yes (d.closed inside (.choose (by simp)))
      (part_entry input.law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))
      with lhs | hit
    · exact (no (d.closed inside (.choose (.inl rfl)))
        (part_entry input.law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))).imp_left
        (fun rhs h r => .ways (lhs h r) (rhs h r))
    · exact .inr hit
  | @branch Φ test x y ty same _ _ yes no =>
    by_cases plain : NeutralBlock c seed ⟨Φ,.choose x [(test,y)] ty⟩
    · exact .inl plain
    right
    cases b
    · exact (no rfl (d.closed inside (.choose (.inl rfl)))
        (part_entry input.law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))).elim
        (fun child => ⟨Φ,x,test,y,ty,inside,entry,same,plain,child⟩) id
    · exact (yes rfl (d.closed inside (.choose (by simp)))
        (part_entry input.law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))).elim
        (fun child => ⟨Φ,x,test,y,ty,inside,entry,same,plain,child⟩) id

theorem boundary {base aligned : Place → Bool}
    (input : Inputs c A es g k base aligned) (inside : d.active π) (entry : HasEntry es π)
    (req : SplitRequired c A g (.decision b) π k) :
    Neutral c A π k ∨ Boundary d es A g b k := by
  rcases block_boundary input.blocked inside entry (.of_required input.setup req) with neutral | hit
  · exact .inl fun h r => (neutral h r).to_required
  obtain ⟨Φ,x,test,y,ty,active,mem,same,notBoth,arm⟩ := hit
  exact .inr ⟨Φ,x,test,y,ty,active,mem,same,
    fun old => notBoth fun h r => .of_required input.setup (old h r),fun h r => (arm h r).to_required⟩

private theorem distinct (no : Boundary d es A g false k) (yes : Boundary d es A g true k) :
    Repeated d es g := by
  obtain ⟨Φ,x,test,y,ty,active,entry,same,required,left⟩ := no
  obtain ⟨Ψ,x',test',y',ty',active',entry',same',_,right⟩ := yes
  refine ⟨_,_,?_,active,entry,⟨Φ,x,test,y,ty,rfl,same⟩,
    active',entry',⟨Ψ,x',test',y',ty',rfl,same'⟩⟩
  intro eq
  cases eq
  exact required (fun h r => .ways (right h r) (left h r))

/-- If the decisions together prove a key that no unconditional
derivation proves, the common guard must influence two distinct choices.
No well-foundedness assumption on the dependency graph is used. -/
theorem repeated_or_unconditional (setup : Setup c A) (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π)
    (no : SplitRequired c A g (.decision false) π k)
    (yes : SplitRequired c A g (.decision true) π k) :
    Repeated d es g ∨ ∀ h r, SplitRequired c A h r π k := by
  classical
  have input : Inputs c A es g k (fun y => decide (ReportedRequired c A y k))
      (fun y => decide (ConditionAt c.prog g y)) :=
    ⟨setup,law,fun _ _ => decide_eq_true_iff,fun _ _ => decide_eq_true_iff⟩
  rcases boundary input inside entry no with plain | left
  · exact .inr plain
  rcases boundary input inside entry yes with plain | right
  · exact .inr plain
  exact .inl (distinct left right)

/-- The selected region preserves the full mandatory answer, including
the empty key that denotes universal necessity. -/
theorem complete {guards : Set Place} (setup : Setup c A) (law : TotalLaw c es)
    (inside : d.active π) (entry : HasEntry es π) (cover : Covers d es π guards) :
    RefinedRequired c A π guards k ↔ RefinedRequired c A π Set.univ k := by
  rw [RefinedRequired.decisions,RefinedRequired.decisions]
  apply or_congr_right
  constructor
  · rintro ⟨g,_,both⟩
    exact ⟨g,Set.mem_insert_of_mem _ (Set.mem_univ _),both⟩
  · rintro ⟨g,_,no,yes⟩
    rcases repeated_or_unconditional setup law inside entry no yes with repeated | plain
    · obtain ⟨h,active,same⟩ := cover g repeated
      exact ⟨h,active,rebase same no,rebase same yes⟩
    · exact ⟨π,Set.mem_insert _ _,plain _ _,plain _ _⟩

end Lemma.Ir.ScalarSchedule
