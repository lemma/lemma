module
public import Proofs.Query.PatternSelect
public import Proofs.Query.ConditionFlags
public import Proofs.Query.InspectionReported

@[expose] public section

namespace Lemma.Ir.PatternWitness.Work

structure Gate where
  inputs : Option (List Place)
  slack : Nat

def Gate.any (children : List Place) : Gate :=
  if children.isEmpty then ⟨none,0⟩ else ⟨some children,children.length - 1⟩

/-- Two notifications settle a choice. The test contributes both,
each unconstrained arm contributes one. With a fixed decision only
the selected arm and the test can make an input mandatory. -/
def Gate.choice (aligned b : Bool) (test yes no : Place) : Gate :=
  if aligned then .any [test,if b then yes else no] else
    ⟨some [test,test,yes,no],2⟩

def gate (P : Program) (base aligned : Place → Bool) (b : Bool) (π : Place) : Gate :=
  if base π then ⟨some [],0⟩ else
    match π.expr with
    | .name l =>
      match P.definitions[π.frame.instance.definition]?.bind (·.member l) with
      | none => ⟨none,0⟩
      | some m => .any [⟨π.frame.instance.frame l,m.expr⟩]
    | .choose d [(test,body)] _ =>
      let guard : Place := ⟨π.frame,test⟩
      .choice (aligned guard) b guard ⟨π.frame,body⟩ ⟨π.frame,d⟩
    | e => .any (e.strictParts.map fun x => ⟨π.frame,x⟩)

variable [DecidableEq Place] {marked : List Place}

def Gate.Fires (gate : Gate) (marked : List Place) :=
  pending marked gate.inputs - gate.slack = 0

theorem Gate.any_iff (xs : List Place) :
    (Gate.any xs).Fires marked ↔ ∃ x ∈ xs, x ∈ marked := by
  have count : ∀ ys : List Place, pending marked (some ys) ≤ ys.length ∧
      (pending marked (some ys) < ys.length ↔ ∃ y ∈ ys, y ∈ marked) := by
    intro ys
    induction ys with
    | nil => simp [pending]
    | cons a ys ih =>
      simp only [pending] at *
      rw [List.countP_cons,List.length_cons]
      by_cases h : a ∈ marked
      · simp only [h,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
        exact ⟨by omega,iff_of_true (by omega) ⟨a,List.mem_cons_self,h⟩⟩
      · simp only [h,not_false_eq_true,decide_true,↓reduceIte,Nat.add_lt_add_iff_right,
          List.mem_cons,or_and_right,exists_or,exists_eq_left,false_or]
        exact ⟨Nat.add_le_add_right ih.1 _,ih.2⟩
  cases xs with
  | nil => simp [any,Fires,pending]
  | cons x xs =>
    rw [← (count _).2]
    simp only [any,Fires,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.length_cons]
    omega

theorem Gate.choice_iff (aligned b : Bool) (test yes no : Place) :
    (Gate.choice aligned b test yes no).Fires marked ↔
      test ∈ marked ∨ (if aligned then (if b then yes else no) ∈ marked
        else yes ∈ marked ∧ no ∈ marked) := by
  cases aligned
  · by_cases ht : test ∈ marked <;> by_cases hy : yes ∈ marked <;> by_cases hn : no ∈ marked <;>
      simp [choice,Fires,pending,ht,hy,hn]
  · simp [choice,any_iff]

end Lemma.Ir.PatternWitness.Work
