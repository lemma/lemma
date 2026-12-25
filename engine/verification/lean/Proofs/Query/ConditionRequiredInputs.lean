module
public import Proofs.Query.WideSplitSeed
public import Proofs.Query.ConditionGate

@[expose] public section

namespace Lemma.Ir

namespace PatternWitness.Work

variable [DecidableEq Place] {c : Ctx} {A : Annotations} {π g : Place} {k : Key}
  {es : List Entry} {b : Bool} {base aligned : Place → Bool} {marks : List Place}

structure Inputs (c : Ctx) (A : Annotations) (es : List Entry) (g : Place)
    (k : Key) (base aligned : Place → Bool) : Prop where
  setup : Setup c A
  law : TotalLaw c es
  required : ∀ π, HasEntry es π → (base π = true ↔ ReportedRequired c A π k)
  same : ∀ π, HasEntry es π → (aligned π = true ↔ ConditionAt c.prog g π)

variable {seed : Place → Prop}

structure BlockedInputs (c : Ctx) (es : List Entry) (g : Place)
    (seed : Place → Prop) (base aligned : Place → Bool) : Prop where
  law : TotalLaw c es
  required : ∀ π, HasEntry es π → (base π = true ↔ seed π)
  same : ∀ π, HasEntry es π → (aligned π = true ↔ ConditionAt c.prog g π)

omit [DecidableEq Place] in
theorem Inputs.blocked (input : Inputs c A es g k base aligned) :
    BlockedInputs c es g (fun y => ReportedRequired c A y k) base aligned :=
  ⟨input.law,input.required,input.same⟩

theorem BlockedInputs.sound (input : BlockedInputs c es g seed base aligned)
    (entry : HasEntry es π) (sound : ∀ y ∈ marks, SplitBlocked c.prog seed g (.decision b) y)
    (fire : (gate c.prog base aligned b π).Fires marks) :
    SplitBlocked c.prog seed g (.decision b) π := by
  rcases π with ⟨Φ,e⟩
  unfold gate at fire
  dsimp only at fire
  split at fire
  · exact .base ((input.required _ entry).mp (by assumption))
  split at fire
  · split at fire
    · simp [Gate.Fires,pending] at fire
    · rename_i m bind
      obtain ⟨D,hd,hm⟩ := Option.bind_eq_some_iff.mp bind
      simp only [Gate.any_iff,List.mem_singleton,exists_eq_left] at fire
      exact .name hd hm (sound _ fire)
  · rename_i d test body ty eq
    have testEntry := part_entry input.law entry (p := test)
      (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])
    rw [Gate.choice_iff] at fire
    rcases fire with guard | arms
    · exact .guard (sound _ guard)
    split at arms
    · rename_i alignedTest
      apply SplitBlocked.branch ((input.same _ testEntry).mp alignedTest)
      · intro same
        cases same
        exact sound _ arms
      · intro same
        cases same
        exact sound _ arms
    · exact .ways (sound _ arms.1) (sound _ arms.2)
  · obtain ⟨y,mem,seen⟩ := Gate.any_iff _ |>.mp fire
    obtain ⟨x,part,rfl⟩ := List.mem_map.mp mem
    exact .strict part (sound _ seen)

omit [DecidableEq Place] in
theorem BlockedInputs.strict_entry (input : BlockedInputs c es g seed base aligned)
    {Φ : Frame} {e x : Expr} (entry : HasEntry es ⟨Φ,e⟩) (part : x ∈ e.strictParts) :
    HasEntry es ⟨Φ,x⟩ := by
  obtain ⟨row,mem,loc⟩ := entry
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  have step := input.law.1.2 i row get
  rw [loc] at step
  obtain ⟨j,r,_,hj,hx⟩ := read_earlier input.law.1 get (step.strictRead part)
  exact ⟨r,List.mem_iff_getElem?.mpr ⟨j,hj⟩,hx⟩

theorem BlockedInputs.least (input : BlockedInputs c es g seed base aligned)
    (entry : HasEntry es π)
    (closed : ∀ y, HasEntry es y → (gate c.prog base aligned b y).Fires marks → y ∈ marks)
    (req : SplitBlocked c.prog seed g (.decision b) π) : π ∈ marks := by
  induction req with
  | base h =>
    apply closed _ entry
    simp [gate,(input.required _ entry).mpr h,Gate.Fires,pending]
  | @strict Φ e p part _ ih =>
    have child := ih (input.strict_entry entry part)
    apply closed _ entry
    unfold gate
    dsimp only
    split
    · simp [Gate.Fires,pending]
    split
    · simp [Expr.strictParts,Expr.bodyOp?] at part
    · simp [Expr.strictParts,Expr.bodyOp?] at part
    · exact (Gate.any_iff _).mpr ⟨_,List.mem_map.mpr ⟨_,part,rfl⟩,child⟩
  | «name» hd hm _ ih =>
    have child := ih (name_entry input.law entry hd hm)
    apply closed _ entry
    simp only [gate,hd,hm,Option.bind_some]
    split
    · simp [Gate.Fires,pending]
    · simp [Gate.any_iff,child]
  | guard _ ih =>
    have hit := ih (part_entry input.law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))
    apply closed _ entry
    rw [gate]
    split
    · simp [Gate.Fires,pending]
    · exact (Gate.choice_iff ..).mpr (.inl hit)
  | ways _ _ yes no =>
    have hy := yes (part_entry input.law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))
    have hn := no (part_entry input.law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))
    apply closed _ entry
    rw [gate]
    split
    · simp [Gate.Fires,pending]
    · apply (Gate.choice_iff ..).mpr
      right
      split_ifs <;> simp [hy,hn]
  | @branch Φ test d body ty same _ _ yes no =>
    have testEntry := part_entry input.law entry (p := test)
      (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts])
    have testHit := (input.same _ testEntry).mpr same
    apply closed _ entry
    rw [gate]
    split
    · simp [Gate.Fires,pending]
    · apply (Gate.choice_iff ..).mpr
      right
      rw [ite_eq_left testHit]
      cases b
      · exact no rfl (part_entry input.law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))
      · exact yes rfl (part_entry input.law entry (by simp [Expr.framedParts,Expr.bodyOp?,Expr.parts]))

theorem Inputs.sound (input : Inputs c A es g k base aligned)
    (entry : HasEntry es π) (sound : ∀ y ∈ marks, SplitRequired c A g (.decision b) y k)
    (fire : (gate c.prog base aligned b π).Fires marks) :
    SplitRequired c A g (.decision b) π k := by
  exact (input.blocked.sound entry
    (fun y mem => .of_required input.setup (sound y mem)) fire).to_required

omit [DecidableEq Place] in
theorem Inputs.strict_entry (input : Inputs c A es g k base aligned)
    {Φ : Frame} {e x : Expr} (entry : HasEntry es ⟨Φ,e⟩) (part : x ∈ e.strictParts) :
    HasEntry es ⟨Φ,x⟩ := input.blocked.strict_entry entry part

theorem Inputs.least (input : Inputs c A es g k base aligned)
    (entry : HasEntry es π)
    (closed : ∀ y, HasEntry es y → (gate c.prog base aligned b y).Fires marks → y ∈ marks)
    (req : SplitRequired c A g (.decision b) π k) : π ∈ marks :=
  input.blocked.least entry closed (.of_required input.setup req)

end PatternWitness.Work
end Lemma.Ir
