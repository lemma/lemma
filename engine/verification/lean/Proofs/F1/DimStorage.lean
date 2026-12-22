module
public import Specification.Link.Dimensions
public import Proofs.Plan.MeasuresDimDecide

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.F1

open CopyTrace SC SC.DiscoveryWriter eval.context

/-- Deriving a measure uses the planner's storage. The running sum in the
evaluator uses larger coefficients and has its own element layout. -/
structure DimensionHost {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) : Prop where
  planner : ∃ layout : InferenceLayout, layout.Native ∧ PlanRoom.ObservedHost host m live layout
  wide : ∃ stride : Usize, stride.val ≤ 32 ∧ FreshHost (Usize × I128) host m live stride

abbrev DimRun (α : Type) := ∀ {M : Type}, DimensionBuffer M → M → ReadResult M α

/-- Direct calls establish the mathematical result. In an executing machine
the same call either returns it or stops at its first unsuccessful request. -/
structure DimCall {α : Type} (P : Program) (run : DimRun α) (x : α) (guard : Prop := True) : Prop where
  direct : run plan.occurrences.Direct.Insts.Lemma_irEvalContextDimensionBuffer () = ok (.Ok x,())
  observed : ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine}
      {live : M → List Event → Prop}, DimensionHost host m live → MeasureRoom P → guard →
    ∀ {state prior}, live state prior → Passed m prior →
      ∃ writes, Addressable m.bits writes ∧
        (checked m live).Returns (prior ++ writes) (run (DimensionBuffer.Blanket host) state) x

variable {α β : Type} {P : Program} {guard : Prop}

/-- The direct function also runs without an enclosing step. The checked
call receives the room already established for this part of the request. -/
theorem DimCall.restrict {run : DimRun α} {x : α} {required : Prop}
    (call : DimCall P run x required) (implies : guard → required) :
    DimCall P run x guard := by
  refine ⟨call.direct,?_⟩
  intro M host m live physical room admitted
  exact call.observed physical room (implies admitted)

theorem DimCall.constant {run : DimRun α} (x : α)
    (same : ∀ {M : Type} (inst : DimensionBuffer M) (state : M), run inst state = ok (.Ok x,state)) :
    DimCall P run x guard := by
  refine ⟨same _ _,?_⟩
  intro M host m live physical room allowed state prior here paid
  exact ⟨[],by simp [Addressable],state,.inl ⟨same _ _,by rw [List.append_nil]; exact ⟨here,paid⟩⟩⟩

theorem DimCall.thenCall {x : α} {y : β} {first : DimRun α} {second run : DimRun β}
    (read : DimCall P first x guard) (tail : DimCall P second y guard)
    (success : ∀ {M : Type} (inst : DimensionBuffer M) (s next : M),
      first inst s = ok (.Ok x,next) → run inst s = second inst next)
    (failure : ∀ {M : Type} (inst : DimensionBuffer M) (s : M) reason next,
      first inst s = ok (.Err reason,next) → run inst s = ok (.Err reason,next)) :
    DimCall P run y guard := by
  refine ⟨(success _ _ _ read.1).trans tail.1,?_⟩
  intro M host m live physical space allowed state prior here paid
  obtain ⟨xs,small,mid,⟨call,alive,okMid⟩ | ⟨reason,call,stop⟩⟩ :=
    read.observed physical space allowed here paid
  · obtain ⟨ys,room,result⟩ := tail.observed physical space allowed alive okMid
    refine ⟨xs ++ ys,small.append room,?_⟩
    simp only [← List.append_assoc,success _ _ _ call]
    exact result
  · exact ⟨xs,small,mid,.inr ⟨reason,failure _ _ _ _ call,stop⟩⟩

/-- Derivation, reservation and a continuation. A failure at either
stage preserves the prefix already requested. -/
theorem DimCall.pair {γ : Type} {x : α} {y : β} {z : γ}
    {first : DimRun α} {second : DimRun β} {last run : DimRun γ}
    (read : DimCall P first x guard) (next : DimCall P second y guard) (tail : DimCall P last z guard)
    (success : ∀ {M : Type} (inst : DimensionBuffer M) (s mid final : M),
      first inst s = ok (.Ok x,mid) → second inst mid = ok (.Ok y,final) →
      run inst s = last inst final)
    (failure : ∀ {M : Type} (inst : DimensionBuffer M) (s : M) reason mid,
      first inst s = ok (.Err reason,mid) → run inst s = ok (.Err reason,mid))
    (denied : ∀ {M : Type} (inst : DimensionBuffer M) (s mid : M) reason final,
      first inst s = ok (.Ok x,mid) → second inst mid = ok (.Err reason,final) →
      run inst s = ok (.Err reason,final)) :
    DimCall P run z guard := by
  refine ⟨(success _ _ _ _ read.1 next.1).trans tail.1,?_⟩
  intro M host m live physical space allowed state prior here paid
  obtain ⟨xs,small,mid,⟨call,alive,okMid⟩ | ⟨reason,call,stop⟩⟩ :=
    read.observed physical space allowed here paid
  · obtain ⟨ys,room,final,⟨secondCall,current,okFinal⟩ | ⟨reason,secondCall,stop⟩⟩ :=
      next.observed physical space allowed alive okMid
    · obtain ⟨zs,fit,result⟩ := tail.observed physical space allowed current okFinal
      refine ⟨xs ++ ys ++ zs,(small.append room).append fit,?_⟩
      simp only [← List.append_assoc,success _ _ _ _ call secondCall]
      exact result
    · refine ⟨xs ++ ys,small.append room,final,.inr ⟨reason,denied _ _ _ _ _ call secondCall,?_⟩⟩
      rw [← List.append_assoc]
      exact stop
  · exact ⟨xs,small,mid,.inr ⟨reason,failure _ _ _ _ call,stop⟩⟩

theorem DimCall.pure (x : α) : DimCall P (fun _ s => ok (.Ok x,s)) x guard :=
  .constant x (by intros; rfl)

theorem DimCall.measure {rp : ir.program.Program} (m : Usize) (x : Option (alloc.vec.Vec (Usize × I64)))
    (read : LocalRead (fun inst state =>
      plan.measures.try_dim inst.premisesTableBufferSelfVecPairUsizeWideInst inst.MeasureBufferInst
        inst.premisesTableBufferSelfPairUsizeI64Inst state rp m) x) :
    DimCall P (fun inst state => inst.measure state rp m) x := by
  constructor
  · have direct := read.direct
    dsimp only [directReports] at direct
    simp only [
      plan.occurrences.Direct.Insts.Lemma_irEvalContextDimensionBuffer.measure,
      plan.measures.dim,direct,uncurry,bind_ok]
  · intro M host machine live physical space _ state prior here paid
    obtain ⟨layout,fits,planner⟩ := physical.planner
    obtain ⟨writes,size,result⟩ := read.observed planner (by simp) here paid
    exact ⟨writes,by rw [planner.width]; simpa [Usize.numBits,UScalarTy.numBits] using size.native rfl fits,result⟩

private theorem dimension_space {count bound stride : Nat} (space : MeasureRoom P)
    (shape : DimensionWrite P.measures.length count bound) (size : stride ≤ bound) :
    Addressable Usize.numBits (freshEvents count stride) := by
  have n : count ≤ stepRoom := by
    unfold MeasureRoom at space
    cases shape <;> omega
  have w : stride ≤ 32 := by cases shape <;> omega
  unfold freshEvents
  split <;> simp [Addressable]
  apply lt_of_le_of_lt (Nat.mul_le_mul n w)
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp [Usize.max,Usize.numBits,UScalarTy.numBits,bits]

theorem DimCall.wide (count : Usize) (shape : DimensionWrite P.measures.length count.val 32) :
    DimCall P (fun inst state => inst.planpremisesTableBufferSelfPairUsizeI128Inst.fresh state count)
      (alloc.vec.Vec.new (Usize × I128)) := by
  refine ⟨rfl,?_⟩
  intro M host machine live physical space _ state prior here paid
  obtain ⟨layout,fits,planner⟩ := physical.planner
  obtain ⟨stride,width,fresh⟩ := physical.wide
  refine ⟨freshEvents count.val stride.val,?_,checked_fresh fresh planner.width ⟨here,paid⟩ count⟩
  rw [planner.width]
  exact dimension_space space shape width

theorem DimCall.coefficients (count : Usize) (shape : guard → DimensionWrite P.measures.length count.val 16) :
    DimCall P (fun inst state => inst.planpremisesTableBufferSelfPairUsizeI64Inst.fresh state count)
      (alloc.vec.Vec.new (Usize × I64)) guard := by
  refine ⟨rfl,?_⟩
  intro M host machine live physical space allowed state prior here paid
  obtain ⟨layout,fits,planner⟩ := physical.planner
  obtain ⟨stride,width,fresh⟩ := planner.copies.dimensions
  refine ⟨freshEvents count.val stride.val,?_,checked_fresh fresh planner.width ⟨here,paid⟩ count⟩
  rw [planner.width,width]
  exact dimension_space space (shape allowed) layout.copies.dimension

end Lemma.Link.F1
