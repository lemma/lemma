module
public import Proofs.ExecutionUnitCost
public import Proofs.F1.Dims

/-! Initial operands and size operands use the same memo. Both walks
can return the first missing place with a partially filled buffer. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom F1

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {ctx : context.Ctx} {h : heap.Heap} {c : Ctx}
    {memo : outcome.Memo} {es : List Entry}

theorem JunctionHost.unit_operands (b : JunctionHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : StepEnvCore ctx h c memo es)
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo es)
    {ps : alloc.vec.Vec outcome.Place} {places : List Place}
    (rep : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) ps.val places)
    (bound : Nat) :
    let call := reads.try_gather (plan.typing.Slot.Blanket outcome.Outcome host) memo ps.deref state
    ∃ answer, reads.gather memo ps.deref = ok answer ∧
      GatherPost ctx.program.exprs.nodes.val h (Memo.ofEntries es) places answer ∧
      ∃ writes, JunctionWrites bound ps.val.length writes ∧ ∃ next,
        (call = ok (.Ok answer,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
        ∃ reason, call = ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨_,direct,g,rfl,post,_⟩ := spec_imp_exists
    (s1_gather_loop (ps' := places) env.2.1.2.2.1 env.2.1.1.1 stored ps.deref (by rwa [deref_val])
      (alloc.vec.Vec.new _) 0#usize (by simp) [] (by simp [alloc.vec.Vec.new])
      (by simp [Gets.nil]) (by simp [alloc.vec.Vec.new]))
  obtain ⟨events,bill,next,run⟩ := b.gather (i := 0#usize) (os := alloc.vec.Vec.new _)
    (ps := ps.deref) (memo := memo) width here paid rfl direct bound
  rw [deref_val] at bill
  exact ⟨g,by simp only [reads.gather,reads.try_gather,direct,uncurry,bind_ok],post,_,bill,next,run⟩

theorem StrictHost.unit_dimension (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : StepEnvCore ctx h c memo es)
    {measures : Slice (Usize × I64)} {fl : List (Key × Nat × Nat × Int)}
    (rep : List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
      NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) measures.val fl)
    (fit : (c.prog.factorsDim fl).Fits64) :
    let call := context.Ctx.try_factors_dimension_narrow (context.DimensionBuffer.Blanket host)
        ctx measures state
    ∃ d, context.Ctx.factors_dimension_narrow ctx measures = ok d ∧
      max 65536 d.val.length * 16 < 2 ^ (m.bits - 1) ∧
      ∃ writes, Addressable m.bits writes ∧ ∃ next,
        (call = ok (.Ok d,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
        ∃ reason, call = ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨pr,valid,room,meas⟩ := envParts env
  obtain ⟨d,check,_,len⟩ := factors_dimension_narrow_checked pr valid room meas measures fl rep fit
  have space : MeasureRoom c.prog := env.2.2.1.2.2.2.1
  obtain ⟨writes,charge,next,done | ⟨reason,fail,bytes,denied⟩⟩ :=
    check.observed b.dimension space trivial here paid
  all_goals
    refine ⟨d,by simp only [context.Ctx.factors_dimension_narrow,check.direct,uncurry,bind_ok],
      ?_,writes,charge,next,?_⟩
    · have le : d.val.length ≤ measuresRoom := len.trans space
      rw [width]
      rcases System.Platform.numBits_eq with bits | bits <;>
        simp [Usize.max,Usize.numBits,UScalarTy.numBits,bits] at le ⊢ <;> omega
  · exact .inl done
  · refine .inr ⟨reason,fail,?_⟩
    rcases denied with ⟨rfl,halt⟩ | ⟨rfl,halt⟩ <;> exact ⟨bytes,halt⟩

end Lemma.Ir.Execution
