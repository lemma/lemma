module
public import Proofs.Machine.ExplainResume
public import Proofs.Family
public import Proofs.Machine.Response

/-! Running the members of the selected instance on the completed root memo. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine} {initial : M}
    {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {base E : List Entry} {heap : eval.heap.Heap} {j : Instance} {D : Definition}

theorem mem_family {π : Place} : π ∈ memberPlaces j D.members ↔ FamilyPlace j D π := by
  simp [memberPlaces,FamilyPlace,eq_comm]

def FamilyResult (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (prior : List Event) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (base E : List Entry) (j : Instance) (D : Definition)
    (places : alloc.vec.Vec eval.outcome.Place)
    (h : eval.heap.Heap) (table : eval.outcome.Memo) (final : eval.stacks.CheckedStack M) : Prop :=
  ∃ answer events, HeapExtends heap h ∧ AnswerEnv ctx h c table answer ∧
    FamilyLaw c base j D answer ∧ answer ⊆ E ∧
    StackHistory host (m.after prior) initial false final.host final.stack events ∧
    Passed m (prior ++ events) ∧
    (∀ defId, NatRep defId j.definition →
      MemberLookup ctx h defId j D places.val table answer) ∧
    ∀ place π, PlaceRep ctx.program.exprs.nodes.val h place π → FamilyPlace j D π →
      ExplainFrom host m final.host (prior ++ events) ctx h c table answer place π

/-- Every checked stack, memo and inspection operation of the member pass
continues the same allocation history. A memo hit retains the original
entry and its position. The second pass starts with a fresh naming trail. -/
theorem run_selected (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {prior : List Event} (passed : Passed m prior)
    (physical : EvalHost host (m.after prior) initial) (width : m.bits = Usize.numBits)
    (env : AnswerEnv ctx heap c memo base) (selected : Selected c base j D) (total : TotalLaw c E)
    {places : alloc.vec.Vec eval.outcome.Place}
    (ordered : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) places.val
      (memberPlaces j D.members))
    {stack : eval.stacks.PlaceStack} (fresh : eval.stacks.PlaceStack.new = ok stack) :
    let W := heap.cells.val.length + machineWork c E
    eval.machine.run_roots (eval.stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
      ctx heap memo places.deref ⟨stack,initial⟩ ⦃ r => match r.1 with
      | .Err reason => VisitStop host (m.after prior) initial E W reason false ∧
          (Stopped W reason ∨ ExplainFailure m prior reason)
      | .Ok _ => FamilyResult host m initial prior ctx heap c base E j D places r.2.1 r.2.2.1 r.2.2.2 ⦄ := by
  have setup : Setup c c.ann := env.2.2.2.2.1
  obtain ⟨sweep,swept⟩ := setup.structural.sweep
  have included := swept.in_total total
  have hs := stack_new
  rw [fresh,spec_ok] at hs
  obtain ⟨-,empty,items⟩ := hs
  have all := total.placedIn
  have valid := ratesOf_valid (hdet c) total.1
  have work := (machineWork_for c E).mono (Nat.le_add_left _ heap.cells.val.length)
  have size := machineWork_budget c E (cells := 0) (Nat.zero_le _)
  let model := checkedWork host (m.after prior) initial physical width
  refine spec_mono (run_roots_spec (rustNamed hS hC) (hdet c) total.1 all
    (Lemma.F1.f1_dimBounded_answer setup total.1 all) (numsFit_answer setup total.1 all)
    (placesInProgram_answer setup total.1 all) valid work env
    (wanted := fun p => c.RootPlace p ∨ FamilyPlace j D p) ?_ ?_ (by omega)
    (psR := memberPlaces j D.members) (by rwa [deref_val]) ?_ ?_
    model ⟨stack,initial⟩ ⟨[],StackHistory.start fresh⟩
    (by change StackOk stack E.length; refine ⟨?_,?_⟩ <;> simp [empty,items]) empty) ?_
  · intro i e he
    exact (selected.roots.2.2 i e he).imp_left Or.inl
  · intro e he
    exact ⟨e,included (selected.roots.in_sweep swept he),rfl⟩
  · exact fun _ member => .inr (mem_family.mp member)
  · intro p member
    obtain ⟨e,he,here⟩ := selected.entry swept (mem_family.mp member)
    exact hasEntry_idx ⟨e,included he,here⟩
  rintro ⟨choice,h,table,final⟩ post
  cases choice with
  | Err reason =>
    have failure : VisitStop host (m.after prior) initial E
        (heap.cells.val.length + machineWork c E) reason false :=
      (Or.symm post).imp_right Or.inl
    exact ⟨failure,failure.from_prefix passed⟩
  | Ok =>
    obtain ⟨⟨answer,ext,-,valid,-,has,claimed,kept⟩,events,hist⟩ := post
    have law : FamilyLaw c base j D answer :=
      ⟨selected,kept,valid.2.2.2.2.2.2.1,fun p hp => has p (mem_family.mpr hp),claimed⟩
    have ready := passed.after_iff.mp hist.passed
    refine ⟨answer,events,ext,valid,law,law.in_total total setup.structural,hist,ready,?_,?_⟩
    · intro defId rep
      exact member_lookup valid.1 valid.2.1 rep selected.definition
        (Lemma.Link.Lists.placesMono ext ordered) valid.2.2.2.2.2.1
        (fun π member => law.members π (mem_family.mp member))
    intro place π rep member
    obtain ⟨_,_,_,_,checked⟩ := spec_imp_exists
      (explain_answer hS hC hdet valid law.placedIn rep (law.members π member))
    exact checked.from_prefix host final.host ready width

end Lemma.Machine
