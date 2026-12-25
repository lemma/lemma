module
public import Proofs.Query.ConditionMandatory

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions PatternWitness PatternWitness.Work PlanRoom

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {region : Region c} {es : List Entry} {root : outcome.Place} {π g : Place}
  {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot : Usize} {bound : Nat}
  {base same : Place → Bool} {b : Bool} {k : Key} {seeds flags : Slice Bool}

variable [DecidableEq Place] {stride bit target : Usize} {ids : Slice Usize}

open plan.occurrences.Direct.Insts

def Runs (region : Region c) (ctx : eval.context.Ctx) (h : heap.Heap) (memo : outcome.Memo)
    (es : List Entry) (seeds : Slice Bool) (k : Key) :=
  ∀ {g : Place} {masks : Slice Bool}, masks.val.length = es.length → Aligned c.prog es g masks.val →
    ∀ b : Bool, ∃ out, query.conditions.restrict Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanTypingSlot _) ctx h memo seeds masks b () = ok (.Ok out,h,()) ∧
        Decides es (fun x => region.split g b x k) out

omit [DecidableEq Place] in
theorem direct_both {guard : Usize}
    (within : region.active π) (input : QueryInputs ctx h c memo es root π)
    (atTarget : (es.map Entry.place)[target.val]? = some π)
    (pick : (es.map Entry.place)[guard.val]? = some g)
    (steps : Runs region ctx h memo es seeds k) :
    ∃ b, query.conditions.both Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _)
      ctx h memo seeds target guard () = ok (.Ok b,h,()) ∧ (b = true ↔ Joint c π k g) := by
  obtain ⟨dst,size,aligned,call⟩ := align_loop (same := alloc.vec.Vec.new Bool) (i := 0#usize)
    input pick (by simp [Aligned,alloc.vec.Vec.new]) rfl (by simp) MemberReads.direct
  have move := steps (masks := dst.deref) (by rwa [deref_val]) (g := g) (by rwa [deref_val])
  obtain ⟨left,run,answers⟩ := move false
  obtain ⟨n,get,iff⟩ := answers.read atTarget
  have actual : n = 0#usize ↔ SplitRequired c c.ann g (.decision false) π k :=
    iff.trans ⟨fun hit => hit within,fun hit _ => hit⟩
  simp only [query.conditions.both,query.conditions.flags,Lemma_irPlanPremisesTableBuffer.fresh,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,call,run,vec_index_ok get]
  by_cases zero : n = 0#usize
  case neg =>
    exact ⟨false,by simp [zero],by simp [Joint,← actual,zero]⟩
  obtain ⟨right,run₂,answers₂⟩ := move true
  obtain ⟨n₂,get₂,iff₂⟩ := answers₂.read atTarget
  have second : n₂ = 0#usize ↔ SplitRequired c c.ann g (.decision true) π k :=
    iff₂.trans ⟨fun hit => hit within,fun hit _ => hit⟩
  simp only [zero,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,run₂,uncurry,bind_ok,
    vec_index_ok get₂]
  exact ⟨_,rfl,by simp [Joint,actual.mp zero,second]⟩

end Lemma.Ir.Execution.Conditions
