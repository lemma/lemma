module
public import Proofs.Query.DirectCompute
public import Proofs.Query.ClosureFollow
public import Proofs.Query.WalkCalls
public import Proofs.Query.Post

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs
namespace Lemma.Link.WorldStorage
open eval eval.query.table eval.query.world plan.occurrences.Direct.Insts QueryTable

variable {α β γ δ : Type}

def dropClosureHost (call : Result (α × β × γ × δ × Unit)) : Result (α × β × γ × δ) := do
  let (r,t,w,h,_) ← call
  ok (r,t,w,h)

theorem drop_spec {call : Result (α × β × γ × δ × Unit)} {P : (α × β × γ × δ) → Prop}
    (h : call ⦃ r => P (r.1,r.2.1,r.2.2.1,r.2.2.2.1) ⦄) :
    dropClosureHost call ⦃ P ⦄ := by
  refine spec_bind h ?_
  rintro ⟨r,t,w,g,_⟩ out
  simpa only [uncurry,spec_ok] using out

theorem drop_post {call : Result (α × β × γ × δ × Unit)} {P : (α × β × γ × δ) → Prop}
    (h : Post call fun r => P (r.1,r.2.1,r.2.2.1,r.2.2.2.1)) :
    Post (dropClosureHost call) P := by
  refine post_bind h ?_
  rintro ⟨r,t,w,g,_⟩ out
  exact post_ok.mpr out

theorem direct_meet (self : query.machine.Machine) (world : World) (heap : eval.heap.Heap) (i : Usize) :
    self.try_meet Lemma_irEvalQueryWorldRoundBuffer world heap i () = (do
      let (r,t,w,h) ← directMeet self world heap i
      ok (r,t,w,h,())) := restore_four _

def directVisitReads (self : query.machine.Machine) (world : World) (h : heap.Heap) (reads : IdSet) :=
  dropClosureHost (self.try_visit_reads Lemma_irEvalQueryWorldRoundBuffer world h reads ())

theorem direct_reads (self : query.machine.Machine) (world : World) (h : heap.Heap) (reads : IdSet) :
    self.try_visit_reads Lemma_irEvalQueryWorldRoundBuffer world h reads () = (do
      let (r,t,w,g) ← directVisitReads self world h reads
      ok (r,t,w,g,())) := restore_four _

theorem direct_global_reads (w : World) (h : heap.Heap) (d l : Usize) :
    w.try_global_reads Lemma_irEvalQueryWorldRoundBuffer Lemma_irEvalQueryGraphUnitSites
      Lemma_irEvalQueryGraphUnitBuffer (Lemma_irPlanPremisesTableBuffer _)
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) h d l () = (do
        let (r,t,next) ← w.global_reads h d l
        ok (r,t,next,())) := restore_three _

def directFinish (self : query.machine.Machine) (world : World) (h : heap.Heap) :=
  dropClosureHost (self.finish Lemma_irEvalQueryMachineClosureBuffer world h ())

theorem direct_finish (self : query.machine.Machine) (world : World) (h : heap.Heap) :
    self.finish Lemma_irEvalQueryMachineClosureBuffer world h () = (do
      let (r,t,w,g) ← directFinish self world h
      ok (r,t,w,g,())) := restore_four _

theorem close_spec {world : World} {h : heap.Heap} {p : outcome.Place} {k : query.machine.Closure}
    {P : (core.result.Result query.machine.Closed storage.Stop × World × heap.Heap) → Prop}
    (call : query.machine.try_close Lemma_irEvalQueryMachineClosureBuffer world h p k ()
      ⦃ r => P (r.1,r.2.1,r.2.2.1) ⦄) :
    query.machine.close world h p k ⦃ P ⦄ := by
  refine spec_bind call ?_
  rintro ⟨r,t,g,_⟩ out
  simpa only [uncurry,spec_ok] using out

theorem close_post {world : World} {h : heap.Heap} {p : outcome.Place} {k : query.machine.Closure}
    {P : (core.result.Result query.machine.Closed storage.Stop × World × heap.Heap) → Prop}
    (call : Post (query.machine.try_close Lemma_irEvalQueryMachineClosureBuffer world h p k ())
      fun r => P (r.1,r.2.1,r.2.2.1)) :
    Post (query.machine.close world h p k) P := by
  refine post_bind call ?_
  rintro ⟨r,t,g,_⟩ out
  exact post_ok.mpr out

end Lemma.Link.WorldStorage
