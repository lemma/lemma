module
public import Proofs.Query.StableWideRead

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
namespace Lemma.Size

theorem form_read (w : eval.query.world.World) (h : eval.heap.Heap)
    (ms : eval.query.machine.Requireds) (p : eval.outcome.Place)
    (wanted : alloc.vec.Vec eval.outcome.Place) {n : ir.program.Node}
    (mode : ms.collect_keys = false)
    (hn : w.ctx.program.exprs.nodes.val[p.expr.val]? = some n) (hp : ∀ e l ds ty, n ≠ .Project e l ds ty) :
    Post (ms.try_form_set plan.occurrences.Direct.Insts.Lemma_irEvalQueryMachineRequiredBuffer w h p wanted ()) fun r =>
      OnStop r.1 False ∧ r.2.2.1 = w ∧ r.2.2.2.1.cells.val.length ≤ h.cells.val.length + 1 ∧
        r.2.2.2.2.1 = wanted := by
  refine post_mono (form_read_direct w h ms p wanted hn hp 1 (by cases n <;> simp)) ?_
  rintro r ⟨stop,-,same,grew,unchanged⟩
  exact ⟨stop,same mode,grew.size,unchanged⟩

end Lemma.Size
