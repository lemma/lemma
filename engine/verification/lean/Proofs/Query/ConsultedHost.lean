module
public import Proofs.Query.KnownGraph
public import Proofs.Query.GivensHost
public import Proofs.Query.SiteEntryHost
public import Proofs.Query.KnownEntriesHost

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph eval.query.graph HeapSpec QueryTable
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header flag word index edge entry : Usize} {bound : Nat}

/-- A fresh consultation index and the flags for the definitions. The
path index starts empty and grows only when a member consults a row. -/
theorem PruneHost.consulted (p : PruneHost host m live header flag word index edge bound)
    (b : MergeHost host m live word entry) (start : 16 * 8 < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior)
    (ctx : context.Ctx) (count : ctx.program.definitions.val.length ≤ bound) :
    Consulted.try_new (table.IndexBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
        ctx state ⦃ r => WorldEnded m live prior id
        (do let met ← Consulted.new ctx; ok (.Ok met,())) (r.1,(),r.2) ⦄ := by
  have cells : (0 + 1) * 96 < 2 ^ (m.bits - 1) := by omega
  unfold Consulted.new Consulted.try_new
  obtain ⟨xs,a,t,⟨first,run,h1,p1,firstRun⟩ | ⟨reason,run,stop⟩⟩ :=
    b.world_index (bound := 0) p.width here paid
  case inr =>
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid (a.layout cells start) stop rfl
  simp only [run,firstRun,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes (a.layout cells start) paid ?_
  obtain ⟨pi,path,-⟩ := spec_imp_exists PathsSpec.ix_new_map
  simp only [path,bind_ok]
  have flags : ctx.program.definitions.len.val * flag.val < 2 ^ (m.bits - 1) := by
    rw [alloc.vec.Vec.len_val]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ count) p.flagBytes
  obtain ⟨v,filled,-⟩ := spec_imp_exists (unmarked_spec ctx.program.definitions.len)
  refine WorldEnded.stage p1 (WorldEnded.reserve_row p.marks p.width h1 p1 _ flags)
    rfl (by intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [Lemma_irPlanPremisesTableBuffer.fresh,filled,uncurry,bind_ok,plan.types.copied,spec_ok]
  exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl

end Lemma.Ir.Execution
