module
public import Proofs.Query.RequiredPartWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryRequired
open query.machine plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry : Usize} {bound : Nat}

set_option maxHeartbeats 1600000 in
/-- Each strict expression id is stored once. Lookup first stores its table,
    then appends the key expressions, preserving the table allocation. -/
theorem MergeHost.strict_parts_run (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (room : bound ≤ Usize.max) (n : ir.program.Node)
    (small : (strictIds n).length ≤ bound) :
    MergeRun m live bound (try_strict_parts (plan.typing.Slot.Blanket _ host) n)
      (try_strict_parts (Lemma_irPlanTypingSlot _) n) := by
  cases n <;> simp only [strictIds,List.length_cons,List.length_nil,Lemma.Link.ids,List.length_map] at small
  all_goals
    change MergeRun m live bound (fun s => try_strict_parts _ _ s) (fun s => try_strict_parts _ _ s)
    simp only [try_strict_parts,eval.query.world.body_op,bind_ok]
  case Unit fs =>
    intro state prior active pass
    exact b.factor_parts width room fs _ _ (by simpa using small) active pass
  case Prim op es => exact b.gather_parts width room _ _ (by simpa [alloc.vec.Vec.deref] using small)
  case Lookup t ks =>
    refine b.part_write width room _ _ (by simp; omega) ?_
    intro out pushed
    exact b.gather_parts width room out _ (by simp [pushed,alloc.vec.Vec.deref]; omega)
  all_goals
    first
    | exact MergeRun.pure _
    | refine b.part_write width room _ _ (by simp; omega) ?_
      intro out pushed
      first
      | exact MergeRun.pure _
      | refine b.part_write width room _ _ (by simp [pushed]; omega) ?_
        intro dst appended
        exact MergeRun.pure _

end Lemma.Ir.Execution
