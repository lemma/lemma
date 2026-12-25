module
public import Proofs.Query.RequiredHost
public import Proofs.Query.RequiredFolds

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable RequiredLoop
open query.machine plan.occurrences.Direct.Insts WorldStorage

variable {M : Type}

/-- Both generated loops read the same dependency list. Only the set
    operation differs, as does the initial accumulator chosen by the caller. -/
def keyFold (inter : Bool) (buf : RequiredBuffer M) (ms : Requireds) (W : eval.query.world.World)
    (qs : Slice eval.outcome.Place) (s : M) (acc : KeySet) (need : Option Halt) (j : Usize) :=
  (if inter then Requireds.try_inter_of_loop else Requireds.try_union_of_loop) buf ms
    W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request W.kind W.table W.finished W.waiting
    W.prev W.changed W.later W.made W.asked W.wanted W.runs W.gives W.stack W.paths W.named
    W.met W.ways W.walk_index W.walks W.globals W.global_sets qs s acc need j

def keyMerge (inter : Bool) (buf : table.IndexBuffer M) (a b : KeySet) (s : M) :=
  (if inter then KeySet.try_inter else KeySet.try_union) buf a b s

variable {inter : Bool} {buf : RequiredBuffer M} {ms : Requireds} {W : eval.query.world.World}
    {qs : Slice eval.outcome.Place} {s : M} {acc : KeySet} {j : Usize}

theorem keyFold_end (outside : ¬ j < Slice.len qs) :
    keyFold inter buf ms W qs s acc none j = ok (.Ok acc,ms,s) := by
  cases inter <;> simp only [keyFold,Bool.false_eq_true,↓reduceIte,
    Requireds.try_inter_of_loop,Requireds.try_union_of_loop] <;> rw [loop.eq_1] <;>
      simp only [Requireds.try_inter_of_loop.body,Requireds.try_union_of_loop.body,
        core.option.Option.is_none,Option.isNone_none,outside,↓reduceIte,bind_ok]

theorem keyFold_needed (x : Halt) :
    keyFold inter buf ms W qs s acc (some x) j = ok (.Err x,ms,s) := by
  cases inter <;> simp only [keyFold,Bool.false_eq_true,↓reduceIte,
    Requireds.try_inter_of_loop,Requireds.try_union_of_loop] <;> rw [loop.eq_1] <;>
      simp only [Requireds.try_inter_of_loop.body,Requireds.try_union_of_loop.body,
        core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte,bind_ok]

theorem keyFold_step (lt : j < Slice.len qs) {p : eval.outcome.Place} (atJ : qs.val[j.val]? = some p)
    {k : Usize} (inc : j + 1#usize = ok k) :
    keyFold inter buf ms W qs s acc none j = (do
      let (r,t,next) ← ms.try_get buf.worldRoundBufferInst.ProjectionBufferInst.tableIndexBufferInst
        buf.plantypingSlotSelfKeySetInst
        buf.worldRoundBufferInst.ProjectionBufferInst.RunBufferInst.ReadBufferInst.RecordBufferInst.plantypingSlotSelfBoolInst
        W p s
      match r with
      | .Err x => ok (.Err x,t,next)
      | .Ok ks =>
        let (r',last) ← keyMerge inter buf.worldRoundBufferInst.ProjectionBufferInst.tableIndexBufferInst acc ks next
        match r' with
        | .Ok out => keyFold inter buf t W qs last out none k
        | .Err reason => ok (.Err (.Stop reason),t,last)) := by
  cases inter <;> simp only [keyFold,keyMerge,Bool.false_eq_true,↓reduceIte,
    Requireds.try_inter_of_loop,Requireds.try_union_of_loop] <;> rw [loop.eq_1] <;>
      simp only [uncurry,Requireds.try_inter_of_loop.body,Requireds.try_union_of_loop.body,
        core.option.Option.is_none,Option.isNone_none,lt,↓reduceIte,slice_index_ok atJ,bind_ok,Std.bind_assoc]
  all_goals
    congr 1
    funext ⟨r,t,next⟩
    cases r
    case Err x =>
      simp only [uncurry,inc,bind_ok]
      rw [loop.eq_1]
      simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte,bind_ok]
    simp only [uncurry,Std.bind_assoc]
    congr 1
    funext ⟨r,last⟩
    cases r <;> simp only [uncurry,inc,bind_ok,query.astep.lists.allocated,
      core.result.Result.Insts.CoreOpsTry.branch,WorldEnsure.from_halt]

end Lemma.Ir.Execution
