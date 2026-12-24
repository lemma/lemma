module
public import Proofs.Query.GlobalCacheChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable TableSpec WorldStorage
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record slot stride : Usize}
    {bound : Nat} {W : eval.query.world.World} {heap : eval.heap.Heap} {d l : Usize}

abbrev globalCall (host : storage.Storage M) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (d l : Usize) (state : M) :=
  W.try_global_reads (RoundBuffer.Blanket host) (query.graph.UnitSites.Blanket host)
    (query.graph.UnitBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
    (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host) heap d l state

abbrev globalResult (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (d l : Usize)
    (r : core.result.Result IdSet storage.Stop × eval.query.world.World × eval.heap.Heap × M) :=
  WorldEnded m live prior _root_.id (W.global_reads heap d l) (r.1,(r.2.1,r.2.2.1),r.2.2.2)

/-- A memo hit still copies the stored read set into independent storage. -/
theorem RecordHost.global_hit (b : RecordHost host m live word entry place flag record slot)
    (layout : RecordLayout m place flag record slot bound)
    (here : live state prior) (paid : Passed m prior)
    {k : Usize} {s : IdSet}
    (hit : W.globals.get (d,l,0#usize) = ok (some k))
    (index : W.global_sets.val[k.val]? = some s)
    (len : s.items.val.length ≤ bound) :
    globalCall host W heap d l state ⦃ globalResult m live prior W heap d l ⦄ := by
  obtain ⟨xs,bill,mid,result⟩ := b.merge.decision_copy b.width here paid s len layout.room
  have fit := bill.layout layout.cells layout.start
  unfold globalCall globalResult eval.query.world.World.global_reads eval.query.world.World.try_global_reads
  simp only [hit,bind_ok,vec_index_ok index]
  rcases result with ⟨t,copy,active,pass,direct⟩ | ⟨reason,copy,stop⟩
  · simp only [copy,direct,uncurry,bind_ok,spec_ok]
    exact .granted fit active pass rfl
  · simp only [copy,uncurry,bind_ok,spec_ok]
    exact .stopped paid fit stop rfl

/-- Both empty and nonempty unit selections finish with the same cache write. -/
theorem RecordHost.global_save (b : RecordHost host m live word entry place flag record slot)
    (sets : SlotsAt IdSet host m live stride)
    (layout : RecordLayout m place flag record slot bound)
    (bytes : bound * stride.val < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior)
    (d l : Usize) (out : IdSet) (reads : out.items.val.length ≤ bound)
    (wf : WfKeyTable W.globals) (keys : W.globals.entries.val.length < bound)
    (space : W.global_sets.val.length < bound) :
    (do
      let (r,t,next) ← W.try_keep_globals (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) d l out state
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => ok (core.result.Result.Ok out,t,heap,next)
      | .Break residual =>
        let fail ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          IdSet (core.convert.FromSame storage.Stop) residual
        ok (fail,t,heap,next)) ⦃ r =>
      WorldEnded m live prior _root_.id (do
        let (res,w) ← keepGlobals W d l out
        let tag ← core.result.Result.Insts.CoreOpsTry.branch res
        let (r,t,h,_) ← match tag with
          | .Continue _ => ok (core.result.Result.Ok out,w,heap,())
          | .Break residual =>
            let fail ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              IdSet (core.convert.FromSame storage.Stop) residual
            ok (fail,w,heap,())
        ok (r,t,h)) (r.1,(r.2.1,r.2.2.1),r.2.2.2) ⦄ := by
  refine spec_bind (b.keep_globals sets layout bytes here paid d l out reads wf keys space) ?_
  rintro ⟨result,t,next⟩ ⟨xs,fit,answer⟩
  rcases answer with ⟨active,pass,direct⟩ | ⟨reason,eq,stop,_⟩
  · cases result <;>
      simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok] <;>
      exact WorldEnded.granted fit active pass (by simp only [direct,bind_ok,uncurry,WorldId.from_err])
  · change result = .Err reason at eq
    subst result
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact .stopped paid fit stop rfl

end Lemma.Ir.Execution
