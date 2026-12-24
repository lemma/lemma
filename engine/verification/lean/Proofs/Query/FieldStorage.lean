module
public import Proofs.Query.FieldDecision
public import Proofs.Query.FieldLoop

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine PlanRoom plan.occurrences.Direct.Insts

variable {M : Type} {m : Machine} {live : M → List Event → Prop}
    {host : storage.Storage M} {word slot : Usize} {limit : Nat}

theorem Budget.fields (cost : Budget host m live word slot limit) :
    FieldWrites (table.IndexBuffer.Blanket host) m live limit := by
  intro t u key value added state prior few ins active paid
  obtain ⟨writes,charge,next,step⟩ := cost.merge.mark cost.width active paid few ins
  have fit := charge.layout cost.layout cost.items
  refine ⟨_,fit,next,?_⟩
  rcases step with ⟨call,now,pass⟩ | ⟨reason,call,stop⟩
  · exact .inl ⟨by simp [table.IndexBuffer.Blanket.remember,call,uncurry],now,pass⟩
  · obtain rfl := (stop.denied paid fit).1
    exact .inr ⟨by simp [table.IndexBuffer.Blanket.remember,call,uncurry],stop⟩

theorem direct_fields {m : Machine} {live : plan.occurrences.Direct → List Event → Prop} :
    FieldWrites Lemma_irEvalTableIndexBuffer m live limit := by
  intro t u key value added state prior few ins active paid
  refine ⟨[],by simp [Addressable],state,.inl ?_⟩
  rw [List.append_nil]
  exact ⟨by simp [Lemma_irEvalTableIndexBuffer.remember,ins,uncurry],active,paid⟩

theorem Budget.filter_start {ctx : context.Ctx} {h : heap.Heap} {sel : Selection}
    {seeds : Slice Bool} {keep : Nat × Bool → Prop} {state : M} {prior : List Event}
    (cost : Budget host m live word slot limit)
    (calls : FieldRuns (cells.FrameBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (table.IndexBuffer.Blanket host) m live ctx h sel seeds keep limit)
    (gs : alloc.vec.Vec GivenAt) (small : gs.val.length ≤ limit)
    (here : live state prior) (paid : Passed m prior) :
    query.conditions.filter (cells.FrameBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      (plan.premises.TableBuffer.Blanket _ host) (plan.premises.TableBuffer.Blanket _ host)
      (table.IndexBuffer.Blanket host) ctx h sel seeds gs state ⦃ r =>
        Filtered m live prior h keep gs.val r ⦄ := by
  obtain ⟨t,start,cache⟩ := FieldCache.start keep
  have fit := (MergeWrites.start (bound := limit) cost.merge.wordSize).layout cost.layout cost.items
  obtain ⟨next,⟨call,now,pass⟩ | ⟨reason,call,bytes,denied⟩⟩ :=
    checked_new_index cost.merge.slots here paid cost.width start
  · simp only [query.conditions.filter,table.IndexBuffer.Blanket.index,call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    exact Filtered.prepend fit (calls.filter_loop gs small cache now pass)
  · have stop : GrowthStop m (prior ++ typeStart word.val) reason := by
      rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
    obtain rfl := (stop.denied paid fit).1
    simp [query.conditions.filter,table.IndexBuffer.Blanket.index,call,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
    exact ⟨rfl,_,fit,.inr ⟨rfl,stop⟩⟩

end Lemma.Ir.Execution.Conditions
