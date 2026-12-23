module
public import Proofs.Query.PlaceWrites
public import Proofs.Query.SearchResumeWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryTable TableSpec plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry dense : Usize} {bound : Nat}

/-- An empty global-read index starts with slots but no entries. -/
theorem MergeHost.world_index (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) :
    MergeRun m live bound (table.IndexBuffer.Blanket.index host)
      Lemma_irEvalTableIndexBuffer.index := by
  intro state prior here paid
  obtain ⟨t,start,_⟩ := spec_imp_exists TableSpec.new_spec
  obtain ⟨mid,⟨call,active,pass⟩ | ⟨reason,call,bytes,denied⟩⟩ :=
    checked_new_index b.slots here paid width start
  · exact ⟨_,.start b.wordSize,mid,.inl ⟨t,call,active,pass,by
      simp only [Lemma_irEvalTableIndexBuffer.index,start,bind_ok]⟩⟩
  · refine ⟨_,.start b.wordSize,mid,.inr ⟨reason,call,?_⟩⟩
    rcases denied with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩

/-- Starting the memo for met places reserves no dense entries. -/
theorem MergeHost.world_memo (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (entries : FreshHost outcome.Entry host m live dense) :
    MergeRun m live bound (fun s => stacks.VisitBuffer.Blanket.begin_memo host s 0#usize)
      (fun s => Lemma_irEvalStacksVisitBuffer.begin_memo s 0#usize) := by
  intro state prior here paid
  obtain ⟨m0,new,-⟩ := spec_imp_exists MemoSpec.new_ord_spec
  unfold outcome.Memo.new at new
  obtain ⟨s,⟨call,alive,pass⟩ | ⟨reason,call,stop⟩⟩ :=
    MemoSpec.checked_new width entries b.slots here paid 0#usize new
  · exact ⟨_,.start b.wordSize,s,.inl ⟨m0,call,alive,pass,by
      simp only [Lemma_irEvalStacksVisitBuffer.begin_memo,new,bind_ok]⟩⟩
  · exact ⟨_,.start b.wordSize,s,.inr ⟨reason,call,stop⟩⟩

end Lemma.Ir.Execution
