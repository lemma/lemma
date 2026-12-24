module
public import Proofs.Query.WorldBegin
public import Proofs.Query.ClosureQueue

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution
open PlanRoom Lemma.eval eval.query.table QueryTable

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry : Usize} {bound : Nat}

theorem MergeHost.start_closure (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (k : query.machine.Closure) :
    MergeRun m live bound (query.machine.Machine.try_new (table.IndexBuffer.Blanket host) k)
      (query.machine.Machine.try_new QueryTable.directIds k) := by
  let build (ids : IdSet) (t : table.KeyTable) : query.machine.Machine :=
    { out := { closure := k, givens := alloc.vec.Vec.new _, places := ids },
      followed := t, work := alloc.vec.Vec.new _ }
  intro state prior active paid
  obtain ⟨xs,bill,s,ans⟩ := b.start_run (bound := bound) width active paid
  unfold query.machine.Machine.try_new
  rcases ans with ⟨ids,new,here,pass,direct⟩ | ⟨reason,new,stop⟩
  case inr =>
    refine ⟨_,bill,s,.inr ⟨reason,?_,stop⟩⟩
    simp [new,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨ys,fee,t,out⟩ := b.world_index (bound := bound) width here pass
  refine ⟨_,.append bill fee,t,?_⟩
  rw [← List.append_assoc]
  simp only [new,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases out with ⟨dst,write,here1,pass1,dir⟩ | ⟨reason,write,stop⟩
  · exact .inl ⟨build ids dst,by simp [write,uncurry,build],here1,pass1,by simp [dir,uncurry,build]⟩
  · refine .inr ⟨reason,?_,stop⟩
    simp [write,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Ir.Execution
