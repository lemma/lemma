module
public import Proofs.Query.RuleReadWrites
public import Proofs.Query.WalkDirect

/-! The two writes common to a matching application and a matching row.
The inherited read set is copied before the current dependency is inserted. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table QueryTable

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}

theorem MergeHost.walk_reads (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {s : IdSet} {xs : List Nat} (rep : IdSetRep s xs) (id : Usize)
    (few : xs.length < bound) (room : bound + 2 ≤ Usize.max)
    (cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (start : 16 * 8 < 2 ^ (m.bits - 1)) :
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (∃ temp mid added dst,
        IdSet.try_copy (table.IndexBuffer.Blanket host) s state = ok (.Ok temp,mid) ∧
        IdSet.try_insert (table.IndexBuffer.Blanket host) temp id mid = ok (.Ok added,dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        IdSet.try_copy directIds s () = ok (.Ok temp,()) ∧
        IdSet.try_insert directIds temp id () = ok (.Ok added,dst,()) ∧
        IdSetRep dst (if id.val ∈ xs then xs else xs ++ [id.val])) ∨
      ∃ reason, GrowthStop m (prior ++ writes) reason ∧
        (IdSet.try_copy (table.IndexBuffer.Blanket host) s state = ok (.Err reason,next) ∨
         ∃ temp mid dst, IdSet.try_copy (table.IndexBuffer.Blanket host) s state = ok (.Ok temp,mid) ∧
           IdSet.try_insert (table.IndexBuffer.Blanket host) temp id mid = ok (.Err reason,dst,next)) := by
  obtain ⟨as',a,mid,⟨temp,copy,active,pass,direct⟩ | ⟨reason,copy,stop⟩⟩ :=
    b.decision_copy width here paid s ((idSetRep_length rep).le.trans few.le) room
  case inr => exact ⟨_,a.layout cells start,mid,.inr ⟨reason,stop,.inl copy⟩⟩
  have eq : s.copy = ok temp := by
    simp only [IdSet.copy,direct,uncurry,bind_ok,plan.types.copied]
  have small : xs.length + 2 ≤ Usize.max := by omega
  have ht := idSet_copy_spec rep small
  rw [eq,spec_ok] at ht
  obtain ⟨bs,c,next,result⟩ := b.decision_insert width active pass ht few small id
  refine ⟨_,(a.layout cells start).append (c.layout cells start),next,?_⟩
  rw [← List.append_assoc]
  rcases result with ⟨added,dst,call,ready,passed,ordinary⟩ | ⟨reason,dst,call,stop⟩
  · have ins := idSet_insert_spec ht id small
    rw [ordinary,spec_ok] at ins
    refine .inl ⟨temp,mid,added,dst,copy,call,ready,passed,direct,?_,ins.2⟩
    rw [direct_insert_id,ordinary]
    simp only [uncurry,bind_ok]
  · exact .inr ⟨reason,stop,.inr ⟨temp,mid,dst,copy,call⟩⟩

end Lemma.Ir.Execution
