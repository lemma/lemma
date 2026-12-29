module
public import Proofs.Query.DecisionWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable Lemma.eval.query.table

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}

theorem MergeHost.decision_rows {state : M} {prior : List Event} (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {s other : IdSet} {xs : List Nat} (rep : IdSetRep s xs)
    (i : Usize) (added : Bool)
    (count : xs.length + (other.items.val.length - i.val) ≤ bound)
    (room : bound + 2 ≤ Usize.max) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ changed dst, IdSet.try_insert_all_loop (table.IndexBuffer.Blanket host)
        s other state added i = ok (.Ok changed,dst,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes) ∧ IdSet.try_insert_all_loop directIds s other () added i =
          ok (.Ok changed,dst,())) ∨
      ∃ reason dst, IdSet.try_insert_all_loop (table.IndexBuffer.Blanket host)
        s other state added i = ok (.Err reason,dst,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold IdSet.try_insert_all_loop
  rw [loop.eq_1]
  simp only [IdSet.try_insert_all_loop.body]
  by_cases done : i ≥ other.items.len
  · refine ⟨[],.empty,state,.inl ⟨added,s,by simp [done],by simpa using here,by simpa using paid,?_⟩⟩
    rw [loop.eq_1]
    simp [done]
  have lt : i.val < other.items.val.length := by scalar_tac
  let id := other.items.val[i.val]
  have pick : other.items.val[i.val]? = some id := List.getElem?_eq_getElem lt
  obtain ⟨writes,charge,mid,⟨fresh,t,call,active,pass,insert⟩ | ⟨reason,t,call,stop⟩⟩ :=
    b.decision_insert (bound := bound) width here paid rep (by omega) (by omega) id
  case inr =>
    refine ⟨_,charge,mid,.inr ⟨reason,t,?_,stop⟩⟩
    simp [done,vec_index_ok pick,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have result := spec_imp_exists (idSet_insert_spec rep id (by omega))
  obtain ⟨row,r,_,kept⟩ := result
  rw [insert] at r
  cases ok_injective r
  obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have hj : j.val = i.val + 1 := by simpa using eq
  have nextCount : (if id.val ∈ xs then xs else xs ++ [id.val]).length +
      (other.items.val.length - j.val) ≤ bound := by
    split
    · omega
    · rw [List.length_append,List.length_singleton]; omega
  obtain ⟨later,bill,next,run⟩ :=
    b.decision_rows width active pass kept j (fresh || added) nextCount room
  refine ⟨_,.append charge bill,next,?_⟩
  rw [← List.append_assoc]
  have step : (if fresh = true then (ok true : Result Bool) else ok added) = ok (fresh || added) := by
    cases fresh <;> rfl
  simp only [done,ite_false,vec_index_ok pick,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,step,inc]
  rcases run with ⟨changed,dst,checked,alive,passed,ordinary⟩ | failed
  · refine .inl ⟨changed,dst,?_,alive,passed,?_⟩
    · exact checked
    · rw [loop.eq_1]
      simpa only [IdSet.try_insert_all_loop,IdSet.try_insert_all_loop.body,done,ite_false,
        vec_index_ok pick,direct_insert_id,insert,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,step,inc] using ordinary
  · exact .inr failed
termination_by other.items.val.length - i.val
decreasing_by omega

theorem MergeHost.decision_copy (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (src : IdSet) (count : src.items.val.length ≤ bound) (room : bound + 2 ≤ Usize.max) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ dst, IdSet.try_copy (table.IndexBuffer.Blanket host) src state = ok (.Ok dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        IdSet.try_copy directIds src () = ok (.Ok dst,())) ∨
      ∃ reason, IdSet.try_copy (table.IndexBuffer.Blanket host) src state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨mid,⟨s,call,active,pass,start⟩ | ⟨reason,call,stop⟩⟩ :=
    b.sized_decision width here paid (alloc.vec.Vec.len src.items)
  case inr =>
    refine ⟨_,.reserve b.wordSize count,mid,.inr ⟨reason,?_,stop⟩⟩
    simp [IdSet.try_copy,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have rep := idSet_new_spec
  rw [start,spec_ok] at rep
  obtain ⟨writes,charge,next,run⟩ := b.decision_rows (other := src) width active pass rep
    0#usize false (by simpa using count) room
  refine ⟨_,.append (.reserve b.wordSize count) charge,next,?_⟩
  rw [← List.append_assoc]
  rcases run with ⟨changed,dst,checked,alive,passed,ordinary⟩ | ⟨reason,dst,checked,stop⟩
  · refine .inl ⟨dst,?_,alive,passed,?_⟩ <;>
      simp only [IdSet.try_copy,IdSet.try_insert_all,call,direct_sized_ids,start,
        checked,ordinary,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  · refine .inr ⟨reason,?_,stop⟩
    simp [IdSet.try_copy,IdSet.try_insert_all,call,checked,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

theorem MergeHost.decision_union (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {x y : IdSet} {xs ys : List Nat} (left : IdSetRep x xs) (right : IdSetRep y ys)
    (count : xs.length + ys.length ≤ bound) (room : bound + 2 ≤ Usize.max) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ dst, IdSet.try_union (table.IndexBuffer.Blanket host) x y state = ok (.Ok dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        IdSet.union x y = ok dst ∧ IdSetRep dst (idUnion xs ys)) ∨
      ∃ reason, IdSet.try_union (table.IndexBuffer.Blanket host) x y state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨first,bill,mid,⟨s,call,active,pass,start⟩ | ⟨reason,call,stop⟩⟩ :=
    b.decision_copy width here paid x (by rw [idSetRep_length left]; omega) room
  case inr =>
    refine ⟨_,bill,mid,.inr ⟨reason,?_,stop⟩⟩
    simp [IdSet.try_union,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have rep := idSet_copy_spec left (by omega)
  simp only [IdSet.copy,start,uncurry,bind_ok,plan.types.copied,spec_ok] at rep
  obtain ⟨writes,charge,next,run⟩ := b.decision_rows (other := y) width active pass rep
    0#usize false (by simpa [idSetRep_length right] using count) room
  refine ⟨_,.append bill charge,next,?_⟩
  rw [← List.append_assoc]
  rcases run with ⟨changed,dst,checked,alive,passed,ordinary⟩ | ⟨reason,dst,checked,stop⟩
  · have eq : IdSet.union x y = ok dst := by
      simp only [IdSet.union,IdSet.try_union,IdSet.try_insert_all,start,ordinary,
        uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
    refine .inl ⟨dst,?_,alive,passed,eq,?_⟩
    · simp only [IdSet.try_union,IdSet.try_insert_all,call,checked,
        uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    · have h := idSet_union_spec left right (by omega)
      rwa [eq,spec_ok] at h
  · refine .inr ⟨reason,?_,stop⟩
    simp [IdSet.try_union,IdSet.try_insert_all,call,checked,uncurry,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end Lemma.Ir.Execution
