module
public import Proofs.Query.DecisionWrites
public import Proofs.Query.RustRequiredSet

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable Lemma.eval.query.table Lemma.eval.query.machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}

theorem MergeHost.meet_rows {state : M} {prior : List Event} (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {s x y : IdSet} {xs ys : List Nat} (rep : IdSetRep s xs) (right : IdSetRep y ys)
    (i : Usize) (count : xs.length + (x.items.val.length - i.val) ≤ bound)
    (room : bound + 2 ≤ Usize.max) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ dst, try_meet_loop (table.IndexBuffer.Blanket host)
        x y state s i = ok (.Ok dst,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes) ∧ try_meet_loop directIds x y () s i = ok (.Ok dst,())) ∨
      ∃ reason, try_meet_loop (table.IndexBuffer.Blanket host)
        x y state s i = ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  unfold try_meet_loop
  rw [loop.eq_1]
  simp only [try_meet_loop.body]
  by_cases done : i ≥ x.items.len
  · refine ⟨[],.empty,state,.inl ⟨s,by simp [done],by simpa using here,by simpa using paid,?_⟩⟩
    rw [loop.eq_1]
    simp [done]
  have lt : i.val < x.items.val.length := by scalar_tac
  let id := x.items.val[i.val]
  have pick : x.items.val[i.val]? = some id := List.getElem?_eq_getElem lt
  obtain ⟨found,lookup,_⟩ := spec_imp_exists (idSet_contains_spec right id)
  obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have hj : j.val = i.val + 1 := by simpa using eq
  cases found
  · obtain ⟨writes,charge,next,run⟩ :=
      b.meet_rows (x := x) width here paid rep right j (by omega) room
    refine ⟨_,charge,next,?_⟩
    simp only [done,ite_false,vec_index_ok pick,lookup,bind_ok,Bool.false_eq_true,inc]
    rcases run with ⟨dst,checked,alive,passed,ordinary⟩ | failed
    · refine .inl ⟨dst,checked,alive,passed,?_⟩
      rw [loop.eq_1]
      simpa only [try_meet_loop,try_meet_loop.body,done,ite_false,vec_index_ok pick,
        lookup,bind_ok,Bool.false_eq_true,inc] using ordinary
    · exact .inr failed
  obtain ⟨writes,charge,mid,⟨fresh,t,call,active,pass,insert⟩ | ⟨reason,t,call,stop⟩⟩ :=
    b.decision_insert (bound := bound) width here paid rep (by omega) (by omega) id
  case inr =>
    refine ⟨_,charge,mid,.inr ⟨reason,?_,stop⟩⟩
    simp [done,vec_index_ok pick,lookup,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨row,r,_,kept⟩ := spec_imp_exists (idSet_insert_spec rep id (by omega))
  rw [insert] at r
  cases ok_injective r
  have nextCount : (if id.val ∈ xs then xs else xs ++ [id.val]).length +
      (x.items.val.length - j.val) ≤ bound := by
    split
    · omega
    · rw [List.length_append,List.length_singleton]; omega
  obtain ⟨later,bill,next,run⟩ :=
    b.meet_rows (x := x) width active pass kept right j nextCount room
  refine ⟨_,.append charge bill,next,?_⟩
  rw [← List.append_assoc]
  simp only [done,ite_false,vec_index_ok pick,lookup,ite_true,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,inc]
  rcases run with ⟨dst,checked,alive,passed,ordinary⟩ | failed
  · refine .inl ⟨dst,checked,alive,passed,?_⟩
    rw [loop.eq_1]
    simpa only [try_meet_loop,try_meet_loop.body,done,ite_false,vec_index_ok pick,lookup,ite_true,
      direct_insert_id,insert,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc] using ordinary
  · exact .inr failed
termination_by x.items.val.length - i.val
decreasing_by all_goals omega

theorem MergeHost.decision_meet (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {x y : IdSet} {xs ys : List Nat} (left : IdSetRep x xs) (right : IdSetRep y ys)
    (count : xs.length ≤ bound) (room : bound + 2 ≤ Usize.max) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      (∃ dst, try_meet (table.IndexBuffer.Blanket host) x y state = ok (.Ok dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
        QueryRequired.directKeyMeet x y = ok dst ∧ IdSetRep dst (xs.filter (· ∈ ys))) ∨
      ∃ reason, try_meet (table.IndexBuffer.Blanket host) x y state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨mid,⟨s,call,active,pass,start⟩ | ⟨reason,call,stop⟩⟩ :=
    b.empty_decision width here paid
  case inr =>
    refine ⟨_,.start b.wordSize,mid,.inr ⟨reason,?_,stop⟩⟩
    simp [try_meet,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have rep := idSet_new_spec
  rw [start,spec_ok] at rep
  obtain ⟨writes,charge,next,run⟩ := b.meet_rows (x := x) width active pass rep right
    0#usize (by simpa [idSetRep_length left] using count) room
  refine ⟨_,.append (.start b.wordSize) charge,next,?_⟩
  rw [← List.append_assoc]
  simp only [try_meet,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rcases run with ⟨dst,checked,alive,passed,ordinary⟩ | failed
  · have eq : QueryRequired.directKeyMeet x y = ok dst := by
      simp only [QueryRequired.directKeyMeet,try_meet,direct_new_ids,start,ordinary,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,plan.types.copied]
    refine .inl ⟨dst,checked,alive,passed,eq,?_⟩
    have h := QueryRequired.meet_spec left right (by omega)
    rwa [eq,spec_ok] at h
  · exact .inr failed

end Lemma.Ir.Execution
