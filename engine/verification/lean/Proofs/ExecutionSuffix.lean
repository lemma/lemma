module
public import Proofs.ExecutionInputPath

/-! Validation precedes the first write of a suffix. Every stored segment
extends the path constructed by the preceding iteration. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

theorem input_named (n : Usize) :
    request.named n = ok (decide (n.val < nameLimit)) := by
  have fits : n.val < 2 ^ 64 := by
    have le : n.val ≤ Usize.max := by scalar_tac
    rcases Usize.bounds_eq with h | h <;> rw [h] at le <;>
      simp [U32.max_eq,U64.max_eq] at le <;> omega
  have cast : (UScalar.cast .U64 n).val = n.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simpa using fits)
  simp [request.named,lift,cast,nameLimit]
  exact decide_eq_decide.mpr Iff.rfl

theorem check_segment (s : heap.Seg) :
    (match s with
    | .Label n => request.named n
    | .Application n => request.named n
    | .Position _ => ok true) ⦃ r => r = true ↔ Key.Named [inputSegment s] ⦄ := by
  cases s <;> simp [input_named,Key.Named,inputSegment]

theorem named_part {s : heap.Seg} {l : List heap.Seg}
    (all : Key.Named (l.map inputSegment)) (atS : s ∈ l) :
    Key.Named [inputSegment s] := by
  intro t mem
  rw [List.mem_singleton.mp mem]
  exact all _ (List.mem_map_of_mem atS)

theorem check_suffix (parts : Slice heap.Seg) :
    request.valid_suffix parts ⦃ r => r = true ↔ Key.Named (parts.val.map inputSegment) ⦄ := by
  unfold request.valid_suffix request.valid_suffix_loop
  apply loop.spec_decr_nat
    (measure := fun i : Usize => parts.val.length - i.val)
    (inv := fun i => Key.Named ((parts.val.take i.val).map inputSegment))
  · intro i valid
    unfold request.valid_suffix_loop.body
    by_cases next : i < parts.len
    · have lt : i.val < parts.val.length := by simpa using next
      have read : Slice.index_usize parts i = ok parts.val[i.val] :=
        slice_index_ok (List.getElem?_eq_getElem lt)
      simp only [next,ite_true,read,bind_ok]
      step with check_segment parts.val[i.val] as ⟨b,good⟩
      cases b with
      | false =>
        simp only [Bool.false_eq_true,ite_false,spec_ok]
        exact ⟨False.elim,fun all => Bool.false_ne_true (good.mpr (named_part all (List.getElem_mem lt)))⟩
      | true =>
        simp only [ite_true]
        step as ⟨k,succ⟩
        refine ⟨?_,by omega⟩
        rw [succ,List.take_add_one,List.getElem?_eq_getElem lt]
        simp only [Option.toList_some,List.map_append,List.map_cons,List.map_nil]
        intro t mem
        exact (List.mem_append.mp mem).elim (valid t) (good.mp rfl t)
    · have le : parts.val.length ≤ i.val := by simpa using next
      rw [List.take_of_length_le le] at valid
      simp [next,valid]
  · simp [Key.Named]

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state initial : M} {prior start : List Event} {cell word : Usize} {h base : heap.Heap}

theorem store_suffix (access : PathHost host m live cell word)
    (data : InputHeap m.bits h) (alive : live state prior) (paid : Passed m prior)
    (trail : InputTrail host m live cell word initial start base state prior h)
    {parent : Usize} {key : Key} (atKey : PathRep h parent.val key)
    {parts : Slice heap.Seg} (named : Key.Named (parts.val.map inputSegment)) :
    request.try_suffix host h parent parts state ⦃ r => match r.1 with
      | .Err reason => CellStop m start (h.cells.val.length + parts.val.length) reason
      | .Ok id => InputHeap m.bits r.2.1 ∧ HeapExtends h r.2.1 ∧
        r.2.1.cells.val.length ≤ h.cells.val.length + parts.val.length ∧
        PathRep r.2.1 id.val (key ++ parts.val.map inputSegment) ∧
        ∃ events, InputTrail host m live cell word initial start base r.2.2 events r.2.1 ∧
          live r.2.2 events ∧ Passed m events ⦄ := by
  unfold request.try_suffix request.try_suffix_loop
  apply loop.spec_decr_nat
    (measure := fun (q : heap.Heap × M × Usize × Usize) => parts.val.length - q.2.2.2.val)
    (inv := fun ⟨cur,s,id,i⟩ => i.val ≤ parts.val.length ∧ InputHeap m.bits cur ∧
      HeapExtends h cur ∧ cur.cells.val.length ≤ h.cells.val.length + i.val ∧
      PathRep cur id.val (key ++ (parts.val.take i.val).map inputSegment) ∧
      ∃ events, InputTrail host m live cell word initial start base s events cur ∧
        live s events ∧ Passed m events)
  · rintro ⟨cur,s,id,i⟩ ⟨le,valid,ext,added,rep,events,hist,here,pass⟩
    simp only at le valid ext added rep hist here ⊢
    unfold request.try_suffix_loop.body
    by_cases done : i ≥ parts.len
    · have eq : i.val = parts.val.length := by simp at done; omega
      simp only [done,ite_true,spec_ok]
      rw [eq,List.take_length] at rep
      exact ⟨valid,ext,by omega,rep,events,hist,here,pass⟩
    have lt : i.val < parts.val.length := by simpa using done
    have read : Slice.index_usize parts i = ok parts.val[i.val] :=
      slice_index_ok (List.getElem?_eq_getElem lt)
    obtain ⟨⟨result,out,next⟩,call,post⟩ := spec_imp_exists
      (valid.step access here pass hist rep (named_part named (List.getElem_mem lt)))
    simp only [done,ite_false,read,bind_ok,call]
    cases result with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at post ⊢
      exact CellStop.earlier (count' := h.cells.val.length + parts.val.length) (count := cur.cells.val.length + 1) post hist.prefix (by omega)
    | Ok value =>
      simp only at post
      obtain ⟨okHeap,grows,cost,placed,history⟩ := post
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨k,succ⟩
      refine ⟨by omega,okHeap,heapExtends_trans ext grows,by omega,?_,history,by omega⟩
      rw [succ,List.take_add_one,List.getElem?_eq_getElem lt]
      simpa only [Option.toList_some,List.map_append,List.map_cons,List.map_nil,List.append_assoc] using placed
  · simp only
    exact ⟨Nat.zero_le _,data,heapExtends_refl _,by simp,by simpa using atKey,prior,trail,alive,paid⟩

end Lemma.Ir.Execution
