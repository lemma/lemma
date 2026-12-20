module
public import Proofs.Heap.Slots
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.WriteOccurrence
public import Proofs.Plan.OccChildren

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom
open plan.occurrences HeapSpec

variable {M : Type} {host : eval.storage.Storage M} {m : Machine} {state : M}
  {prior : List Event} {live : M → List Event → Prop} {stride : Usize} {g : Growth}
  {ra : ir.annotations.Annotations} {node : ir.program.Node}
  {o : Occurrence} {count : Usize} {kids : alloc.vec.Vec Occurrence}

/-- At a stack push the current host state includes all previous output writes. -/
def WritesAt (g : Growth) (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (stride : Usize) : Prop :=
  ∀ {s history}, live s history → Passed m history →
    ∀ cells : alloc.vec.Vec Occurrence, g.At host m live stride s history cells

private theorem kids_unfold (inst : RootBuffer M) (s : M) (node : ir.program.Node)
    (ra : ir.annotations.Annotations) (o : Occurrence) (count : Usize)
    (stack : alloc.vec.Vec Occurrence) (top i : Usize) :
    push_children_loop inst node ra o.expr o.in_body o.ann stack top s count i = (do
      let action ← push_children_loop.body inst node ra o.expr o.in_body o.ann count stack top s i
      match action with
      | .cont q => push_children_loop inst node ra o.expr o.in_body o.ann q.1 q.2.1 q.2.2.1 count q.2.2.2
      | .done x => ok x) := by
  unfold push_children_loop
  rw [loop.eq_def]
  congr 1
  funext action
  cases action <;> rfl

theorem checked_children {state : M} {prior : List Event}
    (physical : WritesAt g host m live stride)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior)
    (stack : alloc.vec.Vec Occurrence) (top i : Usize)
    (view : ChildView node ra o count i.val kids)
    (active : top.val ≤ stack.val.length)
    (space : top.val + min i.val kids.val.length < Usize.max)
    (room : (top.val + min i.val kids.val.length) * stride.val < 2 ^ (m.bits - 1))
    (v : alloc.vec.Vec Occurrence) (t : Usize)
    (direct : push_children_loop directRoots node ra o.expr o.in_body o.ann stack top () count i =
      ok (.Ok t,v,())) :
    let n := top.val + min i.val kids.val.length
    let history := prior ++ g.writes stride.val stack.val.length (n - stack.val.length)
    ∃ next, (push_children_loop (RootBuffer.Blanket host) node ra o.expr o.in_body o.ann
        stack top state count i = ok (.Ok t,v,next) ∧ live next history ∧ Passed m history) ∨
      ∃ old bytes, push_children_loop (RootBuffer.Blanket host) node ra o.expr o.in_body o.ann
        stack top state count i = ok (.Err .Refused,old,next) ∧
        ∀ rest, ResourceFailureAt m (history ++ rest) (.refused bytes) := by
  dsimp only
  rw [kids_unfold directRoots () node ra o] at direct
  rw [kids_unfold _ state node ra o]
  by_cases more : i > 0#usize
  · obtain ⟨j,sub,hj⟩ := usize_sub_ok (x := i) (y := 1#usize) (by scalar_tac)
    have less : j.val < i.val := by scalar_tac
    have read := view j less
    have rest : ChildView node ra o count j.val kids :=
      fun k h => view k (by omega)
    simp only [push_children_loop.body,more,↓reduceIte,sub,bind_ok,read] at direct ⊢
    by_cases valid : j.val < kids.val.length
    · simp only [List.getElem?_eq_getElem valid] at direct ⊢
      obtain ⟨u,add,hu⟩ := usize_add_ok (x := top) (y := 1#usize) (by scalar_tac)
      have same : u.val + min j.val kids.val.length = top.val + min i.val kids.val.length := by
        scalar_tac
      by_cases spare : top < alloc.vec.Vec.len stack
      · have lt := (vec_len_lt stack top).mp spare
        have get : stack[top.val]? = some stack.val[top.val] := List.getElem?_eq_getElem lt
        simp only [spare,↓reduceIte,alloc.vec.Vec.index_mut_slice_index,vec_idx_mut (v := stack) top get,bind_ok,add,uncurry] at direct ⊢
        have resumed := checked_children physical width here passed _ u j rest
          (by simp [alloc.vec.Vec.set_val_eq]; scalar_tac) (by omega) (by rwa [same]) v t direct
        simpa only [same,alloc.vec.Vec.set_val_eq,List.length_set] using resumed
      · have full : top.val = stack.val.length := by
          have := mt (vec_len_lt stack top).mpr spare
          omega
        have high : stack.val.length < top.val + min i.val kids.val.length := by omega
        have fit := lt_of_le_of_lt (Nat.mul_le_mul_right stride.val high) room
        obtain ⟨next,decision⟩ := checked_write (value := kids.val[j.val])
          (physical here passed stack) here passed width (by omega) fit
        rw [show top.val + min i.val kids.val.length - stack.val.length =
            (top.val + min i.val kids.val.length - (stack.val.length + 1)) + 1 by omega,
          Growth.writes,← List.append_assoc]
        simp only [spare,↓reduceIte] at direct ⊢
        rcases decision with granted | denied
        · obtain ⟨written,wr,call,alive,success⟩ := granted
          obtain ⟨w,wd,len⟩ := direct_write stack kids.val[j.val] (by omega)
          rw [wr,ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at wd
          have equal := wd.2.2
          subst w
          simp only [wr,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,add] at direct ⊢
          have resumed := checked_children physical width alive success written u j rest
            (by rw [len,List.length_append]; simp; scalar_tac) (by omega) (by rwa [same]) v t direct
          have length : written.val.length = stack.val.length + 1 := by simp [len]
          simpa only [same,length] using resumed
        · obtain ⟨call,fail⟩ := denied
          refine ⟨next,.inr ⟨stack,(stack.val.length + 1) * stride.val,?_,?_⟩⟩
          · simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
          · intro suffix
            simp only [List.append_assoc]
            simpa only [List.append_assoc] using fail
              (g.writes stride.val (stack.val.length + 1)
                (top.val + min i.val kids.val.length - (stack.val.length + 1)) ++ suffix)
    · simp only [List.getElem?_eq_none (by omega : kids.val.length ≤ j.val),bind_ok] at direct ⊢
      have same : min j.val kids.val.length = min i.val kids.val.length := by omega
      have resumed := checked_children physical width here passed stack top j rest active
        (by omega) (by rwa [same]) v t direct
      simpa only [same] using resumed
  · have zero : i.val = 0 := by scalar_tac
    simp only [push_children_loop.body,more,↓reduceIte,bind_ok,ok.injEq,Prod.mk.injEq,
      core.result.Result.Ok.injEq] at direct
    refine ⟨state,.inl ⟨?_,?_,?_⟩⟩
    · simp [push_children_loop.body,more,bind_ok,direct.1,direct.2.1]
    · simpa [zero,Nat.sub_eq_zero_of_le active,Growth.writes] using here
    · simpa [zero,Nat.sub_eq_zero_of_le active,Growth.writes] using passed
termination_by i.val
decreasing_by all_goals omega

end Lemma.Link.PlanRoom
