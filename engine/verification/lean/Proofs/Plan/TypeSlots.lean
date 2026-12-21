module
public import Proofs.Plan.TypeRecord
public import Proofs.Plan.TypingMachineOps

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec plan.typing plan.occurrences

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {stride : Usize} {g : Growth}

/-- Without a type, the frame is marked failed. Refusing a typed result
leaves the frame intact, including its failure flag. -/
theorem checked_deliver {f out : Frame} {value : Option ir.syntax.Ty}
    (physical : g.At host m live stride state prior f.kids)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : f.kids.val.length < Usize.max) (direct : directDeliver f value () = ok (.Ok (),out,())) :
    let history := prior ++ operandWrite g stride.val f.kids.val.length value.isSome
    ∃ next, (try_deliver (Slot.Blanket ir.syntax.Ty host) f value state = ok (.Ok (),out,next) ∧
        live next history ∧ Passed m history) ∨
      ∃ reason, try_deliver (Slot.Blanket ir.syntax.Ty host) f value state = ok (.Err reason,f,next) ∧
        SC.WriteStop m history reason := by
  cases value with
  | none =>
    simp only [directDeliver,try_deliver] at direct
    have eq := (Prod.mk.inj (Prod.mk.inj (ok_injective direct)).2).1
    subst out
    exact ⟨state,.inl ⟨rfl,by simpa [operandWrite] using here,by simpa [operandWrite] using passed⟩⟩
  | some ty =>
    obtain ⟨next,⟨v,push,write,alive,pass⟩ | ⟨reason,write,stop⟩⟩ :=
      SC.checked_slot physical ty here passed width small
    · simp only [directDeliver,try_deliver,Direct.Insts.Lemma_irPlanTypingSlot.store,
        push,uncurry,bind_ok] at direct
      have eq := (Prod.mk.inj (Prod.mk.inj (ok_injective direct)).2).1
      subst out
      change Slot.Blanket.store host state f.kids ty = _ at write
      exact ⟨next,.inl ⟨by simp [try_deliver,write,uncurry],alive,pass⟩⟩
    · change Slot.Blanket.store host state f.kids ty = _ at write
      exact ⟨next,.inr ⟨reason,by simp [try_deliver,write,uncurry],stop⟩⟩

/-- Scope search makes no allocation. Only the absent pair of parent and
type needs room for a new node. -/
theorem checked_push_at {available : Nat} {t out : Typer} {ty : ir.syntax.Ty} {parent id found : Usize}
    (physical : AtCapacity available host m live stride state prior t.scopes)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : t.scopes.val.length < Usize.max)
    (search : Typer.try_push_loop t parent ty 0#usize 0#usize = ok (t,found))
    (direct : directPush t parent ty () = ok (.Ok id,out,())) :
    let history := prior ++ (if found ≠ 0#usize then [] else appendEvents available stride.val t.scopes.val.length)
    let call := Typer.try_push (Slot.Blanket ScopeNode host) t parent ty state
    ∃ next, (call = ok (.Ok id,out,next) ∧ live next history ∧ Passed m history) ∨
      ∃ reason, call = ok (.Err reason,t,next) ∧ SC.WriteStop m history reason := by
  dsimp only
  unfold directPush Typer.try_push at direct
  unfold Typer.try_push
  simp only [search,bind_ok,uncurry] at direct ⊢
  by_cases zero : found = 0#usize
  · simp only [zero,ite_true,ne_eq,not_true_eq_false,
      ite_false] at direct ⊢
    obtain ⟨next,⟨v,push,write,alive,pass⟩ | ⟨reason,write,stop⟩⟩ :=
      SC.checked_slot_at physical ({parent,ty} : ScopeNode) here passed width small
    · simp only [Direct.Insts.Lemma_irPlanTypingSlot.store,push,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq,and_true] at direct
      obtain ⟨rfl,rfl⟩ := direct
      change Slot.Blanket.store host state t.scopes ⟨parent,ty⟩ = _ at write
      exact ⟨next,.inl ⟨by simp [write,uncurry,core.result.Result.Insts.CoreOpsTry.branch],alive,pass⟩⟩
    · change Slot.Blanket.store host state t.scopes ⟨parent,ty⟩ = _ at write
      exact ⟨next,.inr ⟨reason,by simp [write,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from],stop⟩⟩
  · simp only [zero,ite_false,ok.injEq,Prod.mk.injEq,core.result.Result.Ok.injEq,and_true] at direct
    obtain ⟨rfl,rfl⟩ := direct
    refine ⟨state,.inl ⟨by simp [zero],?_,?_⟩⟩
    · simpa [zero] using here
    · simpa [zero] using passed

theorem checked_push {t out : Typer} {ty : ir.syntax.Ty} {parent id found : Usize}
    (physical : g.At host m live stride state prior t.scopes)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : t.scopes.val.length < Usize.max)
    (search : Typer.try_push_loop t parent ty 0#usize 0#usize = ok (t,found))
    (direct : directPush t parent ty () = ok (.Ok id,out,())) :
    let history := prior ++ scopeWrite g stride.val t.scopes.val.length (decide (found ≠ 0#usize))
    let call := Typer.try_push (Slot.Blanket ScopeNode host) t parent ty state
    ∃ next, (call = ok (.Ok id,out,next) ∧ live next history ∧ Passed m history) ∨
      ∃ reason, call = ok (.Err reason,t,next) ∧ SC.WriteStop m history reason := by
  simpa only [scopeWrite,decide_eq_true_eq,Growth.push] using checked_push_at physical here passed width small search direct

/-- A sibling may reuse the next frame even when the host will not grant
another slot. Only the high-water mark needs an allocation check. -/
theorem checked_enter {stack out : alloc.vec.Vec Frame} {top : Usize} {child : Frame}
    (physical : g.At host m live stride state prior stack)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (inside : top.val ≤ stack.val.length) (small : top.val < Usize.max)
    (direct : try_enter (Direct.Insts.Lemma_irPlanTypingSlot Frame) stack top child () =
      ok (.Ok (),out,())) :
    let history := prior ++ frameWrite g stride.val stack.val.length top.val
    let call := try_enter (Slot.Blanket Frame host) stack top child state
    ∃ next, (call = ok (.Ok (),out,next) ∧ live next history ∧ Passed m history) ∨
      ∃ reason, call = ok (.Err reason,stack,next) ∧ SC.WriteStop m history reason := by
  dsimp only
  unfold try_enter at direct ⊢
  by_cases reuse : top < stack.len
  · have lt : top.val < stack.val.length := by simpa [alloc.vec.Vec.len_val] using
      (show top.val < stack.len.val from reuse)
    have zero : top.val + 1 - stack.val.length = 0 := by omega
    obtain ⟨⟨old,back⟩,get,_⟩ := spec_imp_exists
      (alloc.vec.Vec.index_mut_usize_spec stack top lt)
    simp only [reuse,ite_true,alloc.vec.Vec.index_mut_slice_index,get,bind_ok,uncurry] at direct ⊢
    have eq := (Prod.mk.inj (Prod.mk.inj (ok_injective direct)).2).1
    subst out
    exact ⟨state,.inl ⟨rfl,by simpa [frameWrite,zero,Growth.writes] using here,
      by simpa [frameWrite,zero,Growth.writes] using passed⟩⟩
  · have full : top.val = stack.val.length := by
      have le : ¬ top.val < stack.len.val := reuse
      rw [alloc.vec.Vec.len_val] at le
      change ¬ top.val < stack.val.length at le
      omega
    have events : frameWrite g stride.val stack.val.length top.val =
        g.push stride.val stack.val.length := by simp [frameWrite,full,Growth.writes]
    rw [events]
    simp only [reuse,ite_false] at direct ⊢
    obtain ⟨next,⟨v,push,write,alive,pass⟩ | ⟨reason,write,stop⟩⟩ :=
      SC.checked_slot physical child here passed width (by omega)
    · simp only [Direct.Insts.Lemma_irPlanTypingSlot.store,push,bind_ok,uncurry] at direct
      have eq := (Prod.mk.inj (Prod.mk.inj (ok_injective direct)).2).1
      subst out
      change Slot.Blanket.store host state stack child = _ at write
      exact ⟨next,.inl ⟨by simp [write,uncurry],alive,pass⟩⟩
    · change Slot.Blanket.store host state stack child = _ at write
      exact ⟨next,.inr ⟨reason,by simp [write,uncurry],stop⟩⟩

end Lemma.Link.PlanRoom
