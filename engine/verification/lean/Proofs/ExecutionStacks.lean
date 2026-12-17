module
public import Proofs.ExecutionSupply
public import Proofs.Machine.IdStacks

/-! A push can reuse an inactive slot. A failed growth leaves the entire stack intact. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Machine

namespace Lemma.Ir.Execution
open Lemma.eval Lemma.eval.storage

theorem try_stack_push_spec {M : Type} (host : Storage M) (state : M)
    (s : stacks.PlaceStack) (p : stacks.Pending) (buffer : Buffer)
    {m : Machine} {prior : List Event}
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (live : s.top.val ≤ s.items.val.length)
    (atTop : buffer.At host state s.items s.top m prior) :
    let history := prior ++ buffer.events s.top
    stacks.PlaceStack.try_push host s state p ⦃ r => match r.1 with
      | .Ok _ => StackOk r.2.1 Usize.max ∧ r.2.1.top.val = s.top.val + 1 ∧
        stackOf r.2.1 = stackOf s ++ [p] ∧
        stacks.PlaceStack.push s p = ok r.2.1 ∧ Passed m history ∧
        Backed host state r.2.2 s.items (s.top.val+1) buffer.capacity
      | .Err reason => r.2.1 = s ∧ ∀ rest, ResourceFailureAt m (history ++ rest)
        (stopAt (s.top.val+1) buffer.stride reason) ⦄ := by
  dsimp only
  unfold stacks.PlaceStack.try_push
  obtain ⟨⟨out,next,v⟩,call,same,response⟩ := Lemma.Proofs.spec_imp_exists
    (reserve_index_spec host state s.items s.top buffer.capacity buffer.stride
      passed width atTop.layout atTop.grant)
  change v = s.items at same
  subst v
  simp only [call,bind_ok,uncurry]
  cases out with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    intro rest
    rw [← List.append_assoc]
    exact response rest
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    obtain ⟨result,callPush,valid,top,items⟩ := Lemma.Proofs.spec_imp_exists
      (stack_push_fits s Usize.max p ⟨live,s.items.property⟩ response.1 le_rfl)
    simp only [callPush,bind_ok,spec_ok]
    exact ⟨valid,top,items,trivial,response.2⟩

theorem try_stack_push_completes {M : Type} (host : Storage M) (state : M)
    (s : stacks.PlaceStack) (p : stacks.Pending) (buffer : Buffer)
    {m : Machine} {prior : List Event}
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (live : s.top.val ≤ s.items.val.length)
    (atTop : buffer.At host state s.items s.top m prior)
    (input : InputFits m (prior ++ buffer.events s.top))
    (enough : Sufficient m (prior ++ buffer.events s.top)) :
    ∃ result next, stacks.PlaceStack.try_push host s state p = ok (.Ok (),result,next) ∧
      stackOf result = stackOf s ++ [p] := by
  obtain ⟨⟨out,result,next⟩,call,post⟩ := Lemma.Proofs.spec_imp_exists
    (try_stack_push_spec host state s p buffer passed width live atTop)
  cases out with
  | Ok => exact ⟨result,next,call,post.2.2.1⟩
  | Err reason =>
    have fail := post.2 []
    simp only [List.append_nil] at fail
    exact (no_failure input enough _ fail).elim

theorem try_idstack_push_spec {M : Type} (host : Storage M) (state : M)
    (s : stacks.IdStack) (x : Usize) (buffer : Buffer)
    {m : Machine} {prior : List Event}
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (live : s.top.val ≤ s.items.val.length)
    (atTop : buffer.At host state s.items s.top m prior) :
    let history := prior ++ buffer.events s.top
    stacks.IdStack.try_push host s state x ⦃ r => match r.1 with
      | .Ok _ => IdStackOk r.2.1 Usize.max ∧ r.2.1.top.val = s.top.val + 1 ∧
        idsOf r.2.1 = idsOf s ++ [x] ∧
        stacks.IdStack.push s x = ok r.2.1 ∧ Passed m history ∧
        Backed host state r.2.2 s.items (s.top.val+1) buffer.capacity
      | .Err reason => r.2.1 = s ∧ ∀ rest, ResourceFailureAt m (history ++ rest)
        (stopAt (s.top.val+1) buffer.stride reason) ⦄ := by
  dsimp only
  unfold stacks.IdStack.try_push
  obtain ⟨⟨out,next,v⟩,call,same,response⟩ := Lemma.Proofs.spec_imp_exists
    (reserve_index_spec host state s.items s.top buffer.capacity buffer.stride
      passed width atTop.layout atTop.grant)
  change v = s.items at same
  subst v
  simp only [call,bind_ok,uncurry]
  cases out with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    intro rest
    rw [← List.append_assoc]
    exact response rest
  | Ok =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    obtain ⟨result,callPush,valid,top,items⟩ := Lemma.Proofs.spec_imp_exists
      (idstack_push_fits s Usize.max x ⟨live,s.items.property⟩ response.1 le_rfl)
    simp only [callPush,bind_ok,spec_ok]
    exact ⟨valid,top,items,trivial,response.2⟩

theorem try_idstack_push_completes {M : Type} (host : Storage M) (state : M)
    (s : stacks.IdStack) (x : Usize) (buffer : Buffer)
    {m : Machine} {prior : List Event}
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (live : s.top.val ≤ s.items.val.length)
    (atTop : buffer.At host state s.items s.top m prior)
    (input : InputFits m (prior ++ buffer.events s.top))
    (enough : Sufficient m (prior ++ buffer.events s.top)) :
    ∃ result next, stacks.IdStack.try_push host s state x = ok (.Ok (),result,next) ∧
      idsOf result = idsOf s ++ [x] := by
  obtain ⟨⟨out,result,next⟩,call,post⟩ := Lemma.Proofs.spec_imp_exists
    (try_idstack_push_spec host state s x buffer passed width live atTop)
  cases out with
  | Ok => exact ⟨result,next,call,post.2.2.1⟩
  | Err reason =>
    have fail := post.2 []
    simp only [List.append_nil] at fail
    exact (no_failure input enough _ fail).elim

end Lemma.Ir.Execution
