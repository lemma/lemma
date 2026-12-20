module
public import Proofs.Plan.FactLayouts
public import Proofs.ExecutionFresh
public import Proofs.Heap.Bind

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.PlanRoom

variable {M T : Type} {host : eval.storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {state : M} {prior : List Event} {stride : Usize}

/-- The checked call makes exactly the requested writes or stops at the
first refused allocation. A later caller may extend the planned history. -/
def Supplied (m : Machine) (live : M → List Event → Prop) (history : List Event)
    (call : Result (core.result.Result T eval.storage.Stop × M)) (expected : T) : Prop :=
  ∃ next, (call = ok (.Ok expected,next) ∧ live next history ∧ Passed m history) ∨
    (call = ok (.Err .Refused,next) ∧ ∃ bytes, ResourceFailureAt m history (.refused bytes))

theorem Supplied.continueWith {V : Type} {history tail : List Event}
    {call : Result (core.result.Result T eval.storage.Stop × M)} {expected : T}
    {result : Result (core.result.Result V eval.storage.Stop × M)} {target : V}
    (given : Supplied m live history call expected)
    (success : ∀ next, call = ok (.Ok expected,next) → live next history → Passed m history →
      Supplied m live (history ++ tail) result target)
    (failure : ∀ next, call = ok (.Err .Refused,next) → result = ok (.Err .Refused,next)) :
    Supplied m live (history ++ tail) result target := by
  obtain ⟨next,okCall | denied⟩ := given
  · exact success next okCall.1 okCall.2.1 okCall.2.2
  obtain ⟨stop,bytes,before,e,after,eq,reason,passed⟩ := denied
  exact ⟨next,.inr ⟨failure next stop,bytes,before,e,after ++ tail,
    by simp [eq],reason,passed⟩⟩

theorem Supplied.done {x : T} (here : live state prior) (passed : Passed m prior) :
    Supplied m live prior (ok (.Ok x,state)) x :=
  ⟨state,.inl ⟨rfl,here,passed⟩⟩

open plan.premises

structure FactHost (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (header : Usize) : Prop where
  labels : FreshHost (alloc.vec.Vec Usize) host m live header
  openRows : FreshHost (alloc.vec.Vec Bool) host m live header
  flags : FreshHost Bool host m live 1#usize

theorem supply_row (physical : FreshHost T host m live stride)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (count : Usize) (room : count.val * stride.val < 2 ^ (Usize.numBits - 1)) :
    Supplied m live (prior ++ freshEvents count.val stride.val)
      (TableBuffer.Blanket.fresh T host state count) (alloc.vec.Vec.new T) := by
  obtain ⟨⟨decision,next,row⟩,call,rfl,post⟩ := spec_imp_exists
    (fresh_reserve physical count here passed width (by simpa [width] using room))
  refine ⟨next,?_⟩
  simp only [TableBuffer.Blanket.fresh,call,bind_ok,uncurry]
  cases decision with
  | Err reason =>
    obtain ⟨rfl,denied⟩ := post
    refine .inr ⟨?_,count.val * stride.val,by simpa using denied []⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok u =>
    exact .inl ⟨by simp [core.result.Result.Insts.CoreOpsTry.branch],post.1,post.2.1⟩

end Lemma.Link.PlanRoom
