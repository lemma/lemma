module
public import Proofs.ExecutionWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link

open plan.occurrences

abbrev directRoots := Direct.Insts.Lemma_irPlanOccurrencesRootBuffer

theorem direct_write (cells : alloc.vec.Vec Occurrence) (value : Occurrence)
    (room : cells.val.length < Usize.max) :
    ∃ v, Direct.Insts.Lemma_irPlanOccurrencesRootBuffer.write () cells value = ok (.Ok (),(),v) ∧ v.val = cells.val ++ [value] := by
  obtain ⟨v,push,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec cells value room)
  exact ⟨v,by simp [Direct.Insts.Lemma_irPlanOccurrencesRootBuffer.write,push,bind_ok],eq⟩

theorem checked_write {M : Type} {host : eval.storage.Storage M} {m : Machine} {state : M}
    {prior : List Event} {live : M → List Event → Prop} {stride : Usize} {g : Growth}
    {cells : alloc.vec.Vec Occurrence} {value : Occurrence}
    (physical : g.At host m live stride state prior cells)
    (here : live state prior) (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (small : cells.val.length < Usize.max)
    (fits : (cells.val.length + 1) * stride.val < 2 ^ (m.bits - 1)) :
    let history := prior ++ g.push stride.val cells.val.length
    ∃ next, (∃ v, Direct.Insts.Lemma_irPlanOccurrencesRootBuffer.write () cells value = ok (.Ok (),(),v) ∧
        RootBuffer.Blanket.write host state cells value = ok (.Ok (),next,v) ∧
        live next history ∧ Passed m history) ∨
      (RootBuffer.Blanket.write host state cells value = ok (.Err .Refused,next,cells) ∧
        ∀ rest, ResourceFailureAt m (history ++ rest)
          (.refused ((cells.val.length + 1) * stride.val))) := by
  obtain ⟨⟨out,next,v⟩,call,post⟩ := spec_imp_exists
    (Growth.append physical value here passed width small fits)
  refine ⟨next,?_⟩
  simp only [RootBuffer.Blanket.write,call,bind_ok,uncurry]
  cases out with
  | Err reason =>
    obtain ⟨rfl,rfl,fail⟩ := post
    right
    refine ⟨?_,fail⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok k =>
    obtain ⟨_,push,alive,success,_⟩ := post
    left
    exact ⟨v,by simp [Direct.Insts.Lemma_irPlanOccurrencesRootBuffer.write,push,bind_ok],
      by simp [core.result.Result.Insts.CoreOpsTry.branch,bind_ok],alive,success⟩

end Lemma.Link
