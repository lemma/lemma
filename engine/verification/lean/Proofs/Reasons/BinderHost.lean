module
public import Proofs.Plan.BinderScope
public import Proofs.Reasons.ScopeEvents

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link.CopyTrace

open plan.premises SC

variable {M T : Type} {host : eval.storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {stride : Usize}

def checked (machine : Machine) (active : M → List Event → Prop) : CopyTrace M where
  live s xs := active s xs ∧ Passed machine xs
  failed := WriteStop machine
  append h := WriteStop.append h

theorem checked_fresh (physical : FreshHost T host m live stride)
    (width : m.bits = Usize.numBits) :
    (checked m live).Fresh (TableBuffer.Blanket T host) stride.val := by
  rintro state prior ⟨here,passed⟩ count
  obtain ⟨⟨decision,next,row⟩,call,rfl,post⟩ := spec_imp_exists
    (fresh_reserve_checked physical count here passed width)
  refine ⟨next,?_⟩
  simp only [TableBuffer.Blanket.fresh,call,bind_ok,uncurry]
  cases decision with
  | Ok => exact .inl ⟨by simp [core.result.Result.Insts.CoreOpsTry.branch],post.1,post.2.1⟩
  | Err reason =>
    obtain ⟨kind,fail⟩ := post
    refine .inr ⟨reason,by simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from],count.val * stride.val,?_⟩
    rcases kind with rfl | rfl
    · exact .inl ⟨rfl,by simpa [stopAt] using fail []⟩
    · exact .inr ⟨rfl,by simpa [stopAt] using fail []⟩

end Lemma.Link.CopyTrace

namespace Lemma.Link

open ir.syntax

structure BinderHost {M : Type} (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (s : BinderLayout) : Prop where
  ids : ∃ stride : Usize, stride.val = s.sizes.word ∧ FreshHost Usize host m live stride
  dimensions : ∃ stride : Usize, stride.val = s.sizes.dimension ∧
    FreshHost (Usize × I64) host m live stride
  keys : ∃ stride : Usize, stride.val = s.sizes.key ∧ FreshHost KeyPart host m live stride
  binders : ∃ stride : Usize, stride.val = s.sizes.binder ∧ FreshHost Ty host m live stride

open CopyTrace in
theorem BinderHost.child {M : Type} {host : eval.storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {s : BinderLayout} {state : M} {prior : List Event}
    (physical : BinderHost host m live s) (width : m.bits = Usize.numBits)
    (here : live state prior) (passed : Passed m prior)
    (source : plan.typing.Scope) (head : Option Ty) (target : alloc.vec.Vec Ty)
    (contents : target.val = head.toList ++ source.binders.val) :
    (checked m live).Returns (prior ++ s.sizes.scope source.binders.val head)
      (plan.reports.ReportBuffer.Blanket.child_scope host state source head) ⟨source.definition,target⟩ := by
  obtain ⟨_,i,ids⟩ := physical.ids
  obtain ⟨_,d,dimensions⟩ := physical.dimensions
  obtain ⟨_,k,keys⟩ := physical.keys
  obtain ⟨_,b,binders⟩ := physical.binders
  unfold plan.reports.ReportBuffer.Blanket.child_scope
  exact scope (c := checked m live) (state := state) (prior := prior) (s := s.sizes) (by rw [← d]; exact checked_fresh dimensions width)
    (by rw [← i]; exact checked_fresh ids width) (by rw [← k]; exact checked_fresh keys width)
    (by rw [← b]; exact checked_fresh binders width) ⟨here,passed⟩ source head target contents

end Lemma.Link
