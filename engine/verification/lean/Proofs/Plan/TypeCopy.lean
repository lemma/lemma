module
public import Proofs.Plan.TypesClone
public import Proofs.Reasons.BinderHost
public import Proofs.Plan.MeasuresDimLoops

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir.Execution Lemma.Proofs

namespace Lemma.Link

open plan.premises plan.types ir.syntax

namespace CopyTrace

variable {M : Type} {c : CopyTrace M} {prior : List Event} {state : M}
    {s : BinderStorage} {ds : TableBuffer M (Usize × I64)} {ids : TableBuffer M Usize}
    {ks : TableBuffer M KeyPart}

open plan.occurrences.Direct.Insts in
theorem instance_direct (v : alloc.vec.Vec Usize) :
    copy_slice core.marker.CopyUsize (Lemma_irPlanPremisesTableBuffer Usize) v.deref () =
      ok (.Ok v,()) :=
  direct_ok (slice core.marker.CopyUsize (prior := []) (state := ())
    (direct_fresh _ 1) trivial v)

open plan.occurrences.Direct.Insts in
theorem singleton_direct {f : Usize} {v : alloc.vec.Vec Usize}
    (call : plan.types.single f = ok v) :
    copy_slice core.marker.CopyUsize (Lemma_irPlanPremisesTableBuffer Usize)
      (Array.to_slice (Array.make 1#usize [f])) () = ok (.Ok v,()) := by
  obtain ⟨w,hw,contents⟩ := spec_imp_exists (Meas.single_spec f)
  rw [call] at hw
  cases ok_injective hw
  have eq : Array.to_slice (Array.make 1#usize [f]) = v.deref := by
    apply Slice.ext
    simp [Array.to_slice,contents]
  rw [eq]
  exact instance_direct v

theorem inferred (dim : c.Fresh ds s.dimension) (words : c.Fresh ids s.word)
    (parts : c.Fresh ks s.key) (here : c.live state prior) (value : Option Ty) :
    c.Returns (prior ++ s.cached value) (try_inferred ids ds ks value state) value := by
  cases value with
  | none => simpa [BinderStorage.cached,try_inferred] using done (none : Option Ty) here
  | some t =>
    simp only [BinderStorage.cached,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    apply (typeCopy dim words parts here t).map
    · intro next call
      simp [try_inferred,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro next reason call
      simp [try_inferred,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

theorem inferred_direct (value : Option Ty) :
    try_inferred (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer Usize)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer (Usize × I64))
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer KeyPart)
      value () = ok (.Ok value,()) :=
  direct_ok (inferred (s := BinderStorage.elements) (prior := []) (state := ())
    (direct_fresh _ _) (direct_fresh _ _) (direct_fresh _ _) trivial value)

theorem cached (dim : c.Fresh ds s.dimension) (words : c.Fresh ids s.word)
    (parts : c.Fresh ks s.key) (here : c.live state prior) (value : Option Ty) :
    c.Returns (prior ++ s.cached value) (try_cloned_ty ids ds ks value state) value := by
  have copy := inferred dim words parts here value
  cases value <;> exact copy

theorem cached_direct (value : Option Ty) :
    try_cloned_ty (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer Usize)
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer (Usize × I64))
      (plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer KeyPart)
      value () = ok (.Ok value,()) :=
  direct_ok (cached (s := BinderStorage.elements) (prior := []) (state := ())
    (direct_fresh _ _) (direct_fresh _ _) (direct_fresh _ _) trivial value)

end CopyTrace

open plan.occurrences.Direct.Insts in
theorem direct_measure (e : ir.syntax.Meas) :
    plan.types.try_meas (Lemma_irPlanPremisesTableBuffer (Usize × I64)) e () = ok (.Ok e,()) :=
  CopyTrace.direct_ok (CopyTrace.measure (s := BinderStorage.elements) (state := ()) (prior := [])
    (CopyTrace.direct_fresh _ _) trivial e)

open plan.occurrences.Direct.Insts in
theorem direct_element (e : ir.syntax.Elem) :
    plan.types.try_elem (Lemma_irPlanPremisesTableBuffer Usize)
      (Lemma_irPlanPremisesTableBuffer (Usize × I64)) e () = ok (.Ok e,()) :=
  CopyTrace.direct_ok (CopyTrace.element (s := BinderStorage.elements) (state := ()) (prior := [])
    (CopyTrace.direct_fresh _ _) (CopyTrace.direct_fresh _ _) trivial e)

open CopyTrace in
theorem BinderHost.cached {M : Type} {host : eval.storage.Storage M} {m : Machine}
    {live : M → List Event → Prop} {s : BinderLayout} {state : M} {prior : List Event}
    (physical : BinderHost host m live s) (width : m.bits = Usize.numBits)
    (here : live state prior) (passed : Passed m prior) (value : Option Ty) :
    (checked m live).Returns (prior ++ s.sizes.cached value)
      (try_cloned_ty (TableBuffer.Blanket Usize host) (TableBuffer.Blanket (Usize × I64) host)
        (TableBuffer.Blanket KeyPart host) value state) value := by
  obtain ⟨_,i,ids⟩ := physical.ids
  obtain ⟨_,d,dimensions⟩ := physical.dimensions
  obtain ⟨_,k,keys⟩ := physical.keys
  exact CopyTrace.cached (c := checked m live) (state := state) (prior := prior) (s := s.sizes)
    (by rw [← d]; exact checked_fresh dimensions width)
    (by rw [← i]; exact checked_fresh ids width)
    (by rw [← k]; exact checked_fresh keys width) ⟨here,passed⟩ value

end Lemma.Link
