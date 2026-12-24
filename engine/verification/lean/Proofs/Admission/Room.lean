module
public import Proofs.Plan.RoomItems
public import Proofs.Heap.Bind

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link.Admission
open PlanRoom

/-- Getting past the initial count entails that each earlier call returned
a count, independently of whether a member has a well-formed type. -/
private theorem observed_max {p : ir.program.Program} {a : ir.annotations.Annotations} {n : Usize}
    (checked : plan.room.count_items p a = ok (.Ok n)) :
    ∃ k w, plan.room.largest_member (alloc.vec.Vec.deref p.definitions) = ok (k,w) := by
  unfold plan.room.count_items at checked
  iterate 5
    obtain ⟨r, _, rest⟩ := (HeapSpec.bind_eq_ok ..).mp checked
    clear checked
    cases r
    case Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, ok.injEq] at rest
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at rest
    have checked := rest
  obtain ⟨⟨k,w⟩,call,_⟩ := (HeapSpec.bind_eq_ok ..).mp checked
  exact ⟨k,w,call⟩

theorem raw_bounds_with_measures {p : ir.program.Program} {a : ir.annotations.Annotations} {n : Usize}
    (checked : plan.room.count_items p a = ok (.Ok n)) :
    p.measures.val.length ≤ measuresRoom ∧
    4 * p.exprs.nodes.val.length ≤ Usize.max ∧
    ∃ k w, plan.room.largest_member (alloc.vec.Vec.deref p.definitions) = ok (k,w) ∧
      2 * k.val ≤ stepRoom ∧ NodesBelow p.exprs.nodes.val (stepRoom / 2) := by
  obtain ⟨k,w,hk⟩ := observed_max checked
  obtain ⟨b,hb,mb⟩ := spec_imp_exists (largest_expression_spec (alloc.vec.Vec.deref p.exprs.nodes))
  obtain ⟨c,hc,mc⟩ := spec_imp_exists (larger_spec k b)
  have spec := raw_items_spec a hk hb hc
  rw [checked, spec_ok, Counted] at spec
  have bound := spec.1 ▸ spec.2
  simp only [items, mc] at bound
  rw [deref_val] at mb
  refine ⟨by omega, ?_, k,w,hk, by omega, (mb _).mp (by omega)⟩
  omega

theorem raw_bounds {p : ir.program.Program} {a : ir.annotations.Annotations} {n : Usize}
    (checked : plan.room.count_items p a = ok (.Ok n)) :
    4 * p.exprs.nodes.val.length ≤ Usize.max ∧
    ∃ k w, plan.room.largest_member (alloc.vec.Vec.deref p.definitions) = ok (k,w) ∧
      2 * k.val ≤ stepRoom ∧ NodesBelow p.exprs.nodes.val (stepRoom / 2) := by
  exact (raw_bounds_with_measures checked).2

end Lemma.Link.Admission
