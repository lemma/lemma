module
public import Proofs.Plan.TypesSame3
public import Proofs.Plan.BinderKeys
import all Aeneas.Std.Core.Core
public import Aeneas.Std.Primitives
public import Proofs.Plan.MeasuresBuiltin
public import Proofs.CommonRust
public import Proofs.Plan.OccParts

/-! The clones of `engine/src/core/plan/types.rs` return their argument
(`TypesCloneElem`, `TypesCloneTy`, `TypesCloneKeyParts`), and `single`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem Tt_to_vec {α : Type} (inst : core.clone.Clone α) (h : ∀ x, inst.clone x = ok x)
    (v : alloc.vec.Vec α) :
    alloc.slice.Slice.to_vec inst (alloc.vec.Vec.deref v) = ok v := by
  have := alloc.slice.Slice.to_vec_spec inst (alloc.vec.Vec.deref v) (fun x _ => h x)
  obtain ⟨r, hr, hs⟩ := Lemma.Proofs.spec_imp_exists this
  rw [hr]
  congr 1
  apply alloc.vec.Vec.ext
  have := congrArg Slice.val hs
  simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using this.symm

/-- The direct interpreter has no physical layout. Use one unit per element. -/
def BinderStorage.elements : BinderStorage := ⟨1,1,1,1⟩

open CopyTrace in
theorem Tt_clone_meas (m : ir.syntax.Meas) : plan.types.clone_meas m = ok m := by
  have call := direct_ok (measure (s := BinderStorage.elements) (prior := []) (state := ())
    (direct_fresh _ _) trivial m)
  simp [plan.types.clone_meas,call,plan.types.copied,uncurry]

theorem Tt_eq_of_spec {α : Type} {r : Result α} {a : α} (h : r ⦃ y => y = a ⦄) : r = ok a := by
  obtain ⟨x, hx, rfl⟩ := Lemma.Proofs.spec_imp_exists h
  exact hx

open CopyTrace in
theorem TypesCloneKeyParts_proof : TypesCloneKeyParts := by
  intro ps
  have call := direct_ok (keys (s := BinderStorage.elements) (prior := []) (state := ())
    (direct_fresh _ _) (direct_fresh _ _) trivial ps)
  simp [plan.types.clone_key_parts,call,plan.types.copied,uncurry]

open CopyTrace in
theorem TypesCloneElem_proof : TypesCloneElem := by
  intro e
  have call := direct_ok (element (s := BinderStorage.elements) (prior := []) (state := ())
    (direct_fresh _ _) (direct_fresh _ _) trivial e)
  simp [plan.types.clone_elem,call,plan.types.copied,uncurry]

open CopyTrace in
theorem TypesCloneTy_proof : TypesCloneTy := by
  intro t
  have call := direct_ok (typeCopy (s := BinderStorage.elements) (prior := []) (state := ())
    (direct_fresh _ _) (direct_fresh _ _) (direct_fresh _ _) trivial t)
  simp [plan.types.clone_ty,call,plan.types.copied,uncurry]

theorem TypesSingle_proof : TypesSingle := by
  intro d n hd
  have h := extend_usize_spec (alloc.vec.Vec.new Usize) (Array.make 1#usize [d] (by simp)).to_slice
    (by simp; scalar_tac)
  obtain ⟨v, hv, hp⟩ := Lemma.Proofs.spec_imp_exists h
  have h1 : plan.types.single d = .ok v := by
    unfold plan.types.single
    simpa [lift] using hv
  have h2 : v.val = [d] := by simpa using hp
  refine ⟨v, h1, ?_, ?_, ?_⟩
  · simp [ids, h2]
  · intro x hx; simp [ids, h2] at hx; rw [hx, hd.1]; exact hd.2
  · simp [ids, h2, hd.1]

end Lemma.Link
