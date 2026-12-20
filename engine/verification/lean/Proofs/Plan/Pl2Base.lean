module
public import Specification.Link.Plan
public import Proofs.Math.Basic
public import Proofs.Common
public import Proofs.CommonRust

/-! Facts about indexing and sums that the proofs of the planner use. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

theorem vec_idx {T : Type} {v : alloc.vec.Vec T} (i : Usize) {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_usize v i = ok x := by
  simp [alloc.vec.Vec.index_usize, h]

theorem vec_idx_mut {T : Type} {v : alloc.vec.Vec T} (i : Usize) {x : T}
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_mut_usize v i = ok (x, v.set i) := by
  simp [alloc.vec.Vec.index_mut_usize, vec_idx i h]

theorem vec_len_lt {T : Type} (v : alloc.vec.Vec T) (j : Usize) :
    (j < alloc.vec.Vec.len v) ↔ j.val < v.val.length := by
  have := alloc.vec.Vec.len_val v
  constructor <;> intro h <;> scalar_tac

theorem zipIdx_map_range {α β : Type} (defs : List α) (G : α → Nat → β) (z : β) :
    (defs.zipIdx).map (fun p => G p.1 p.2) =
      (List.range defs.length).map (fun q => (defs[q]?).elim z (fun D => G D q)) := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < defs.length <;> simp [h]

end Lemma.Link
