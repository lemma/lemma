module
public import Specification.Link.Plan
public import Proofs.Plan.LengthsLongBase
public import Proofs.Plan.Pl2Occ
public import Proofs.Plan.BoundWithin

/-! The Lean side of the worklist of `Lengths::long`: what processing an item does to the lists. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- The evidence of an item. -/
abbrev LItem.ann (li : LItem) : Ann := li.2.2.2.2

/-- The expression of an item. -/
abbrev LItem.expr (li : LItem) : Expr := li.2.2.2.1

theorem children_ann (F : Nat) (b : Bool) (bl : List Nat) (e : Expr) (x : Ann)
    (h : x.parts.length = e.parts.length) :
    (childrenOf F b bl e x).map LItem.ann = x.parts := by
  unfold childrenOf LItem.ann
  simp only [List.map_map]
  have : (e.parts.zip x.parts).length = x.parts.length := by simp [h]
  have h2 : ((e.parts.zip x.parts).zipIdx).map (fun p => p.1.2) = x.parts := by
    have : ((e.parts.zip x.parts).zipIdx).map (fun p => p.1) = e.parts.zip x.parts := by
      simp
    have h3 := congrArg (List.map Prod.snd) this
    simp only [List.map_map] at h3
    rw [show (fun p : (Expr × Ann) × Nat => p.1.2) = Prod.snd ∘ (fun p => p.1) from rfl,
      ← List.map_map, this]
    simp [List.map_snd_zip, h]
  simpa [Function.comp_def] using h2

theorem children_mem_expr (F : Nat) (b : Bool) (bl : List Nat) (e : Expr) (x : Ann)
    (c : LItem) (hc : c ∈ childrenOf F b bl e x) : c.expr ∈ e.parts := by
  unfold childrenOf at hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  have := List.of_mem_zip (List.fst_mem_of_mem_zipIdx hp)
  exact this.1

theorem children_mem_ann (F : Nat) (b : Bool) (bl : List Nat) (e : Expr) (x : Ann)
    (c : LItem) (hc : c ∈ childrenOf F b bl e x) : c.ann ∈ x.parts := by
  unfold childrenOf at hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  have := List.of_mem_zip (List.fst_mem_of_mem_zipIdx hp)
  exact this.2

theorem children_bl_length (F : Nat) (b : Bool) (bl : List Nat) (e : Expr) (x : Ann)
    (c : LItem) (hc : c ∈ childrenOf F b bl e x) : c.2.2.1.length ≤ bl.length + 1 := by
  unfold childrenOf at hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  simp only [Expr.ctxAt]
  split <;> simp

theorem annSize_child {c x : Ann} (h : c ∈ x.parts) : annSize c + 1 ≤ annSize x := by
  rw [annSize_eq x]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := annSize) h)
  omega

theorem annSizes_ann_eq (T : List LItem) :
    annSizes (T.map LItem.ann) = (T.map fun li => annSize li.ann).sum := by
  rw [annSizes_eq, List.map_map]; rfl

/-- Processing the item `nx` of the walk: the lists of the walk. -/
theorem long_step_lists (T : List LItem) (nx : Nat) (li : LItem) (hli : T[nx]? = some li)
    (hlen : li.ann.parts.length = li.expr.parts.length) :
    let cs := childrenOf li.1 li.2.1 li.2.2.1 li.expr li.ann
    (T ++ cs).take (nx + 1) = T.take nx ++ [li] ∧
      (T ++ cs).drop (nx + 1) = T.drop (nx + 1) ++ cs ∧
      (nx + 1) + annSizes (((T ++ cs).drop (nx + 1)).map LItem.ann) =
        nx + annSizes ((T.drop nx).map LItem.ann) := by
  intro cs
  have hnx : nx < T.length := (List.getElem?_eq_some_iff.mp hli).1
  have hget : T[nx] = li := (List.getElem?_eq_some_iff.mp hli).2
  have h1 : (T ++ cs).take (nx + 1) = T.take nx ++ [li] := by
    rw [List.take_append_of_le_length (by omega), List.take_add_one, hli]; rfl
  have h2 : (T ++ cs).drop (nx + 1) = T.drop (nx + 1) ++ cs :=
    List.drop_append_of_le_length (by omega)
  refine ⟨h1, h2, ?_⟩
  rw [h2, List.map_append, annSizes_append, children_ann _ _ _ _ _ hlen,
    List.drop_eq_getElem_cons hnx, hget]
  simp only [List.map_cons, annSizes]
  have := annSize_eq li.ann
  rw [← annSizes_eq] at this
  omega

theorem drop_eq_cons {α : Type} (T : List α) (nx : Nat) (li : α) (hli : T[nx]? = some li) :
    T.drop nx = li :: T.drop (nx + 1) := by
  have hnx : nx < T.length := (List.getElem?_eq_some_iff.mp hli).1
  have hget : T[nx] = li := (List.getElem?_eq_some_iff.mp hli).2
  rw [List.drop_eq_getElem_cons hnx, hget]

/-- The walk is bounded: the items left are shorter than the evidence that is left. -/
theorem long_drop_bound (T : List LItem) (nx : Nat) (li : LItem) (hli : T[nx]? = some li)
    (hlen : li.ann.parts.length = li.expr.parts.length) :
    (T.drop nx).length + li.expr.parts.length ≤ annSizes ((T.drop nx).map LItem.ann) := by
  rw [drop_eq_cons T nx li hli]
  simp only [List.map_cons, List.length_cons, annSizes]
  have h1 := annSizes_ge_length ((T.drop (nx + 1)).map LItem.ann)
  have h2 := annSizes_ge_length li.ann.parts
  simp only [List.length_map] at h1
  have h3 := annSize_eq li.ann
  rw [← annSizes_eq] at h3
  omega

end Lemma.Link
