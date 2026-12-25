module
public import Proofs.Query.ExclusionAt
public import Proofs.Query.WideExclusionRows

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks QueryRequired PatternWitness PatternWitness.Work PlanRoom

variable {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root : outcome.Place} {π g : Place}
  {M : Type} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {parent : Usize} {bound : Nat}
  {users : Rows} {v : Votes} {row : outcome.Entry}
  {put : plan.typing.Slot M Usize} {frame : cells.FrameBuffer M}
  {cut : Cut} {facts : Facts} {has : Place → Bool} {Φ : Frame}
  [DecidableEq Place]

abbrev early (facts : Facts) (g : Place) (b : Bool) (has : Place → Bool) (y : Place) :=
  !has y || facts.blocked g b y

omit [DecidableEq Place] in
theorem exclusion_edges (P : Program) (facts : Facts) (g : Place) (b : Bool)
    (has : Place → Bool) (y : Place) :
    (edges (facts.requires P g b has y)).Sublist
      (edges (gate P (early facts g b has) (facts.aligned g) b y).inputs) := by
  simp only [gate,early,Facts.requires]
  split
  · exact .refl _
  have any (xs : List Place) : edges (Gate.any xs).inputs = xs := by cases xs <;> rfl
  split
  · rename_i op args eq
    simp only [eq,Expr.strictParts,any]
    exact .refl _
  · rename_i l eq
    simp only [eq]
    cases P.definitions[y.frame.instance.definition]?.bind (·.member l) <;> exact .refl _
  · rename_i d test body ann eq
    simp only [eq,Gate.choice]
    split
    · exact List.nil_sublist _
    split
    · cases b <;> exact .cons _ (.refl _)
    · exact .cons _ (.cons _ (.refl _))
  · exact List.nil_sublist _

theorem exclusion_index (P : Program) (facts : Facts) (g : Place) (b : Bool)
    (has : Place → Bool) {xs : List Place} (nd : xs.Nodup) (i : Nat) (q : Place) :
    (indexAt (exclusionGate facts P g b has) xs i q).length ≤
      (indexAt (gate P (early facts g b has) (facts.aligned g) b) xs i q).length := by
  apply List.Subperm.length_le
  apply List.subperm_iff_count.mpr
  intro y
  simp only [indexAt,reverseIndex,register_count _ (xs.take i) nd.take]
  split
  · exact Nat.add_le_add_left (List.Sublist.count_le q (exclusion_edges P facts g b has y)) _
  · exact le_rfl

end Lemma.Ir.Execution.Conditions
