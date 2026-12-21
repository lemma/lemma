module
public import Proofs.Plan.OccChildren
public import Proofs.Plan.ScopeFits

/-! Evidence fits exactly when every occurrence has the right number of operands.
A mismatch at a parent is visible even though the walk only enters paired children. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

theorem children_fit (e : Expr) (b : Bool) (x : Ann) :
    (∀ q ∈ x.parts.zip e.parts, Ann.Fits q.1 q.2) ↔
      ∀ o ∈ kidsOf b x e, Ann.Fits o.2.2 o.1 := by
  by_cases plain : e.bodyOp? = none ∨ x.parts.length ≠ 2
  · rw [kidsOf_plain plain,← List.zip_swap e.parts x.parts,List.forall_mem_map,List.forall_mem_map]
    rfl
  push Not at plain
  obtain ⟨⟨l,body⟩,hp⟩ := Option.ne_none_iff_exists'.mp plain.1
  obtain ⟨al,ab,he⟩ := List.length_eq_two.mp plain.2
  simp [kidsOf_body hp he,Expr.parts_of_bodyOp hp,he]

theorem fits_occurrences (fuel : Nat) (e : Expr) (b : Bool) (x : Ann)
    (room : SizeOf.sizeOf e < fuel) :
    Ann.Fits x e ↔ ∀ o ∈ occB b x e, o.2.2.parts.length = o.1.parts.length := by
  induction fuel generalizing e b x with
  | zero => omega
  | succ n ih =>
    rw [scopeA_fits_iff,children_fit e b,occB_unfold,List.forall_mem_cons]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro fits o member
      obtain ⟨k,hk,hit⟩ := List.mem_flatMap.mp member
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hk
      have child := Expr.children_size hc
      exact (ih c.1 c.2.2 c.2.1 (by omega)).mp
        (fits _ (List.mem_map.mpr ⟨c,hc,rfl⟩)) o hit
    · intro all k hk
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hk
      have child := Expr.children_size hc
      apply (ih c.1 c.2.2 c.2.1 (by omega)).mpr
      exact fun o hit => all o (List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,hit⟩)

end Lemma.Link
