module
public import Proofs.RankFamA3

/-! `RankFam` for the leaves other than a list literal: literals, `self` and `violate`. A list
literal cannot be proven: see `rankFam_leaf_list_false`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

open RankA

/-- The leaves that are no list literal. -/
def Fam.leafNoList : Expr → Prop
  | .boolean _ => True
  | .number _ => True
  | .text _ => True
  | .self => True
  | .violate .. => True
  | _ => False

theorem rankFam_leafNoList : RankFam Fam.leafNoList := by
  intro c A L M Φ e rs o hS hF hπ hM hlow hstep
  have hn : e.bodyOp? = none := by cases e <;> simp_all [Fam.leafNoList, Expr.bodyOp?]
  have hg : ¬ e.IsGiven := by cases e <;> simp_all [Fam.leafNoList, Expr.IsGiven]
  have hns : ∀ m u, e ≠ .sizeOf m u := by
    intro m u h
    subst h
    exact hF
  cases hstep with
  | boolean => exact ⟨by simp, rankV_empty fun v hv => by cases hv; exact .bool⟩
  | number => exact ⟨by simp, rankV_empty fun v hv => by cases hv; exact .num⟩
  | text => exact ⟨by simp, rankV_empty fun v hv => by cases hv; exact .text⟩
  | self =>
    refine ⟨by simp, ?_⟩
    intro v hv
    cases hv
    obtain ⟨S, hcl, -, hsz⟩ := exists_closed_size hπ.2.2.2
    exact ⟨S, hcl, .inst hsz (frameRk_instReq hπ.2.2.2)⟩
  | @violate Φ g es ty os o' h ho =>
    refine ⟨?_, ?_⟩
    · refine parts_framedR hS hπ hn hg hns hM (.violate h ho) ?_
      intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact ⟨x, by simpa [Expr.parts] using hx, rfl⟩
    · obtain ⟨S, h', rfl⟩ := strict_raise_violation ho
      exact rankV_violation
  | _ => exact hF.elim

end Lemma.Ir
