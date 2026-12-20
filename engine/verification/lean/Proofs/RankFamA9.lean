module
public import Proofs.RankFamA5

/-! `RankFam Fam.leaf`: the leaves of `rankFam_leafNoList` and the list literal. -/

@[expose] public section

namespace Lemma.Ir

open Classical

open RankA

theorem rankFam_leaf : RankFam Fam.leaf := by
  intro c A M Φ e rs o hS hF hπ hM hlow hstep
  by_cases hl : ∃ es ty, e = .list es ty
  · obtain ⟨es, ty, rfl⟩ := hl
    cases hstep
    refine ⟨by simp, ?_⟩
    intro v hv
    cases hv
    obtain ⟨S, hSΦ, hcl⟩ := hπ.2.2.2
    refine ⟨S, hcl, .list ?_⟩
    intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have hxp : x ∈ (Expr.list es ty).parts := hx
    have hn : (Expr.list es ty).bodyOp? = none := by simp [Expr.bodyOp?]
    have hg : ¬ (Expr.list es ty).IsGiven := by simp [Expr.IsGiven]
    exact .pending ⟨tiedP_part hS hπ.2.1 hxp hn hg, Lemma.Ir.FrameRk.tiedTy hπ.2.2.2 x, hSΦ⟩
      (Ctx.lower_part' hS hxp hn hg hπ.2.1 (by simp [Place.Term]))
  · refine rankFam_leafNoList c A M Φ e rs o hS ?_ hπ hM hlow hstep
    cases e <;> simp_all [Fam.leaf, Fam.leafNoList]

end Lemma.Ir
