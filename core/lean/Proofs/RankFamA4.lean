module
public import Proofs.RankFamA3

/-! `RankFam Fam.prim`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

open RankA

theorem rankFam_prim : RankFam Fam.prim := by
  intro c A L M Φ e rs o hS hF hπ hM hlow hstep
  have hn : e.bodyOp? = none := by cases e <;> simp_all [Fam.prim, Expr.bodyOp?]
  have hg : ¬ e.IsGiven := by cases e <;> simp_all [Fam.prim, Expr.IsGiven]
  have hns : ∀ m u, e ≠ .sizeOf m u := by
    intro m u h
    subst h
    exact hF
  have hreads : ∀ r ∈ rs, ∃ x ∈ e.parts, r = ⟨Φ, x⟩ := by
    cases hstep <;> first | exact hF.elim | (intro r hr; simp only [Expr.parts, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; aesop)
  refine ⟨parts_framedR hS hπ hn hg hns hM hstep hreads, ?_⟩
  intro v hv
  obtain ⟨E, hE⟩ := prim_val_ofElem hS hπ.1 hM hF hstep v hv
  exact ⟨fun _ => False, fun _ h => h.elim, valRk_ofElem v E hE⟩

end Lemma.Ir
