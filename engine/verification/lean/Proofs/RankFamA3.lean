module
public import Proofs.RankFamA2
public import Proofs.TypeSound.Main5

/-! Rank preservation for the primitives, and for the leaves other than a list literal. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace RankA

/-- The places that a step reads are framed, for a framed place that is no size. -/
theorem framedG_reads {c : Ctx} {A : Annotations} {M : Memo} {Φ : Frame} {e : Expr}
    {rs : List Place} {o : Outcome} (hS : StructuralSetup c A) (hF : FramedGFor .structural c A ⟨Φ, e⟩)
    (hns : ∀ m u, e ≠ .sizeOf m u) (hM : MemoR c A M) (hstep : Step c M ⟨Φ, e⟩ rs o) :
    ∀ r ∈ rs, FramedGFor .structural c A r := by
  rcases hF with ⟨d, Γ, a, ns, hF', hocc, T, ht⟩ | ⟨m, u, j, hp, -⟩
  · have hmo : ∀ π o, M π = some o → OkO c A π o := fun π o h => (hM π o h).2.1
    exact stepFramed (L := ⟨0,0⟩) (framedFamiliesFor .structural) ⟨hS, hF', OkO.sound hmo, OkO.lit hmo⟩ hocc ht hstep
  · simp only [Place.mk.injEq] at hp
    exact absurd hp.2 (hns m u)

/-- A part of a place that has no body and is no `given`, in the same frame, is tied. -/
theorem tiedP_part {c : Ctx} {A : Annotations} (hS : StructuralSetup c A) {Φ : Frame}
    {e x : Expr} (hT : TiedP c A ⟨Φ, e⟩) (hx : x ∈ e.parts) (hn : e.bodyOp? = none)
    (hg : ¬ e.IsGiven) : TiedP c A ⟨Φ, x⟩ := by
  obtain ⟨r0, l0, d, Γ, ns, ops, a, hd, hocc, hm⟩ := hT
  obtain ⟨pa, ht, -⟩ := Ctx.tied_part hS.ranked hd hocc hx hn hg
    (hocc.part_not_sizeOf hS hx hn hg)
  exact ⟨_, _, ht⟩

/-- The places that a step reads, parts of the expression in the same frame, are framed and
ranked. -/
theorem parts_framedR {c : Ctx} {A : Annotations} {M : Memo} {Φ : Frame} {e : Expr}
    {rs : List Place} {o : Outcome} (hS : StructuralSetup c A) (hπ : FramedR c A ⟨Φ, e⟩)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (hns : ∀ m u, e ≠ .sizeOf m u)
    (hM : MemoR c A M) (hstep : Step c M ⟨Φ, e⟩ rs o)
    (hreads : ∀ r ∈ rs, ∃ x ∈ e.parts, r = ⟨Φ, x⟩) : ∀ r ∈ rs, FramedR c A r := by
  obtain ⟨hG, hT, -, hFr⟩ := hπ
  have hG' := framedG_reads hS hG hns hM hstep
  intro r hr
  obtain ⟨x, hx, rfl⟩ := hreads r hr
  exact ⟨hG' _ hr, tiedP_part hS hT hx hn hg, frameRk_tiedTy hFr x, hFr⟩

/-- A value of a primitive form is of an element type. -/
theorem prim_val_ofElem {c : Ctx} {A : Annotations} {M : Memo} {Φ : Frame}
    {e : Expr} {rs : List Place} {o : Outcome} (hS : StructuralSetup c A) (hG : FramedGFor .structural c A ⟨Φ, e⟩)
    (hM : MemoR c A M) (hF : Fam.prim e) (hstep : Step c M ⟨Φ, e⟩ rs o) :
    ∀ v, o = .val v → ∃ E, v.OfElem E := by
  rcases hG with ⟨d, Γ, a, ns, hFr, hocc, T, ht⟩ | ⟨m, u, j, hp, -⟩
  · have hmo : ∀ π o, M π = some o → OkO c A π o := fun π o h => (hM π o h).2.1
    obtain ⟨T', -, hP⟩ := Typed.principal ht
    have hout := (familiesFor .structural).prim c A ⟨0,0⟩ M Φ Γ ns d e a T' rs o hF
      ⟨hS, hFr, OkO.sound hmo, OkO.lit hmo⟩ hocc hP hstep
    intro v hv
    subst hv
    have hv' : ValTyFor .structural c.prog A Φ v T' a.length := hout
    cases e <;> simp only [Fam.prim] at hF
    · cases hP with
      | prim hl hts ho hw =>
        cases hv' with
        | scalar h => exact ⟨_, h⟩
        | inst _ _ => exact (opType_noInst ho).elim
        | row _ _ _ => exact (opType_noInst ho).elim
    · cases hP with
      | range hlo hhi => cases hv' with | scalar h => exact ⟨_, h⟩
    · cases hP
      rename_i r h'
      cases r <;> cases hv' with | scalar h => exact ⟨_, h⟩
    · cases hP
      rename_i r h'
      cases r <;> cases hv' with | scalar h => exact ⟨_, h⟩
    · cases hP with
      | member hx he => cases hv' with | scalar h => exact ⟨_, h⟩
  · simp only [Place.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hF.elim

end RankA

end Lemma.Ir
