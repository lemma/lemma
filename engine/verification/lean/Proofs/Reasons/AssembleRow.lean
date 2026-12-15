module
public import Specification.Link.Plan
public import Proofs.Reasons.AssembleHolds
public import Proofs.Plan.ReportsSizes
public import Proofs.Plan.ReportsUnitRank
public import Proofs.Plan.OccAnn
public import Proofs.Plan.ReportsTyped

/-! `plan::holds_row`: the premises of one kind at the size of one unit of a table. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- The premise of a kind at the size of a unit that `Spot.Holds` quantifies over. -/
def RowHolds (P : Program) (A : Annotations) (L : Limits) (dl ml ul : Nat) (T : Table)
    (R : UnitRow) : Rejection → Prop
  | .scope => P.ScopeOk A dl R.size (A.size dl ml ul)
  | .ranking => Ranked P A ⟨dl, []⟩ [] R.size (A.size dl ml ul) ∧
      (A.size dl ml ul).rank < A.unitRank dl ml ul
  | .typing => P.SizeOk A dl T R
  | .lengths => Long P A L.rows dl (P.framesOf A L.rows dl) false [] R.size (A.size dl ml ul)
  | .size => True
  | .steps => True

theorem holds_size_iff (P : Program) (A : Annotations) (L : Limits) (dl ml ul : Nat)
    (k : Rejection) :
    Spot.Holds P A L k (Spot.size dl ml ul) ↔
      ∀ D T R, P.definitions[dl]? = some D → T ∈ D.tables → T.measure = ml → R ∈ T.rows →
        R.name = ul → RowHolds P A L dl ml ul T R k := by
  cases k <;> simp only [Spot.Holds, RowHolds] <;> simp

/-- The body of `holds_row`, with the tuple taken apart. -/
theorem holds_row_eq (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (sealed : Slice Bool) (lens : plan.lengths.Lengths) (Fv : U128) (d m u t r : Usize)
    (k : plan.reports.Rejection) :
    plan.holds_row rp ra sealed lens Fv (d, m, u, t, r) k = (do
      let a ← plan.size_ann ra d m u
      let d1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ir.program.Definition) rp.definitions d
      let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ir.program.Table) d1.tables t
      let ur ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ir.program.UnitRow) t1.rows r
      match k with
      | plan.reports.Rejection.Scope =>
        let occs ← plan.occurrences.occurrences rp ra 0#u128 ur.size a
        plan.scope.scope_ok rp ra sealed d ur.size a (alloc.vec.Vec.deref occs)
      | plan.reports.Rejection.Ranking =>
        let b ← plan.ranking.ranked rp ra d ur.size a
        if b then
          let i ← plan.ann_rank ra a
          let i1 ← plan.unit_rank ra d m u
          ok (decide (i < i1))
        else ok false
      | plan.reports.Rejection.Typing => plan.premises.size_ok rp ra d t r
      | plan.reports.Rejection.Lengths => plan.lengths.Lengths.long lens d Fv ur.size a
      | plan.reports.Rejection.Size => ok true
      | plan.reports.Rejection.Steps => ok true) := rfl

theorem holds_row_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {L : Limits} {rl : plan.reports.Limits} {sh : plan.Shared}
    (E : Env rp ra P A L rl sh) (sealed : Slice Bool) (hSe : SealedRep sealed.val P A)
    (lens : plan.lengths.Lengths) (hlens : LengthsRep lens rp ra P A L.rows)
    (Fv : U128) (d m u t r : Usize) (dl ml ul : Nat) (D : Definition) (T : Table) (R : UnitRow)
    (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul) (hD : P.definitions[dl]? = some D)
    (hT : D.tables[t.val]? = some T) (hR : T.rows[r.val]? = some R)
    (hTm : T.measure = ml) (hRu : R.name = ul) (hFv : Fv.val = Nat.min (P.framesOf A L.rows dl) planCap)
    (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → RowHolds P A L dl ml ul T R k') :
    ∃ b, plan.holds_row rp ra sealed lens Fv (d, m, u, t, r) k = ok b ∧
      (b = true ↔ RowHolds P A L dl ml ul T R (rejectionIr k)) := by
  have hin := E.hin
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep⟩ := hin
  have hTmem : T ∈ D.tables := List.mem_of_getElem? hT
  have hRmem : R ∈ T.rows := List.mem_of_getElem? hR
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hprog hd hD
  obtain ⟨rt, hrt, htrep⟩ := PremTable_of_rep hdr hT
  obtain ⟨rr, hrr, hrrep⟩ := PremRow_of_rep htrep hR
  have hm' : NatRep m T.measure := by rw [hTm]; exact hm
  have hu' : NatRep u R.name := by rw [hRu]; exact hu
  obtain ⟨a, hae, ha⟩ := Lemma.Proofs.spec_imp_exists
    (PremSizeAnn_rep hann d m u dl D T R hd hD hTmem hRmem hm' hu')
  rw [hTm, hRu] at ha
  have hhas : P.HasExpr R.size :=
    ⟨D, List.mem_of_getElem? hD, Or.inr ⟨T, hTmem, R, hRmem, Or.inl Relation.ReflTransGen.refl⟩⟩
  have hdlt : dl < P.definitions.length := (List.getElem?_eq_some_iff.mp hD).1
  rw [holds_row_eq]
  rw [hae]
  simp only [bind_ok, alloc.vec.Vec.index_slice_index]
  rw [vec_idx d hrd]
  simp only [bind_ok]
  rw [vec_idx t hrt]
  simp only [bind_ok]
  rw [vec_idx r hrr]
  simp only [bind_ok]
  have hex : ExprRep rp.exprs.nodes.val rr.size.val R.size := hrrep.2
  cases k with
  | Scope =>
    simp only [rejectionIr, RowHolds]
    obtain ⟨v, hv, hvr⟩ := E.hy.occ rp ra P A 0#u128 rr.size a 0 R.size (A.size dl ml ul)
      E.hin hhas rfl hex ha
    rw [hv]
    simp only [bind_ok]
    exact E.hy.scopeOk rp ra P A sealed d rr.size a (alloc.vec.Vec.deref v) dl R.size
      (A.size dl ml ul) E.hin hSe hhas hd hdlt hex ha (by simpa using hvr)
  | Ranking =>
    simp only [rejectionIr, RowHolds]
    have hsc := hprev Rejection.scope ⟨0, 1, rfl, rfl, by omega⟩
    simp only [RowHolds] at hsc
    have hsz := size_tree_lt harep hD hTmem hRmem
    rw [hTm, hRu] at hsz
    obtain ⟨b, hb, hbi⟩ := E.hy.ranked rp ra P A d rr.size a dl R.size (A.size dl ml ul)
      E.hin E.hA hd hex ha ⟨A.size dl ml ul, hsc.1, hsz⟩
    rw [hb]
    simp only [bind_ok]
    obtain ⟨rk, hrk, hrkv⟩ := AnnRefRep.rank ha
    rw [hrk]
    simp only [bind_ok]
    obtain ⟨ur, hur, hurv⟩ := Lemma.Proofs.spec_imp_exists (unit_rank_spec ra d m u)
    rw [hur]
    simp only [bind_ok]
    have hrank : ur.val = A.unitRank dl ml ul := by
      have h2 := ((hann dl D hD).2 T hTmem R hRmem).2
      rw [hTm, hRu] at h2
      rw [hd.1, hm.1, hu.1] at hurv
      revert hurv h2
      cases unitRankOf ra dl ml ul with
      | none => intro h1 h2; rw [h1, h2]
      | some x => intro h1 h2; rw [h1]; exact h2.1
    by_cases hbt : b = true
    · simp only [hbt, ↓reduceIte]
      refine ⟨decide (rk < ur), rfl, ?_⟩
      simp only [decide_eq_true_eq]
      constructor
      · intro h
        refine ⟨hbi.mp hbt, ?_⟩
        have : rk.val < ur.val := by scalar_tac
        omega
      · rintro ⟨-, h⟩
        scalar_tac
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      exact ⟨false, rfl, ⟨fun h => absurd h (by simp), fun h => absurd (hbi.mpr h.1) hbt⟩⟩
  | Typing =>
    simp only [rejectionIr, RowHolds]
    have hsc := hprev Rejection.scope ⟨0, 2, rfl, rfl, by omega⟩
    simp only [RowHolds] at hsc
    have hsz := size_tree_lt harep hD hTmem hRmem
    rw [hTm, hRu] at hsz
    exact E.hy.sizeOk rp ra P A d t r dl D T R E.hin hd hD hT hR ⟨A.size dl ml ul, hsc.1, hsz⟩
  | Lengths =>
    simp only [rejectionIr, RowHolds]
    have hty := hprev Rejection.typing ⟨2, 3, rfl, rfl, by omega⟩
    simp only [RowHolds] at hty
    have hom : P.SubMembers dl R.size := typed_subMembers hty.1
    exact E.hy.long rp ra P A lens L.rows d rr.size Fv a dl R.size (A.size dl ml ul) E.hin hhas
      hlens hd hFv hex ha hom
  | Size =>
    simp only [rejectionIr, RowHolds]
    exact ⟨true, rfl, by simp⟩
  | Steps =>
    simp only [rejectionIr, RowHolds]
    exact ⟨true, rfl, by simp⟩

end Lemma.Link
