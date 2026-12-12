module
public import Specification.Link.Plan
public import Proofs.Reasons.AssembleRow
public import Proofs.Plan.ReportsSpots

/-! `plan::holds_table` and `holds_size`: the premises of one kind at the size of a unit, for the
rows of the tables of a definition that have its measure and its name. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

/-- What a kind says of the rows of one table that have the name of the unit. -/
def TableHolds (P : Program) (A : Annotations) (L : Limits) (dl ml ul : Nat) (T : Table)
    (k : Rejection) : Prop :=
  T.measure = ml → ∀ R ∈ T.rows, R.name = ul → RowHolds P A L dl ml ul T R k

theorem holds_table_loop_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {L : Limits} {rl : plan.reports.Limits} {sh : plan.Shared}
    (E : Env rp ra P A L rl sh) (sealed : Slice Bool) (hSe : SealedRep sealed.val P A)
    (lens : plan.lengths.Lengths)
    (hlens : LengthsRep lens rp ra P A L.rows) (Fv : U128) (d m u t : Usize)
    (dl ml ul : Nat) (D : Definition) (T : Table) (rd : ir.program.Definition)
    (rt : ir.program.Table) (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul)
    (hD : P.definitions[dl]? = some D) (hT : D.tables[t.val]? = some T)
    (hrd : rp.definitions.val[d.val]? = some rd) (hrt : rd.tables.val[t.val]? = some rt)
    (htrep : TableRep rp.exprs.nodes.val rt T) (hTm : T.measure = ml)
    (hFv : Fv.val = Nat.min (P.framesOf A L.rows dl) planCap) (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → TableHolds P A L dl ml ul T k') :
    plan.holds_table_loop rp.exprs rp.definitions rp.measures rp.root ra sealed lens.program
      lens.annotations lens.apps lens.rows Fv k d m u t 0#usize ⦃ b =>
      b = true ↔ TableHolds P A L dl ml ul T (rejectionIr k) ⦄ := by
  unfold plan.holds_table_loop plan.holds_table_loop.body
  have hrlen : rt.rows.val.length = T.rows.length := htrep.2.length_eq
  apply loop.spec_decr_nat
    (measure := fun (r : Usize) => T.rows.length - r.val)
    (inv := fun r => r.val ≤ T.rows.length ∧ ∀ j, j < r.val → ∀ R, T.rows[j]? = some R →
      R.name = ul → RowHolds P A L dl ml ul T R (rejectionIr k))
  · intro r ⟨hr, hinv⟩
    simp only at hr hinv ⊢
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd]
    simp only [bind_ok]
    rw [vec_idx t hrt]
    simp only [bind_ok]
    by_cases hlt : r < alloc.vec.Vec.len rt.rows
    · simp only [hlt, ↓reduceIte]
      have hr' : r.val < T.rows.length := by
        have := (vec_len_lt rt.rows r).mp hlt; omega
      obtain ⟨R, hR⟩ : ∃ R, T.rows[r.val]? = some R := ⟨T.rows[r.val], by simp [hr']⟩
      obtain ⟨rr, hrr, hrrep⟩ := PremRow_of_rep htrep hR
      rw [vec_idx r hrr]
      simp only [bind_ok]
      have hRmem : R ∈ T.rows := List.mem_of_getElem? hR
      by_cases hname : rr.name = u
      · simp only [hname, ↓reduceIte]
        have hRu : R.name = ul := by
          have := (rep_natrep_eq hrrep.1 hu).mp hname
          exact this
        have hrow := holds_row_spec E sealed hSe lens hlens Fv d m u t r dl ml ul D T R hd hm hu hD hT hR hTm
          hRu hFv k (fun k' hk' => by
            have := hprev k' hk'
            unfold TableHolds at this
            exact this hTm R hRmem hRu)
        obtain ⟨b, hb, hbi⟩ := hrow
        obtain ⟨lp, lan, lap, lrw⟩ := lens
        obtain ⟨hlp, hla, -, -⟩ := hlens
        simp only at hlp hla
        subst hlp hla
        rw [hb]
        simp only [bind_ok]
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte]
          step as ⟨r1, hr1⟩
          refine ⟨by omega, ?_, by omega⟩
          intro j hj R' hR' hn'
          rcases Nat.lt_succ_iff_lt_or_eq.mp (hr1 ▸ hj) with h | h
          · exact hinv j h R' hR' hn'
          · subst h
            rw [hR] at hR'; cases hR'
            exact hbi.mp hbt
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
          constructor
          · intro h; exact absurd h (by simp)
          · intro h
            exact absurd (hbi.mpr (h hTm R hRmem hRu)) hbt
      · simp only [hname, ↓reduceIte]
        step as ⟨r1, hr1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hj R' hR' hn'
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hr1 ▸ hj) with h | h
        · exact hinv j h R' hR' hn'
        · subst h
          rw [hR] at hR'; cases hR'
          exact absurd ((rep_natrep_eq hrrep.1 hu).mpr hn') hname
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : r.val = T.rows.length := by
        have : ¬ r.val < rt.rows.val.length := fun h => hlt ((vec_len_lt rt.rows r).mpr h)
        omega
      constructor
      · intro _ _ R hR hn
        obtain ⟨j, hjl, hj⟩ := List.getElem_of_mem hR
        exact hinv j (by omega) R (by rw [List.getElem?_eq_getElem hjl, hj]) hn
      · intro _; trivial
  · exact ⟨by simp, fun j hj => by simp at hj⟩

theorem holds_table_eq (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (sealed : Slice Bool) (lens : plan.lengths.Lengths) (Fv : U128) (d m u t : Usize)
    (k : plan.reports.Rejection) :
    plan.holds_table rp ra sealed lens Fv (d, m, u, t) k = (do
      let d1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ir.program.Definition) rp.definitions d
      let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ir.program.Table) d1.tables t
      (if t1.measure != m then ok true
        else plan.holds_table_loop rp.exprs rp.definitions rp.measures rp.root ra sealed lens.program
          lens.annotations lens.apps lens.rows Fv k d m u t 0#usize)) := rfl

theorem holds_table_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {L : Limits} {rl : plan.reports.Limits} {sh : plan.Shared}
    (E : Env rp ra P A L rl sh) (sealed : Slice Bool) (hSe : SealedRep sealed.val P A)
    (lens : plan.lengths.Lengths)
    (hlens : LengthsRep lens rp ra P A L.rows) (Fv : U128) (d m u t : Usize)
    (dl ml ul : Nat) (D : Definition) (T : Table) (hd : NatRep d dl) (hm : NatRep m ml)
    (hu : NatRep u ul) (hD : P.definitions[dl]? = some D) (hT : D.tables[t.val]? = some T)
    (hFv : Fv.val = Nat.min (P.framesOf A L.rows dl) planCap) (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → TableHolds P A L dl ml ul T k') :
    ∃ b, plan.holds_table rp ra sealed lens Fv (d, m, u, t) k = ok b ∧
      (b = true ↔ TableHolds P A L dl ml ul T (rejectionIr k)) := by
  obtain ⟨hprog, -⟩ := E.hin
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hprog hd hD
  obtain ⟨rt, hrt, htrep⟩ := PremTable_of_rep hdr hT
  rw [holds_table_eq]
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx d hrd]
  simp only [bind_ok]
  rw [vec_idx t hrt]
  simp only [bind_ok]
  by_cases hmt : rt.measure = m
  · have hTm : T.measure = ml := by
      have := (rep_natrep_eq htrep.1 hm).mp hmt; exact this
    have hne : ¬ (rt.measure != m) = true := by simp [hmt]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b, hb, hbi⟩ := Lemma.Proofs.spec_imp_exists
      (holds_table_loop_spec E sealed hSe lens hlens Fv d m u t dl ml ul D T rd rt hd hm hu hD hT hrd hrt
        htrep hTm hFv k hprev)
    exact ⟨b, hb, hbi⟩
  · have hTm : T.measure ≠ ml := fun h => hmt ((rep_natrep_eq htrep.1 hm).mpr h)
    have hne : (rt.measure != m) = true := by simp [hmt]
    simp only [hne, ↓reduceIte]
    exact ⟨true, rfl, by
      constructor
      · intro _ h; exact absurd h hTm
      · intro _; rfl⟩

end Lemma.Link
