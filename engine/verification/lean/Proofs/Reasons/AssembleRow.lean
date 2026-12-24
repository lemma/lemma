module
public import Proofs.Plan.RankingFinal
public import Proofs.Plan.ScopeMain
public import Proofs.Plan.WalkRead
public import Specification.Link.Plan
public import Proofs.Reasons.AssembleHolds
public import Proofs.Plan.ReportsSizes
public import Proofs.Plan.ReportsUnitRank
public import Proofs.Plan.OccAnn
public import Proofs.Plan.Pl2Occ

/-! `plan::holds_row`: the premises of one kind at the size of one unit of a table. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open SC.DiscoveryWriter

/-- The premise of a kind at the size of a unit that `Spot.Holds` quantifies over. -/
def RowHolds (P : Program) (A : Annotations) (dl ml ul : Nat) (T : Table)
    (R : UnitRow) : Rejection → Prop
  | .scope => P.ScopeOk A dl R.size (A.size dl ml ul)
  | .ranking => Ranked P A ⟨dl, []⟩ [] R.size (A.size dl ml ul) ∧
      (A.size dl ml ul).rank < A.unitRank dl ml ul
  | .typing => P.SizeOk A dl T R

theorem holds_size_iff (P : Program) (A : Annotations) (dl ml ul : Nat)
    (k : Rejection) :
    Spot.Holds P A k (Spot.size dl ml ul) ↔
      ∀ D T R, P.definitions[dl]? = some D → T ∈ D.tables → T.measure = ml → R ∈ T.rows →
        R.name = ul → RowHolds P A dl ml ul T R k := by
  cases k <;> simp only [Spot.Holds, RowHolds]

theorem holds_row_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {sh : plan.Shared}
    (E : Env rp ra P A sh)
    (d m u t r : Usize) (dl ml ul : Nat) (D : Definition) (T : Table) (R : UnitRow)
    (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul) (hD : P.definitions[dl]? = some D)
    (hT : D.tables[t.val]? = some T) (hR : T.rows[r.val]? = some R)
    (hTm : T.measure = ml) (hRu : R.name = ul)
    (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → RowHolds P A dl ml ul T R k') :
    Classifies (fun inst state => plan.holds_row inst state sh rp ra (d, m, u, t, r) k)
      (RowHolds P A dl ml ul T R (rejectionIr k)) := by
  have hin := E.hin
  obtain ⟨hprog, hwp, hann, hwa, hrep, harep, -⟩ := hin
  have hTmem : T ∈ D.tables := List.mem_of_getElem? hT
  have hRmem : R ∈ T.rows := List.mem_of_getElem? hR
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hprog hd hD
  obtain ⟨rt, hrt, htrep⟩ := PremTable_of_rep hdr hT
  obtain ⟨rr, hrr, hrrep⟩ := PremRow_of_rep htrep hR
  have hm' : NatRep m T.measure := by rw [hTm]; exact hm
  have hu' : NatRep u R.name := by rw [hRu]; exact hu
  obtain ⟨a, hae, ha⟩ := Lemma.Proofs.spec_imp_exists
    (PremSizeAnn_rep hann harep d m u dl D T R hd hD hTmem hRmem hm' hu')
  rw [hTm, hRu] at ha
  have hhas : P.HasExpr R.size :=
    ⟨D, List.mem_of_getElem? hD, Or.inr ⟨T, hTmem, R, hRmem, Or.inl Relation.ReflTransGen.refl⟩⟩
  simp only [plan.holds_row,uncurry]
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
    obtain ⟨walk,get,rep⟩ := definitionWalk_at (occsRep_zipIdx E.hsh.occs) hd hD
    obtain ⟨v,hv,hvr⟩ := rep.row hdr t r hT hR
    rw [hTm,hRu] at hvr
    simp only [vec_idx d get,bind_ok,hv]
    obtain ⟨b,hb,hbi⟩ := scopeA_scope_ok_decides E.hin E.hsh.indexes.members
      (alloc.vec.Vec.deref sh.facts.sealed) (by simpa using E.hsh.sealed)
      d rr.size a v dl R.size (A.size dl ml ul) hhas hd hex ha hvr
    refine ⟨b,hb.thenCall (Checks.pure _) ?_ ?_,hbi⟩
    · intro M inst state mid h
      simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M inst state reason mid h
      simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  | Ranking =>
    simp only [rejectionIr, RowHolds]
    have hsc := hprev Rejection.scope ⟨0, 1, rfl, rfl, by omega⟩
    simp only [RowHolds] at hsc
    have hsz := size_tree_lt harep hD hTmem hRmem
    rw [hTm, hRu] at hsz
    obtain ⟨b, hb, hbi⟩ := rk_ranked (typedAs_proof tyDec_tmNeeds) rp ra P A sh.members sh.roots d rr.size a dl R.size (A.size dl ml ul)
      E.hin E.hA E.hsh.indexes.members E.hsh.indexes.roots hd hex ha ⟨A.size dl ml ul, hsc.1, hsz⟩
    obtain ⟨rk,hrk,hrkv⟩ := AnnRefRep.rank ha
    obtain ⟨ur,hur,hurv⟩ := Lemma.Proofs.spec_imp_exists (unit_rank_spec ra d m u)
    refine ⟨if b then decide (rk < ur) else false,hb.thenCall (Checks.pure _) ?_ ?_,?_⟩
    · intro M inst state mid h
      cases b <;> simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,hrk,hur]
    · intro M inst state reason mid h
      simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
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
      simp only [decide_eq_true_eq]
      constructor
      · intro h
        refine ⟨hbi.mp hbt, ?_⟩
        have : rk.val < ur.val := by scalar_tac
        omega
      · rintro ⟨-, h⟩
        scalar_tac
    · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h => absurd h (by simp), fun h => absurd (hbi.mpr h.1) hbt⟩
  | Typing =>
    simp only [rejectionIr, RowHolds]
    have hsc := hprev Rejection.scope ⟨0, 2, rfl, rfl, by omega⟩
    simp only [RowHolds] at hsc
    have hsz := size_tree_lt harep hD hTmem hRmem
    rw [hTm, hRu] at hsz
    obtain ⟨b,hb,hbi⟩ := E.hy.sizeOk rp ra P A (some sh.members) (by intro k hk; cases hk; exact E.hsh.indexes.members)
      d t r dl D T R E.hin hd hD hT hR ⟨A.size dl ml ul, hsc.1, hsz⟩
    exact ⟨b,Checks.constant _ (by intros; simp [hb]),hbi⟩

end Lemma.Link
