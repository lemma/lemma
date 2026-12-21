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
def TableHolds (P : Program) (A : Annotations) (dl ml ul : Nat) (T : Table)
    (k : Rejection) : Prop :=
  T.measure = ml → ∀ R ∈ T.rows, R.name = ul → RowHolds P A dl ml ul T R k

open SC.DiscoveryWriter Lemma.Proofs

theorem holds_table_loop_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {sh : plan.Shared}
    (E : Env rp ra P A sh)
    (d m u t : Usize)
    (dl ml ul : Nat) (D : Definition) (T : Table) (rd : ir.program.Definition)
    (rt : ir.program.Table) (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul)
    (hD : P.definitions[dl]? = some D) (hT : D.tables[t.val]? = some T)
    (hrd : rp.definitions.val[d.val]? = some rd) (hrt : rd.tables.val[t.val]? = some rt)
    (htrep : TableRep rp.exprs.nodes.val rt T) (hTm : T.measure = ml)
    (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → TableHolds P A dl ml ul T k')
    (r : Usize) (valid : Bool) :
    Classifies (fun inst state => plan.holds_table_loop inst state sh rp.exprs rp.definitions
      rp.measures rp.root ra k d m u t r valid)
      (valid = true ∧ ∀ R ∈ T.rows.drop r.val, R.name = ul → RowHolds P A dl ml ul T R (rejectionIr k)) := by
  have hrlen := htrep.2.length_eq
  cases valid with
  | false =>
    refine ⟨false,Checks.constant _ ?_,by simp⟩
    intro M inst state
    unfold plan.holds_table_loop
    rw [loop.eq_def]
    simp [plan.holds_table_loop.body]
  | true =>
    by_cases hlt : r < rt.rows.len
    · have lt := (vec_len_lt rt.rows r).mp hlt
      have inside : r.val < T.rows.length := by omega
      let R := T.rows[r.val]
      have hR : T.rows[r.val]? = some R := List.getElem?_eq_getElem inside
      obtain ⟨rr,hrr,hrrep⟩ := PremRow_of_rep htrep hR
      obtain ⟨j,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := r) (y := 1#usize)
        (by have := rt.rows.property; scalar_tac))
      have succ : j.val = r.val + 1 := by rw [eq]; simp
      rw [List.drop_eq_getElem_cons inside,List.forall_mem_cons,← succ]
      by_cases hname : rr.name = u
      · have hRu : R.name = ul := (typ_natrep_eq hrrep.1 hu).mp hname
        obtain ⟨b,read,ok⟩ := holds_row_spec E d m u t r dl ml ul D T R hd hm hu hD hT hR hTm
          hRu k (fun k' hk' => hprev k' hk' hTm R (List.mem_of_getElem? hR) hRu)
        obtain ⟨result,tail,iff⟩ := holds_table_loop_spec E d m u t dl ml ul D T rd rt hd hm hu hD hT
          hrd hrt htrep hTm k hprev j b
        refine ⟨result,read.thenCall tail ?_ ?_,by simpa only [true_and,ok,show T.rows[r.val] = R from rfl,
          hRu,forall_const] using iff⟩
        · intro M inst state mid h
          unfold plan.holds_table_loop
          rw [loop.eq_def]
          simp only [plan.holds_table_loop.body,ite_true,alloc.vec.Vec.index_slice_index,
            vec_idx d hrd,bind_ok,vec_idx t hrt,hlt,vec_idx r hrr,hname]
          erw [h]
          simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
        · intro M inst state reason mid h
          unfold plan.holds_table_loop
          rw [loop.eq_def]
          simp only [plan.holds_table_loop.body,ite_true,alloc.vec.Vec.index_slice_index,
            vec_idx d hrd,bind_ok,vec_idx t hrt,hlt,vec_idx r hrr,hname]
          erw [h]
          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · have ne : R.name ≠ ul := fun h => hname ((typ_natrep_eq hrrep.1 hu).mpr h)
        have tail := holds_table_loop_spec E d m u t dl ml ul D T rd rt hd hm hu hD hT
          hrd hrt htrep hTm k hprev j true
        have skip : ∀ {M : Type} (inst : plan.reports.ReportBuffer M) (state : M),
            plan.holds_table_loop inst state sh rp.exprs rp.definitions rp.measures rp.root ra k d m u t r true =
            plan.holds_table_loop inst state sh rp.exprs rp.definitions rp.measures rp.root ra k d m u t j true := by
          intro M inst state
          unfold plan.holds_table_loop
          rw [loop.eq_def]
          simp only [plan.holds_table_loop.body,ite_true,alloc.vec.Vec.index_slice_index,
            vec_idx d hrd,bind_ok,vec_idx t hrt,hlt,vec_idx r hrr,hname,ite_false,inc]
        simp only [skip,show T.rows[r.val] = R from rfl,ne,false_implies,true_and]
        simpa using tail
    · have endRows : T.rows.length ≤ r.val := by
        have h := mt (vec_len_lt rt.rows r).mpr hlt
        omega
      refine ⟨true,Checks.constant _ ?_,by simp [List.drop_of_length_le endRows]⟩
      intro M inst state
      unfold plan.holds_table_loop
      rw [loop.eq_def]
      simp only [ite_true,bind_ok,ite_false,plan.holds_table_loop.body,alloc.vec.Vec.index_slice_index,
        vec_idx d hrd,vec_idx t hrt,hlt]
termination_by T.rows.length - r.val

theorem holds_table_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {sh : plan.Shared}
    (E : Env rp ra P A sh)
    (d m u t : Usize)
    (dl ml ul : Nat) (D : Definition) (T : Table) (hd : NatRep d dl) (hm : NatRep m ml)
    (hu : NatRep u ul) (hD : P.definitions[dl]? = some D) (hT : D.tables[t.val]? = some T)
    (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → TableHolds P A dl ml ul T k') :
    Classifies (fun inst state => plan.holds_table inst state sh rp ra (d, m, u, t) k)
      (TableHolds P A dl ml ul T (rejectionIr k)) := by
  obtain ⟨hprog, -⟩ := E.hin
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hprog hd hD
  obtain ⟨rt, hrt, htrep⟩ := PremTable_of_rep hdr hT
  simp only [plan.holds_table,uncurry]
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx d hrd]
  simp only [bind_ok]
  rw [vec_idx t hrt]
  simp only [bind_ok]
  by_cases hmt : rt.measure = m
  · have hTm : T.measure = ml := by
      have := (typ_natrep_eq htrep.1 hm).mp hmt; exact this
    have hne : ¬ (rt.measure != m) = true := by simp [hmt]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    simpa [TableHolds,hTm] using (holds_table_loop_spec E d m u t dl ml ul D T rd rt hd hm hu hD hT
      hrd hrt htrep hTm k hprev 0#usize true)
  · have hTm : T.measure ≠ ml := fun h => hmt ((typ_natrep_eq htrep.1 hm).mpr h)
    have hne : (rt.measure != m) = true := by simp [hmt]
    simp only [hne,ite_true]
    exact ⟨true,Checks.pure _,by simp [TableHolds,hTm]⟩

end Lemma.Link
