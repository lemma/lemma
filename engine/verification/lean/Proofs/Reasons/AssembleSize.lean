module
public import Specification.Link.Plan
public import Proofs.Reasons.AssembleTable

/-! `plan::holds_size`: the premises of one kind at the size of a unit of a definition. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open SC.DiscoveryWriter Lemma.Proofs

theorem holds_size_loop_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {sh : plan.Shared}
    (E : Env rp ra P A sh) (d m u : Usize) (dl ml ul : Nat) (D : Definition) (rd : ir.program.Definition)
    (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul) (hD : P.definitions[dl]? = some D)
    (hrd : rp.definitions.val[d.val]? = some rd) (hdr : DefRep rp.exprs.nodes.val rd D)
    (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → ∀ T ∈ D.tables,
      TableHolds P A dl ml ul T k') (t : Usize) (valid : Bool) :
    Classifies (fun inst state => plan.holds_size_loop inst state rp ra sh k d m u t valid)
      (valid = true ∧ ∀ T ∈ D.tables.drop t.val, TableHolds P A dl ml ul T (rejectionIr k)) := by
  have htlen := hdr.2.2.length_eq
  cases valid with
  | false =>
    refine ⟨false,Checks.constant _ ?_,by simp⟩
    intro M inst state
    unfold plan.holds_size_loop
    rw [loop.eq_def]
    simp [plan.holds_size_loop.body]
  | true =>
    by_cases hlt : t < rd.tables.len
    · have lt := (vec_len_lt rd.tables t).mp hlt
      have inside : t.val < D.tables.length := by omega
      obtain ⟨j,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := t) (y := 1#usize)
        (by have := rd.tables.property; scalar_tac))
      have succ : j.val = t.val + 1 := by rw [eq]; simp
      rw [List.drop_eq_getElem_cons inside,List.forall_mem_cons,← succ]
      obtain ⟨b,read,ok⟩ := holds_table_spec E d m u t dl ml ul D D.tables[t.val] hd hm hu hD
        (List.getElem?_eq_getElem inside) k (fun k' hk' => hprev k' hk' _ (List.getElem_mem inside))
      obtain ⟨result,tail,iff⟩ := holds_size_loop_spec E d m u dl ml ul D rd hd hm hu hD hrd hdr k hprev j b
      refine ⟨result,read.thenCall tail ?_ ?_,by simpa only [true_and,ok] using iff⟩
      · intro M inst state mid h
        unfold plan.holds_size_loop
        rw [loop.eq_def]
        simp only [plan.holds_size_loop.body,ite_true,alloc.vec.Vec.index_slice_index,
          vec_idx d hrd,bind_ok,hlt,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,inc]
      · intro M inst state reason mid h
        unfold plan.holds_size_loop
        rw [loop.eq_def]
        simp only [plan.holds_size_loop.body,ite_true,alloc.vec.Vec.index_slice_index,
          vec_idx d hrd,bind_ok,hlt,h]
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · have endTables : D.tables.length ≤ t.val := by
        have h := mt (vec_len_lt rd.tables t).mpr hlt
        omega
      refine ⟨true,Checks.constant _ ?_,by simp [List.drop_of_length_le endTables]⟩
      intro M inst state
      unfold plan.holds_size_loop
      rw [loop.eq_def]
      simp only [ite_true,bind_ok,ite_false,plan.holds_size_loop.body,
        alloc.vec.Vec.index_slice_index,vec_idx d hrd,hlt]
termination_by D.tables.length - t.val

/-- `holds_size`: the premises of a kind at the size of a unit, as `Spot.Holds`. -/
theorem holds_size_spec {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} {sh : plan.Shared}
    (E : Env rp ra P A sh) (d m u : Usize) (dl ml ul : Nat) (D : Definition)
    (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul) (hD : P.definitions[dl]? = some D)
    (k : plan.reports.Rejection)
    (hprev : ∀ k', KindBefore k' (rejectionIr k) → Spot.Holds P A k' (Spot.size dl ml ul)) :
    Classifies (fun inst state => plan.holds_size inst state rp ra sh (d, m, u) k)
      ( Spot.Holds P A (rejectionIr k) (Spot.size dl ml ul)) := by
  obtain ⟨hprog, -⟩ := E.hin
  obtain ⟨rd, hrd, hdr⟩ := PremDef_of_rep hprog hd hD
  have key : ∀ k', Spot.Holds P A k' (Spot.size dl ml ul) ↔
      ∀ T ∈ D.tables, TableHolds P A dl ml ul T k' := by
    intro k'
    rw [holds_size_iff]
    constructor
    · intro h T hT hTm R hR hRn
      exact h D T R hD hT hTm hR hRn
    · intro h D' T R hD' hT hTm hR hRn
      rw [hD] at hD'; cases hD'
      exact h T hT hTm R hR hRn
  rw [key]
  simpa [plan.holds_size,uncurry] using (holds_size_loop_spec E d m u dl ml ul D rd hd hm hu hD hrd hdr k
    (fun k' hk' => (key k').mp (hprev k' hk')) 0#usize true)

end Lemma.Link
