module
public import Proofs.Plan.MeasuresDimMain
public import Proofs.Plan.MeasuresOk6

/-! `dim_wide` is `Program.dim`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir SC.DiscoveryWriter

theorem dimension_rounds_proof {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length) (hC : ∀ md ∈ P.measures, md.Counted)
    (ids : alloc.vec.Vec Usize) (hid2 : Nd P.measures.length ids.val) (hid3 : Closed P ids.val) :
    ∃ r, LocalRead (fun inst state =>
      plan.measures.dimension_rounds inst.MeasureBufferInst state rp ids.deref
        (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)) r ∧
      ∃ f, f ≤ P.measures.length ∧ CurOk P P.measures.length f ids.val r.val ∧
        ∀ x ∈ ids.val, P.dimFuel f x.val = P.dimFuel P.measures.length x.val := by
  obtain ⟨cur,init,hcur⟩ := spec_imp_exists (init_spec P ids)
  obtain ⟨r,loop,post⟩ := loop1_spec h hp hC ids.deref (by simpa using hid3)
    (by simpa using hid2.2) cur cur 0#usize (by simpa using hcur.1) false
    (by simpa using hcur) (by simp) (by intro hh; simp at hh)
  refine ⟨r,?_,by simpa using post⟩
  have length : Slice.len ids.deref = ids.len := by apply UScalar.eq_of_val_eq; simp
  simp only [plan.measures.dimension_rounds,length,init,bind_ok]
  exact loop

/-- Two reservations precede all rounds. Refusal of the first skips the
second. Both tables retain their length until the result is moved out. -/
theorem dimension_from_proof {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length) (hC : ∀ md ∈ P.measures, md.Counted)
    (m : Usize) (ids : alloc.vec.Vec Usize) (hm : m ∈ ids.val)
    (hid2 : Nd P.measures.length ids.val) (hid3 : Closed P ids.val) :
    ∃ w, LocalRead (fun inst state => plan.measures.dimension_from inst.premisesTableBufferSelfVecPairUsizeWideInst inst.MeasureBufferInst state rp m ids) w ∧
      WDimOk P.measures.length (2 ^ (63 * P.measures.length)) w.val ∧
        ∀ m', wval w.val m' = P.dim m.val m' := by
  obtain ⟨cur1,rounds,f,hf,hcf,hfix⟩ := dimension_rounds_proof h hp hC ids hid2 hid3
  obtain ⟨o,find,ho⟩ := spec_imp_exists (position_spec ids.deref m)
  obtain ⟨pp,hpp,found⟩ : ∃ pp, ids.val[pp.val]? = some m ∧
      plan.measures.position ids.deref m = ok (some pp) := by
    cases o with
    | none => exact absurd rfl (ho m (by simpa using hm))
    | some pp => exact ⟨pp,by simpa using ho,find⟩
  have hpl : pp.val < cur1.val.length := by
    rw [hcf.1]
    exact (List.getElem?_eq_some_iff.mp hpp).1
  obtain ⟨w,hw⟩ : ∃ w, cur1.val[pp.val]? = some w :=
    ⟨cur1.val[pp.val],List.getElem?_eq_getElem hpl⟩
  have hcv := hcf.2 pp.val m w hpp hw
  have size : ids.len.val ≤ nodeLimit := by
    simpa using (nd_len hid2.1 hid2.2).trans (hp.2.2.trans measureLimit_le_nodeLimit)
  have fresh := Checks.dimensionTable ids.len size
  have last : LocalRead (fun inst state => do
      let (res,st) ← inst.premisesTableBufferSelfVecPairUsizeWideInst.fresh state ids.len
      let cf ← core.result.Result.Insts.CoreOpsTry.branch res
      match cf with
      | .Continue spare =>
        let (table,after) ← plan.measures.dimension_rounds inst.MeasureBufferInst st rp ids.deref
          (alloc.vec.Vec.new _) spare
        let branch ← core.result.Result.Insts.CoreOpsTry.branch table
        match branch with
        | .Continue cur =>
          let pos ← plan.measures.position ids.deref m
          match pos with
          | none => fail Error.panic
          | some index =>
            let (entry,_) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Terms) cur index
            let (value,_) := core.mem.swap (alloc.vec.Vec.new Term) entry
            ok (.Ok value,after)
        | .Break reason =>
          let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            DimensionRow (core.convert.FromSame eval.storage.Stop) reason
          ok (r,after)
      | .Break reason =>
        let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          DimensionRow (core.convert.FromSame eval.storage.Stop) reason
        ok (r,st)) w := by
    let finish : ReadCall Terms := fun inst st => do
      let (table,after) ← plan.measures.dimension_rounds inst.MeasureBufferInst st rp ids.deref
        (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      match table with
      | .Err reason => ok (.Err reason,after)
      | .Ok cur =>
        let (entry,_) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Terms) cur pp
        ok (.Ok entry,after)
    have finalCall : LocalRead finish w := by
      refine rounds.thenCall (Checks.pure w) ?_ ?_
      · intro M inst st after call
        simp [finish,call,vec_idx_mut pp hw (v := cur1),uncurry]
      · intro M inst st reason after call
        simp [finish,call,uncurry]
    refine fresh.thenCall finalCall ?_ ?_
    · intro M inst state mid call
      simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,finish,found]
      apply bind_continuations
      rintro ⟨(_|_),next⟩ <;> simp [uncurry,core.mem.swap,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · intro M inst state reason mid call
      simp [call,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  refine ⟨w,fresh.thenCall last ?_ ?_,hcv.1.mono (Nat.pow_le_pow_right (by norm_num) (by omega)),
    fun v => by rw [hcv.2 v,hfix m hm]; rfl⟩
  · intro M inst state mid call
    simp only [DimensionRow,plan.measures.dimension_from,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    rfl
  · intro M inst state reason mid call
    simp [plan.measures.dimension_from,call,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

theorem dim_wide_checked {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length) (hn : P.measures.length < nameLimit) (hC : ∀ md ∈ P.measures, md.Counted)
    (m : Usize) :
    ∃ w, LocalRead (fun inst state =>
      plan.measures.try_dim_wide inst.premisesTableBufferSelfVecPairUsizeWideInst
        inst.MeasureBufferInst state rp m) w ∧
      WDimOk P.measures.length (2 ^ (63 * P.measures.length)) w.val ∧
        ∀ m', wval w.val m' = P.dim m.val m' := by
  by_cases hge : m.val < P.measures.length
  · have hl : ¬ m ≥ alloc.vec.Vec.len rp.measures := by
      have := meas_len h; scalar_tac
    obtain ⟨own,read,how⟩ := spec_imp_exists (is_own_spec h m)
    by_cases direct : own = true
    · obtain ⟨w,coeff,hw1,hw2⟩ := wide_of_checked 1#i64
      obtain ⟨v,push,hv⟩ := term_checked (n := P.measures.length) (alloc.vec.Vec.new _) (m,w)
        (by simp; scalar_tac) (by simp; omega)
      have basis := own_dim_spec m hge (how.mp direct) (P.measures.length - 1) w hw1 hw2 v
        (by simpa using hv)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ P.measures.length)] at basis
      refine ⟨v,coeff.thenCall (push.checked (hp.2.2.trans measureLimit_le_nodeLimit)) ?_ ?_,basis⟩
      · intro M inst state after call
        simp only [plan.measures.try_dim_wide,hl,read,direct,↓reduceIte,call,bind_ok,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason after call
        simp only [plan.measures.try_dim_wide,hl,read,direct,↓reduceIte,call,bind_ok,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        simp
    obtain ⟨ids,cycle,checked,walk⟩ := reachable_spec h hp hn m hge true
    obtain ⟨w,allocated,hw,meaning⟩ := dimension_from_proof h hp hC m ids walk.start
      walk.distinct (walk.closed (.inl rfl))
    refine ⟨w,checked.thenCall allocated ?_ ?_,hw,meaning⟩
    · intro M inst state after call
      simp only [plan.measures.try_dim_wide,hl,read,direct,Bool.false_eq_true,↓reduceIte,call,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
    · intro M inst state reason after call
      simp only [plan.measures.try_dim_wide,hl,read,direct,↓reduceIte,call,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      simp
  · have hl : m ≥ alloc.vec.Vec.len rp.measures := by
      have := meas_len h; scalar_tac
    have hnone : P.measures[m.val]? = none := by
      rw [List.getElem?_eq_none_iff]; omega
    refine ⟨alloc.vec.Vec.new _,Checks.constant _ ?_,⟨by simp [alloc.vec.Vec.new],
      by simp [alloc.vec.Vec.new]⟩,?_⟩
    · intros
      simp only [plan.measures.try_dim_wide,hl,↓reduceIte]
    · intro m'
      simp [alloc.vec.Vec.new,wval,Program.dim,dimFuel_none P _ _ hnone]

theorem dim_wide_proof {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length) (hn : P.measures.length < nameLimit) (hC : ∀ md ∈ P.measures, md.Counted)
    (m : Usize) :
    plan.measures.dim_wide rp m ⦃ w =>
      WDimOk P.measures.length (2 ^ (63 * P.measures.length)) w.val ∧
        ∀ m', wval w.val m' = P.dim m.val m' ⦄ := by
  obtain ⟨w,checked,post⟩ := dim_wide_checked h hp hn hC m
  have direct := checked.1
  dsimp only [SC.directReports] at direct
  simpa only [plan.measures.dim_wide,direct,uncurry,bind_ok,spec_ok] using post

end Lemma.Link.Meas
