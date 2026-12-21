module
public import Proofs.Plan.MeasuresDimSem
public import Proofs.Plan.Pl2Base

/-! One step of `dim_wide`: `dim_of_step`, `dim_step`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir SC.DiscoveryWriter

theorem derived_inj {P : Program} {x : Nat} {fs gs : List (Nat × Int)}
    (h1 : P.measures[x]? = some (.derived fs)) (h2 : P.measures[x]? = some (.derived gs)) :
    fs = gs := by
  rw [h1] at h2; exact MeasureDecl.derived.inj (Option.some.inj h2)

theorem step_inner {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length) (k : Nat) (hk : k ≤ P.measures.length)
    (ids : Slice Usize) (cur : Slice (alloc.vec.Vec (Usize × plan.measures.Wide))) (i x : Usize)
    (hix : ids.val[i.val]? = some x) (hcl : Closed P ids.val)
    (hcur : CurOk P P.measures.length k ids.val cur.val)
    (fs : List (Nat × Int)) (hfs : P.measures[x.val]? = some (.derived fs))
    (hfl : fs.length < nameLimit) (d : alloc.vec.Vec (Usize × plan.measures.Wide)) (j : Usize)
    (hj : j.val ≤ fs.length)
    (hd : WDimOk P.measures.length (j.val * (2 ^ 31 * 2 ^ (63 * k))) d.val)
    (hv : ∀ m, wval d.val m = dsum P k fs j.val m) :
    ∃ r, LocalRead (fun inst state =>
      plan.measures.dim_of_step_loop inst.MeasureBufferInst state rp ids cur i d j) r ∧
      WDimOk P.measures.length (fs.length * (2 ^ 31 * 2 ^ (63 * k))) r.val ∧
        ∀ m, wval r.val m = dsum P k fs fs.length m := by
  have hfc : fcount P x.val = fs.length := by simp [fcount, hfs]
  have capacity := hp.2.1
  obtain ⟨c,count,hc⟩ := spec_imp_exists (factor_count_spec h x)
  by_cases hjc : j < c
  · have hjl : j.val < fs.length := by scalar_tac
    obtain ⟨j',inc,hj'⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := by simp
    rw [one] at hj'
    obtain ⟨f,load,fs',y,hfs',hfy,hf⟩ := spec_imp_exists (factor_measure_spec h x j (by omega))
    have := derived_inj hfs hfs'
    subst this
    have hxm : x ∈ ids.val := List.mem_of_getElem? hix
    have hcov := hcl x hxm j.val (by rw [hfc]; exact hjl) fs y hfs hfy
    have hdsum := dsum_succ P k fs j.val y hfy
    have hKM : j.val * (2 ^ 31 * 2 ^ (63 * k)) ≤ (j.val + 1) * (2 ^ 31 * 2 ^ (63 * k)) :=
      Nat.mul_le_mul_right _ (by omega)
    obtain ⟨o,find,ho⟩ := spec_imp_exists (position_spec ids f)
    cases o with
    | none =>
      have hy0 : P.dimFuel k y.1 = 0 := by
        apply dimFuel_none
        rw [List.getElem?_eq_none_iff]
        by_contra hcon
        obtain ⟨z, hz, hzy⟩ := hcov (by omega)
        exact ho z hz (UScalar.eq_of_val_eq (by rw [hzy, hf.1]))
      obtain ⟨r,tail,post⟩ := step_inner h hp k hk ids cur i x hix hcl hcur fs hfs hfl d j'
        (by omega) (by rw [hj']; exact hd.mono hKM) (by intro m; rw [hv m, hj', hdsum m, hy0]; simp)
      refine ⟨r,?_,post⟩
      have eq : (fun {M : Type} (inst : plan.reports.ReportBuffer M) (state : M) =>
          plan.measures.dim_of_step_loop inst.MeasureBufferInst state rp ids cur i d j) =
          (fun {M : Type} (inst : plan.reports.ReportBuffer M) (state : M) =>
          plan.measures.dim_of_step_loop inst.MeasureBufferInst state rp ids cur i d j') := by
        funext M inst state
        unfold plan.measures.dim_of_step_loop
        rw [loop.eq_def]
        simp only [plan.measures.dim_of_step_loop.body,Lemma.Link.slice_at i hix,bind_ok,count,hjc,
          ↓reduceIte,load,find,inc]
      exact eq.symm ▸ tail
    | some p =>
      obtain ⟨z,exponent,fs2,y2,hfs2,hfy2,hz⟩ := spec_imp_exists (factor_exponent_spec h x j (by omega))
      have := derived_inj hfs hfs2
      subst this
      have hy2 : y = y2 := by rw [hfy] at hfy2; exact (Option.some.inj hfy2)
      subst hy2
      obtain ⟨w,coeff,hw1,hw2⟩ := wide_of_checked z
      have hpl : p.val < cur.val.length := by
        have := (List.getElem?_eq_some_iff.mp ho).1
        rw [← hcur.1] at this
        have := hcur.1; omega
      obtain ⟨v, hvp⟩ : ∃ v, cur.val[p.val]? = some v := ⟨cur.val[p.val], List.getElem?_eq_getElem hpl⟩
      have hcv := hcur.2 p.val f v ho hvp
      have hexp := hz.2
      have hzabs : (wint w).natAbs ≤ 2 ^ 31 := by
        rw [hw2, hz.1]; unfold Exponent exponentLimit at hexp; omega
      have hjn : j.val < 2 ^ 32 := by
        have : fs.length < nameLimit := hfl
        unfold nameLimit at this; omega
      have hsd : Small (j.val * (2 ^ 31 * 2 ^ (63 * k))) := by
        refine small_of_le (e := 63 + 63 * k) ?_ ?_
        · calc j.val * (2 ^ 31 * 2 ^ (63 * k)) ≤ 2 ^ 32 * (2 ^ 31 * 2 ^ (63 * k)) :=
              Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (63 + 63 * k) := by rw [← pow_add, ← pow_add]; ring_nf
        · omega
      have hsk : Small (2 ^ 31) := small_of_le (e := 31) le_rfl (by omega)
      have hse : Small (2 ^ (63 * k)) := small_of_le (e := 63 * k) le_rfl (by omega)
      have hs : Small (j.val * (2 ^ 31 * 2 ^ (63 * k)) + 2 ^ 31 * 2 ^ (63 * k)) := by
        refine small_of_le (e := 63 + 63 * k) ?_ ?_
        · calc j.val * (2 ^ 31 * 2 ^ (63 * k)) + 2 ^ 31 * 2 ^ (63 * k)
              = (j.val + 1) * (2 ^ 31 * 2 ^ (63 * k)) := by ring
            _ ≤ 2 ^ 32 * (2 ^ 31 * 2 ^ (63 * k)) := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (63 + 63 * k) := by rw [← pow_add, ← pow_add]; ring_nf
        · omega
      have hax := wide_dim_axpy_checked (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref v) w
        P.measures.length _ _ _ hp.1 (by simpa using hd)
        (by simpa using hcv.1) hw1 hzabs hsd hsk hse hs
      obtain ⟨out,merge,hout1,hout2⟩ := hax
      have hv' : ∀ m, wval out.val m = dsum P k fs j'.val m := by
        intro m
        rw [hout2 m, hj', hdsum m]
        rw [hw2, hz.1]
        have h1 := hv m
        have h3 := hcv.2 m
        have hfv : f.val = y.1 := hf.1
        rw [hfv] at h3
        simp only [deref_val]
        rw [h1, h3]
      obtain ⟨r,tail,post⟩ := step_inner h hp k hk ids cur i x hix hcl hcur fs hfs hfl out j'
        (by omega) (by rw [hj']; refine hout1.mono (le_of_eq ?_); ring) hv'
      let finish : ReadCall Terms := fun inst st => do
        let (result,next) ← plan.measures.try_wide_dim_axpy inst.MeasureBufferInst st
          (alloc.vec.Vec.deref d) w (alloc.vec.Vec.deref v)
        match result with
        | .Ok row => plan.measures.dim_of_step_loop inst.MeasureBufferInst next rp ids cur i row j'
        | .Err reason => ok (.Err reason,next)
      have done : LocalRead finish r := by
        refine (merge.checked (hp.2.2.trans measureLimit_le_nodeLimit)).thenCall tail ?_ ?_
        · intro M inst state after call
          simp [finish,call,uncurry]
        · intro M inst state reason after call
          simp [finish,call,uncurry]
      refine ⟨r,coeff.thenCall done ?_ ?_,post⟩
      · intro M inst state after call
        unfold plan.measures.dim_of_step_loop
        rw [loop.eq_def]
        simp only [plan.measures.dim_of_step_loop.body,Lemma.Link.slice_at i hix,bind_ok,count,hjc,
          ↓reduceIte,load,find,exponent,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          Lemma.Link.slice_at p hvp,inc,finish]
        rw [Std.bind_assoc]
        apply bind_continuations
        rintro ⟨(_|_),next⟩ <;> simp [uncurry,plan.measures.dim_of_step_loop,plan.measures.dim_of_step_loop.body,Lemma.Link.slice_at i hix,count,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · intro M inst state reason after call
        unfold plan.measures.dim_of_step_loop
        rw [loop.eq_def]
        simp only [bind_ok,↓reduceIte,plan.measures.dim_of_step_loop.body,Lemma.Link.slice_at i hix,count,hjc,load,find,
          exponent,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        simp
  · have eq : j.val = fs.length := by scalar_tac
    refine ⟨d,Checks.constant _ ?_,by rw [← eq]; exact hd,fun m => by rw [← eq]; exact hv m⟩
    intro M inst state
    unfold plan.measures.dim_of_step_loop
    rw [loop.eq_def]
    simp only [bind_ok,↓reduceIte,plan.measures.dim_of_step_loop.body,Lemma.Link.slice_at i hix,count,hjc]
termination_by fs.length - j.val
decreasing_by all_goals omega

/-- The basis vector of an own measure is its dimension at every positive fuel. -/
theorem own_dim_spec {P : Program} (x : Usize) (hxn : x.val < P.measures.length)
    (hown : P.measures[x.val]? = some .own) (k : Nat) (w : plan.measures.Wide)
    (hw1 : Natural.Wf w.magnitude) (hw2 : wint w = (1#i64).val)
    (v : Terms) (hvl : v.val = [(x,w)]) :
    WDimOk P.measures.length (2 ^ (63 * (k + 1))) v.val ∧
        ∀ m, wval v.val m = P.dimFuel (k + 1) x.val m := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hvl]; simp
  · intro q hq
    rw [hvl] at hq
    simp only [List.mem_singleton] at hq
    subst hq
    refine ⟨hxn, hw1, ?_, ?_⟩
    · simp [hw2]
    · have : (wint w).natAbs = 1 := by simp [hw2]
      rw [this]; exact Nat.one_le_two_pow
  · intro m
    rw [dimFuel_own P k x.val hown, hvl]
    unfold wval
    by_cases hx : x.val = m
    · simp [hx, hw2]
    · simp [hx]

theorem dim_of_step_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length)
    (hC : ∀ md ∈ P.measures, md.Counted) (k : Nat) (hk : k ≤ P.measures.length)
    (ids : Slice Usize) (cur : Slice (alloc.vec.Vec (Usize × plan.measures.Wide))) (i x : Usize)
    (hix : ids.val[i.val]? = some x) (hcl : Closed P ids.val)
    (hlt : ∀ y ∈ ids.val, y.val < P.measures.length)
    (hcur : CurOk P P.measures.length k ids.val cur.val) :
    ∃ v, LocalRead (fun inst state =>
      plan.measures.dim_of_step inst.MeasureBufferInst state rp ids cur i) v ∧
      WDimOk P.measures.length (2 ^ (63 * (k + 1))) v.val ∧
        ∀ m, wval v.val m = P.dimFuel (k + 1) x.val m := by
  have hxn : x.val < P.measures.length := hlt x (List.mem_of_getElem? hix)
  obtain ⟨b,own,hb⟩ := spec_imp_exists (is_own_spec h x)
  by_cases hbt : b = true
  · obtain ⟨w,coeff,hw1,hw2⟩ := wide_of_checked 1#i64
    obtain ⟨v,push,hv⟩ := term_checked (n := P.measures.length) (alloc.vec.Vec.new _) (x,w)
      (by simp; scalar_tac) (by simp; omega)
    have hvl : v.val = [(x,w)] := by simpa using hv
    have hown := hb.mp hbt
    refine ⟨v,coeff.thenCall (push.checked (hp.2.2.trans measureLimit_le_nodeLimit)) ?_ ?_,?_⟩
    · intro M inst state after call
      simp only [plan.measures.dim_of_step,Lemma.Link.slice_at i hix,bind_ok,own,hbt,↓reduceIte,
        call,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      refine Eq.trans ?_ (Std.bind_pure (inst.MeasureBufferInst.term after (alloc.vec.Vec.new _) (x,w)))
      apply bind_continuations
      rintro ⟨(_|_),next⟩ <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · intro M inst state reason after call
      simp [plan.measures.dim_of_step,Lemma.Link.slice_at i hix,own,hbt,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    exact own_dim_spec x hxn hown k w hw1 hw2 v hvl
  · obtain ⟨pm, hpm⟩ : ∃ pm, P.measures[x.val]? = some pm := ⟨P.measures[x.val], by simp [hxn]⟩
    cases pm with
    | own => exact absurd (hb.mpr hpm) hbt
    | derived fs =>
      have hfl : fs.length < nameLimit := by
        have hmem : MeasureDecl.derived fs ∈ P.measures := List.mem_of_getElem? hpm
        exact hC _ hmem
      have := step_inner h hp k hk ids cur i x hix hcl hcur fs hpm hfl
        (alloc.vec.Vec.new (Usize × plan.measures.Wide)) 0#usize (by simp)
        (by simp [WDimOk, alloc.vec.Vec.new]) (by intro m; simp [wval, dsum, alloc.vec.Vec.new])
      obtain ⟨r,inner,hr1,hr2⟩ := this
      refine ⟨r,?_,hr1.mono ?_,fun m => by rw [hr2 m, ← dsum_full P k m fs x.val hpm]⟩
      · simp only [plan.measures.dim_of_step,Lemma.Link.slice_at i hix,bind_ok,own,hbt]
        exact inner
      calc fs.length * (2 ^ 31 * 2 ^ (63 * k)) ≤ 2 ^ 32 * (2 ^ 31 * 2 ^ (63 * k)) :=
            Nat.mul_le_mul_right _ (by unfold nameLimit at hfl; omega)
        _ = 2 ^ (63 * (k + 1)) := by rw [← pow_add, ← pow_add]; ring_nf

theorem dimension_prefix {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length)
    (hC : ∀ md ∈ P.measures, md.Counted) (k : Nat) (hk : k ≤ P.measures.length)
    (ids : Slice Usize) (cur : Slice Terms)
    (hcl : Closed P ids.val) (hlt : ∀ y ∈ ids.val, y.val < P.measures.length)
    (hcur : CurOk P P.measures.length k ids.val cur.val)
    (nx : alloc.vec.Vec Terms) (i : Usize)
    (hl : nx.val.length = ids.val.length) (hi : i.val ≤ ids.val.length)
    (hall : ∀ (i' : Nat) (x : Usize) (v : Terms), i' < i.val →
      ids.val[i']? = some x → nx.val[i']? = some v →
      WDimOk P.measures.length (2 ^ (63 * (k + 1))) v.val ∧ ∀ m, wval v.val m = P.dimFuel (k + 1) x.val m) :
    ∃ r, LocalRead (fun inst state =>
      plan.measures.dim_step_loop inst.MeasureBufferInst state rp ids cur nx i) r ∧
        CurOk P P.measures.length (k+1) ids.val r.val := by
  by_cases hlt2 : i.val < ids.val.length
  · have hl2 : i < Slice.len ids := by scalar_tac
    have hel : ids.val[i.val]? = some ids.val[i.val] := List.getElem?_eq_getElem hlt2
    obtain ⟨v,row,hv1,hv2⟩ := dim_of_step_spec h hp hC k hk ids cur i ids.val[i.val] hel hcl hlt hcur
    have hmax : ids.val.length ≤ Usize.max := ids.property
    have room : i.val < nx.val.length := by omega
    obtain ⟨i',inc,hi'⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := by simp
    rw [one] at hi'
    obtain ⟨r,tail,post⟩ := dimension_prefix h hp hC k hk ids cur hcl hlt hcur
      (nx.set i v) i' (by simp [alloc.vec.Vec.set_val_eq,hl]) (by omega) (by
        intro i2 x2 v2 hi2 hx2 hv2'
        rw [hi'] at hi2
        rw [alloc.vec.Vec.set_val_eq] at hv2'
        rcases Nat.lt_or_ge i2 i.val with hlt3 | hge
        · apply hall i2 x2 v2 hlt3 hx2
          rw [List.getElem?_set_ne (by omega)] at hv2'
          exact hv2'
        · have : i2 = i.val := by omega
          subst this
          rw [List.getElem?_set_self room,Option.some.injEq] at hv2'
          rw [hel] at hx2
          have hx3 : x2 = ids.val[i.val] := (Option.some.inj hx2).symm
          rw [← hv2', hx3]
          exact ⟨hv1, hv2⟩)
    refine ⟨r,row.thenCall tail ?_ ?_,post⟩
    · intro M inst state after call
      unfold plan.measures.dim_step_loop
      rw [loop.eq_def]
      simp only [plan.measures.dim_step_loop.body,hl2,↓reduceIte,call,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,inc]
      rw [alloc.vec.Vec.index_mut_slice_index,vec_idx_mut i (List.getElem?_eq_getElem room) (v := nx)]
      simp only [bind_ok,uncurry]
    · intro M inst state reason after denied
      unfold plan.measures.dim_step_loop
      rw [loop.eq_def]
      simp [plan.measures.dim_step_loop.body,hl2,denied,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
  · have hl2 : ¬ i < Slice.len ids := by scalar_tac
    refine ⟨nx,Checks.constant _ ?_,hl,?_⟩
    · intro M inst state
      unfold plan.measures.dim_step_loop
      rw [loop.eq_def]
      simp [plan.measures.dim_step_loop.body,hl2]
    · intro i2 x2 v2 hx2 hv2
      exact hall i2 x2 v2 (by have := (List.getElem?_eq_some_iff.mp hx2).1; omega) hx2 hv2
termination_by ids.val.length - i.val
decreasing_by omega

theorem dim_step_spec {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hp : DimRoom P.measures.length)
    (hC : ∀ md ∈ P.measures, md.Counted) (k : Nat) (hk : k ≤ P.measures.length)
    (ids : Slice Usize) (cur : Slice Terms)
    (hcl : Closed P ids.val) (hlt : ∀ y ∈ ids.val, y.val < P.measures.length)
    (scratch : alloc.vec.Vec Terms) (capacity : scratch.val.length = ids.val.length)
    (hcur : CurOk P P.measures.length k ids.val cur.val) :
    ∃ r, LocalRead (fun inst state => plan.measures.dim_step inst.MeasureBufferInst state rp ids cur scratch) r ∧
      CurOk P P.measures.length (k + 1) ids.val r.val :=
  dimension_prefix h hp hC k hk ids cur hcl hlt hcur scratch 0#usize capacity (by simp)
    (by intro i' x v hi'; simp at hi')

end Lemma.Link.Meas
