module
public import Proofs.Steps.GivenShapeDim
public import Proofs.Steps.GivenContext

/-! `measure_exponents` and `units_ok`, the loops over the factors of an amount. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gs_measure_exponents_loop (fs : Slice eval.request.ReqFactor)
    (v : alloc.vec.Vec (Usize × I64)) (i : Usize) (hi : i.val ≤ fs.val.length)
    (hv : v.val = (fs.val.take i.val).map fun f => (f.measure, f.exponent)) :
    eval.given.measure_exponents_loop fs v i
      ⦃ r => r.val = fs.val.map fun f => (f.measure, f.exponent) ⦄ := by
  unfold eval.given.measure_exponents_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I64) × Usize) => fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧
      q.1.val = (fs.val.take q.2.val).map fun f => (f.measure, f.exponent))
  · rintro ⟨w, j⟩ ⟨hj, hw⟩
    simp only at hj hw ⊢
    unfold eval.given.measure_exponents_loop.body
    by_cases h2 : j.val < fs.val.length
    · have h3 : j < Slice.len fs := by simp [Slice.len]; scalar_tac
      simp only [h3, ↓reduceIte]
      step as ⟨rf, hrf⟩
      have hlen : w.val.length < Usize.max := by
        rw [hw]; simp; scalar_tac
      step as ⟨w1, hw1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hw1, hw, hrf, hj1, List.take_add_one, List.getElem?_eq_getElem h2, List.map_append]
      rfl
    · have h3 : ¬ j < Slice.len fs := by simp [Slice.len]; omega
      simp only [h3, ↓reduceIte, spec_ok]
      rw [hw, List.take_of_length_le (by omega)]
  · exact ⟨hi, hv⟩

theorem gs_measure_exponents (fs : Slice eval.request.ReqFactor) :
    eval.given.measure_exponents fs
      ⦃ r => r.val = fs.val.map fun f => (f.measure, f.exponent) ⦄ := by
  unfold eval.given.measure_exponents
  exact gs_measure_exponents_loop fs _ 0#usize (by simp) (by simp [alloc.vec.Vec.new])

/-- A unit of an amount exists, is at an instance site and ranks lower than the member
(the units clause of `Shape.amount`). -/
def UnitOk (c : Ctx) (d l : Nat) (f : Key × Nat × Nat × Int) : Prop :=
  ∃ dd e, c.evidence.site f.1 = some dd ∧
    (c.prog.definitions[dd]?).bind (·.size f.2.1 f.2.2.1) = some e ∧
    c.evidence.unit dd f.2.1 f.2.2.1 < c.evidence.member d l

theorem gs_units_ok_loop (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    (s : eval.given.Sup) (d l : Nat) (hd : s.definition.val = d) (hl : s.label.val = l)
    (hm : ∃ D m, c.prog.definitions[d]? = some D ∧ D.member l = some m)
    (fs : Slice eval.request.ReqFactor) (fl : List (Key × Nat × Nat × Int))
    (hfs : List.Forall₂ (ReqFactorRep heap) fs.val fl)
    {known : eval.given.KnownPaths} {F : Prop} {rv : ReqVal}
    (hK : KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) F known rv)
    (hnames : ∀ f ∈ fl, rv.NamesPath f.1) (ok1 : Bool) (i : Usize)
    (hi : i.val ≤ fs.val.length)
    (hok : ok1 = true ↔ ∀ k f, k < i.val → fl[k]? = some f → UnitOk c d l f) :
    eval.given.units_ok_loop ctx.program ctx.annotations ctx.tables ctx.request known s fs ok1 i
      ⦃ b => b = true ↔ ∀ f ∈ fl, UnitOk c d l f ⦄ := by
  have hlen := hfs.length_eq
  unfold eval.given.units_ok_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.given.Sup × Bool × Usize) => fs.val.length - q.2.2.val)
    (inv := fun q => q.1 = s ∧ q.2.2.val ≤ fs.val.length ∧
      (q.2.1 = true ↔ ∀ k f, k < q.2.2.val → fl[k]? = some f → UnitOk c d l f))
  · rintro ⟨s0, o, j⟩ ⟨rfl, hj, ho⟩
    simp only at hj ho ⊢
    unfold eval.given.units_ok_loop.body
    by_cases h1 : o = true
    · simp only [h1, ↓reduceIte]
      have hall := ho.mp h1
      by_cases h2 : j.val < fs.val.length
      · have h3 : j < Slice.len fs := by simp [Slice.len]; scalar_tac
        simp only [h3, ↓reduceIte]
        step as ⟨rf, hrf⟩
        obtain ⟨f, hfj, hrfr⟩ : ∃ f, fl[j.val]? = some f ∧
            ReqFactorRep heap rf f := by
          have := given_forall₂_getElem? hfs j.val
          rw [List.getElem?_eq_getElem h2] at this
          cases hq : fl[j.val]? with
          | none => rw [hq] at this; simp at this
          | some f => rw [hq] at this; exact ⟨f, rfl, by rw [hrf]; exact this⟩
        obtain ⟨i3, hi3, hi3v⟩ : ∃ i3, j + 1#usize = ok i3 ∧ i3.val = j.val + 1 := by
          obtain ⟨i3, hi3, hv⟩ := spec_imp_exists (Usize.add_spec (x := j) (y := 1#usize)
            (by scalar_tac))
          exact ⟨i3, hi3, by simpa using hv⟩
        have fin : ∀ ok2 : Bool, (ok2 = true ↔ UnitOk c d l f) →
            s0 = s0 ∧ i3.val ≤ fs.val.length ∧
              (ok2 = true ↔ ∀ k f', k < i3.val → fl[k]? = some f' → UnitOk c d l f') ∧
              fs.val.length - i3.val < fs.val.length - j.val := by
          intro ok2 hok2
          refine ⟨rfl, by omega, ?_, by omega⟩
          rw [hok2]
          constructor
          · intro h k y hk hky
            by_cases hkj : k = j.val
            · subst hkj
              rw [hfj] at hky
              cases hky
              exact h
            · exact hall k y (by omega) hky
          · intro h
            exact h j.val f (by omega) hfj
        obtain ⟨kp, hof, -, -, hsite, -⟩ := gs_known_of hE.2.1.2.2.1 hK hrfr.1
          (hnames f (List.mem_of_getElem? hfj))
        rw [hof]
        simp only [bind_ok]
        cases ho0 : kp.site with
        | none =>
          have ho : c.evidence.site f.1 = none := by rw [ho0] at hsite; exact hsite
          simp only [bind_ok, hi3]
          refine (spec_ok _).mpr ?_
          refine fin false ?_
          simp only [Bool.false_eq_true, false_iff, UnitOk]
          rintro ⟨dd, e, h, -⟩
          rw [ho] at h
          cases h
        | some dd =>
          have ho : c.evidence.site f.1 = some dd.val := by rw [ho0] at hsite; exact hsite
          have hsz := hSizeRow ctx heap c memo es dd rf.measure rf.unit hE
          step with hsz as ⟨o1, ho1⟩
          simp only at hd hl
          have hm1 : rf.measure.val = f.2.1 := hrfr.2.1.1
          have hu1 : rf.unit.val = f.2.2.1 := hrfr.2.2.1.1
          have ho' : c.evidence.site f.1 = some dd.val := ho
          by_cases hs : o1.isSome = true
          · simp only [hs, ↓reduceIte]
            obtain ⟨e, he⟩ := ho1.mp hs
            have hur := hUnitRank ctx heap c memo es dd rf.measure rf.unit hE ⟨e, he⟩
            step with hur as ⟨i2, hi2⟩
            have hmr := hMemberRank ctx heap c memo es s0.definition s0.label hE
              (by rw [hd, hl]; exact hm)
            step with hmr as ⟨i4, hi4⟩
            simp only [bind_ok, hi3]
            refine (spec_ok _).mpr ?_
            refine fin _ ?_
            have hi2' : i2.val = c.evidence.unit dd.val f.2.1 f.2.2.1 := by rw [hi2, hm1, hu1]
            have hi4' : i4.val = c.evidence.member d l := by rw [hi4, hd, hl]
            simp only [decide_eq_true_eq, UScalar.lt_equiv, hi2', hi4', UnitOk]
            constructor
            · intro h
              exact ⟨dd.val, e, ho', by rw [← hm1, ← hu1]; exact he, h⟩
            · rintro ⟨dd', e', hs', he', hlt⟩
              rw [ho'] at hs'
              cases hs'
              exact hlt
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, bind_ok, hi3]
            refine (spec_ok _).mpr ?_
            refine fin false ?_
            simp only [Bool.false_eq_true, false_iff, UnitOk]
            rintro ⟨dd', e', hs', he', -⟩
            rw [ho'] at hs'
            cases hs'
            exact hs (ho1.mpr ⟨e', by rw [hm1, hu1]; exact he'⟩)
      · have h3 : ¬ j < Slice.len fs := by simp [Slice.len]; omega
        simp only [h3, ↓reduceIte, spec_ok, true_iff]
        intro f hf
        obtain ⟨k, hkf⟩ := List.mem_iff_getElem?.mp hf
        exact hall k f (by have := (List.getElem?_eq_some_iff.mp hkf).1; omega) hkf
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, spec_ok]
      constructor
      · intro h; exact absurd h (by simp)
      · intro h
        exfalso
        apply h1
        rw [ho]
        intro k f _ hkf
        exact h f (List.mem_iff_getElem?.mpr ⟨k, hkf⟩)
  · exact ⟨rfl, hi, hok⟩

theorem gs_units_ok (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    (s : eval.given.Sup) (d l : Nat) (hd : s.definition.val = d) (hl : s.label.val = l)
    (hm : ∃ D m, c.prog.definitions[d]? = some D ∧ D.member l = some m)
    (fs : Slice eval.request.ReqFactor) (fl : List (Key × Nat × Nat × Int))
    (hfs : List.Forall₂ (ReqFactorRep heap) fs.val fl)
    {known : eval.given.KnownPaths} {F : Prop} {rv : ReqVal}
    (hK : KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) F known rv)
    (hnames : ∀ f ∈ fl, rv.NamesPath f.1) :
    eval.given.units_ok ctx known s fs ⦃ b => b = true ↔ ∀ f ∈ fl, UnitOk c d l f ⦄ := by
  unfold eval.given.units_ok
  exact gs_units_ok_loop hSizeRow hUnitRank hMemberRank hE s d l hd hl hm fs fl hfs hK hnames true
    0#usize (by simp) (by simp)

end Lemma.Link
