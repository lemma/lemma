module
public import Proofs.Steps.GivenShapeInv
public import Proofs.Steps.GivenMemo

/-! The test of an amount in `shape_leaf`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem gs_amount_chain (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank) (hFD : GvFactorsDim)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    (s : eval.given.Sup) (d l : Nat) (hd : s.definition.val = d) (hl : s.label.val = l)
    (hm : ∃ D m, c.prog.definitions[d]? = some D ∧ D.member l = some m)
    (n : math.rationals.Rational) (fs : alloc.vec.Vec eval.request.ReqFactor)
    (dim : alloc.vec.Vec (Usize × I64)) (D : Dimension) (hdim : DimRep dim D)
    (fl : List (Key × Nat × Nat × Int)) (hn : Rational.Wf n)
    (hfs : List.Forall₂ (ReqFactorRep heap) fs.val fl)
    (hflen : fl.length < nameLimit)
    {known : eval.given.KnownPaths} {F : Prop} {rv : ReqVal}
    (hK : KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) F known rv)
    (hnames : ∀ f ∈ fl, rv.NamesPath f.1) :
    ∃ b, (do
      let b ← math.rationals.fits n
      if b then do
        let b1 ← alloc.vec.Vec.is_empty fs
        if b1 then ok false
        else do
          let s1 := alloc.vec.Vec.deref fs
          let b2 ← eval.given.units_ok ctx known s s1
          if b2 then do
            let s2 := alloc.vec.Vec.deref fs
            let v ← eval.given.measure_exponents s2
            let s3 := alloc.vec.Vec.deref v
            let v1 ← eval.context.Ctx.factors_dimension ctx s3
            let s4 := alloc.vec.Vec.deref v1
            let s5 := alloc.vec.Vec.deref dim
            eval.context.same_wide_dimension s4 s5
          else ok false
      else ok false) = ok b ∧
    (b = true ↔ Fits (Rational.toQ n) ∧ fl ≠ [] ∧ (∀ f ∈ fl, UnitOk c d l f) ∧
      c.prog.factorsDim fl = D) := by
  obtain ⟨bf, hbf, hfits⟩ := rationals_fits_ok hn
  rw [hbf]
  simp only [bind_ok]
  by_cases hF : bf = true
  · simp only [hF, ↓reduceIte]
    have hfit := hfits.mp hF
    have hlen := hfs.length_eq
    have hemp : alloc.vec.Vec.is_empty fs = ok (decide (fs.length = 0)) := rfl
    rw [hemp]
    simp only [bind_ok]
    by_cases hz : fs.length = 0
    · have hfl : fl = [] := List.length_eq_zero_iff.mp (by rw [← hlen]; exact hz)
      refine ⟨false, by simp [hz], ?_⟩
      simp [hfl]
    · have hfl : fl ≠ [] := by
        intro h
        apply hz
        have : fs.val.length = 0 := by rw [hlen, h]; rfl
        exact this
      simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b2, hb2, hu⟩ := spec_imp_exists
        (gs_units_ok hSizeRow hUnitRank hMemberRank hE s d l hd hl hm
          (alloc.vec.Vec.deref fs) fl (by rw [deref_val]; exact hfs) hK hnames)
      rw [hb2]
      simp only [bind_ok]
      by_cases hb : b2 = true
      · simp only [hb, ↓reduceIte]
        obtain ⟨v, hv, hvv⟩ := spec_imp_exists (gs_measure_exponents (alloc.vec.Vec.deref fs))
        rw [hv]
        simp only [bind_ok]
        have hfd := hFD ctx heap c memo es (alloc.vec.Vec.deref v) fl hE hflen (by
          rw [deref_val, hvv, deref_val, List.forall₂_map_left_iff]
          refine List.Forall₂.imp ?_ hfs
          intro f g hfg
          exact ⟨hfg.2.1, hfg.2.2.2⟩)
        obtain ⟨v1, hv1, hwd⟩ := spec_imp_exists hfd
        rw [hv1]
        simp only [bind_ok]
        obtain ⟨r, hr, hrb⟩ := spec_imp_exists
          (gs_same_wide (alloc.vec.Vec.deref v1) (alloc.vec.Vec.deref dim) _ D (by rw [deref_val]; exact hwd) (by rw [deref_val]; exact hdim))
        refine ⟨r, hr, ?_⟩
        rw [hrb]
        exact ⟨fun h => ⟨hfit, hfl, hu.mp hb, h⟩, fun h => h.2.2.2⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro h
        exact hb (hu.mpr h.2.2.1)
  · refine ⟨false, ?_, ?_⟩
    · simp [hF]
    · simp only [hfits, Bool.false_eq_true, false_iff] at hF ⊢
      tauto

end Lemma.Link
