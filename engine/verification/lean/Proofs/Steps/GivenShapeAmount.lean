module
public import Proofs.Steps.GivenShapeInv
public import Proofs.Steps.GivenMemo

/-! The test of an amount in `shape_leaf`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir F1

theorem gs_amount_chain (hSizeRow : GvSizeRow) (hUnitRank : GvUnitRank)
    (hMemberRank : GvMemberRank)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnvCore ctx heap c memo es)
    (s : eval.given.Sup) (d l : Nat) (hd : s.definition.val = d) (hl : s.label.val = l)
    (hm : ∃ D m, c.prog.definitions[d]? = some D ∧ D.member l = some m)
    (n : math.rationals.Rational) (fs : alloc.vec.Vec eval.request.ReqFactor)
    (dim : alloc.vec.Vec (Usize × I64)) (D : Dimension) (hdim : DimRep dim D)
    (fl : List (Key × Nat × Nat × Int)) (hn : Rational.Wf n)
    (hfs : List.Forall₂ (ReqFactorRep heap) fs.val fl)
    {known : eval.given.KnownPaths} {F : Prop} {rv : ReqVal}
    (hK : KnownRep ctx.program.exprs.nodes.val heap c (Memo.ofEntries es) F known rv)
    (hnames : ∀ f ∈ fl, rv.NamesPath f.1) :
    ∃ b, DimCall c.prog (fun inst state =>
      eval.given.try_shape_leaf inst ctx known s (.Measure (.Dimension dim)) (.Amount n fs) state)
      b (fl.length ≤ stepRoom) ∧
    (b = true ↔ Fits (Rational.toQ n) ∧ fl ≠ [] ∧ (∀ f ∈ fl, UnitOk c d l f) ∧
      c.prog.factorsDim fl = D) := by
  obtain ⟨bf, hbf, hfits⟩ := rationals_fits_ok hn
  by_cases hF : bf = true
  · have hfit := hfits.mp hF
    have hlen := hfs.length_eq
    have hemp : alloc.vec.Vec.is_empty fs = ok (decide (fs.length = 0)) := rfl
    by_cases hz : fs.length = 0
    · have hfl : fl = [] := List.length_eq_zero_iff.mp (by rw [← hlen]; exact hz)
      refine ⟨false, .constant false (by intros; simp [eval.given.try_shape_leaf,hbf,hF,hemp,hz]), ?_⟩
      simp [hfl]
    · have hfl : fl ≠ [] := by
        intro h
        apply hz
        have : fs.val.length = 0 := by rw [hlen, h]; rfl
        exact this
      obtain ⟨b2, hb2, hu⟩ := spec_imp_exists
        (gs_units_ok hSizeRow hUnitRank hMemberRank hE s d l hd hl hm
          (alloc.vec.Vec.deref fs) fl (by rw [deref_val]; exact hfs) hK hnames)
      by_cases hb : b2 = true
      · obtain ⟨v,read,hvv⟩ := gs_measure_exponents_checked c.prog (alloc.vec.Vec.deref fs)
        obtain ⟨hrep,hP,space,hM⟩ := envParts hE
        obtain ⟨v1,wide,hwd,-⟩ := factors_dimension_checked hrep hP space hM
          (alloc.vec.Vec.deref v) fl (by
            rw [deref_val, hvv, deref_val, List.forall₂_map_left_iff]
            refine List.Forall₂.imp ?_ hfs
            intro f g hfg
            exact ⟨hfg.2.1, hfg.2.2.2⟩)
        obtain ⟨r, hr, hrb⟩ := spec_imp_exists
          (gs_same_wide (alloc.vec.Vec.deref v1) (alloc.vec.Vec.deref dim) _ D
            (by rw [deref_val]; exact hwd) (by rw [deref_val]; exact hdim))
        refine ⟨r,?_,?_⟩
        · refine (read.restrict (by rw [deref_val,hlen]; exact id)).pair
            (wide.restrict (fun _ => trivial)) (DimCall.pure r) ?_ ?_ ?_
          · intro M inst state mid final project compute
            simp [eval.given.try_shape_leaf,hbf,hF,hemp,hz,hb2,hb,project,compute,hr,uncurry,
              core.result.Result.Insts.CoreOpsTry.branch]
          · intro M inst state reason mid project
            simp [eval.given.try_shape_leaf,hbf,hF,hemp,hz,hb2,hb,project,uncurry,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
          · intro M inst state mid reason final project compute
            simp [eval.given.try_shape_leaf,hbf,hF,hemp,hz,hb2,hb,project,compute,uncurry,
              core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
        · rw [hrb]
          exact ⟨fun h => ⟨hfit, hfl, hu.mp hb, h⟩, fun h => h.2.2.2⟩
      · refine ⟨false, .constant false (by intros; simp [eval.given.try_shape_leaf,hbf,hF,hemp,hz,hb2,hb]), ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        intro h
        exact hb (hu.mpr h.2.2.1)
  · refine ⟨false, ?_, ?_⟩
    · exact .constant false (by intros; simp [eval.given.try_shape_leaf,hbf,hF])
    · simp only [hfits, Bool.false_eq_true, false_iff] at hF ⊢
      tauto

end Lemma.Link
