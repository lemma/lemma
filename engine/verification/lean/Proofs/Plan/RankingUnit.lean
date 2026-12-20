module
public import Proofs.Plan.RankingRules

/-! `unit_ranks_ok` of `engine/src/core/plan/ranking.rs`: the rule `unit`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The sets of definitions that the instances of the factors are of, what `Ranked.unit` asks of
one factor: the instance has a least type whose definitions are `s`, and the units are below `rank`
in every definition of `s`. -/
def rkUnitCond (P : Program) (Γ : Scope) (A : Annotations) (rank : Nat)
    (f : Expr × Nat × Nat × Int) : Prop :=
  ∃ s, (∃ E, Typed.Least P Γ f.1 (.elem E) ∧ E.instDefs = some s) ∧
    ∀ d ∈ s, A.unitRank d f.2.1 f.2.2.1 < rank

theorem rk_unit_ranks_ok (hL : Decide.leastType) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} {Γ : Scope}
    (item : plan.ranking.Item) (env : RkEnv rp ra P A item.scope Γ) (hAll : AnnRepAll ra A)
    (x : Ann) (hx : AnnRefRep ra item.ann x) (fs : Slice ir.program.Factor)
    (fl : List (Expr × Nat × Nat × Int)) (hF : FactorsRep rp.exprs.nodes.val fs.val fl)
    (hfe : ∀ f ∈ fl, ∃ a : Ann, Ann.Fits a f.1 ∧ a.size < nameLimit)
    (hbn : Γ.binders.length < nameLimit) :
    plan.ranking.unit_ranks_ok rp ra item fs ⦃ r =>
      r = true ↔ ∀ f ∈ fl, rkUnitCond P Γ A x.rank f ⦄ := by
  unfold plan.ranking.unit_ranks_ok
  obtain ⟨rk, hrk, hrkv⟩ := hx.rank
  rw [hrk]
  simp only [bind_ok]
  unfold plan.ranking.unit_ranks_ok_loop
  have hl := scopeA_factors_length hF
  have h := scopeA_all_loop (n := fs.val.length)
    (plan.ranking.unit_ranks_ok_loop.body rp ra item.scope fs rk)
    (P := fun j => ∀ f, fl[j]? = some f → rkUnitCond P Γ A x.rank f) ?_ ?_ 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    constructor
    · intro hall f hf
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
      exact hall j (by simp) (by omega) _ (by simp [hj])
    · intro hall j _ hj f hf
      exact hall f (List.mem_of_getElem? hf)
  · intro i hi
    unfold plan.ranking.unit_ranks_ok_loop.body
    have hlt : i < Slice.len fs := by simpa [Slice.len, UScalar.lt_equiv] using hi
    simp only [hlt, ite_true]
    obtain ⟨f, hf⟩ : ∃ f, fs.val[i.val]? = some f := ⟨_, List.getElem?_eq_getElem hi⟩
    rw [slice_at i hf]
    simp only [bind_ok]
    obtain ⟨xf, hxf, he, hm, hu⟩ := scopeA_factors_get hF (j := i.val) (f := f) hf
    obtain ⟨o, ho, hmatch⟩ := hL rp ra P A item.scope f.instance Γ xf.1 env.inp env.scopeWF env.rep he
      (hfe xf (List.mem_of_getElem? hxf)) hbn
    rw [ho]
    simp only [bind_ok]
    have hmv := hm.1
    have huv := hu.1
    have hfl : fl[i.val]? = some xf := hxf
    have hcond : (∀ f', fl[i.val]? = some f' → rkUnitCond P Γ A x.rank f') ↔
        rkUnitCond P Γ A x.rank xf := by
      constructor
      · intro h; exact h xf hfl
      · intro h f' hf'; rw [hfl] at hf'; obtain rfl := Option.some.inj hf'; exact h
    cases o with
    | none =>
      simp only [plan.ranking.instance_set, bind_ok, spec_ok]
      refine ⟨trivial, fun h => ?_⟩
      obtain ⟨s, ⟨E, hE, -⟩, -⟩ := hcond.mp h
      exact hmatch _ hE.1
    | some t =>
      obtain ⟨T, hT, hleast⟩ := hmatch
      have hinst := rk_instance_set (some t) (some T) (Or.inr ⟨t, T, rfl, rfl, hT⟩)
      step with hinst as ⟨o1, ho1⟩
      have hw := rkP_unit_witness (K := fun s => ∀ d ∈ s, A.unitRank d xf.2.1 xf.2.2.1 < x.rank)
        hleast
      cases o1 with
      | none =>
        simp only [spec_ok]
        refine ⟨trivial, fun h => ?_⟩
        obtain ⟨s, hs, hk⟩ := hcond.mp h
        obtain ⟨s0, hs0, -⟩ := hw.mp ⟨s, hs, hk⟩
        simp [hs0] at ho1
      | some ss =>
        obtain ⟨S, hS, hSrep⟩ := ho1
        simp only [Option.bind_some] at hS
        have hub := rk_unit_set_below (A := A) hAll (alloc.vec.Vec.deref ss) f.measure f.unit rk
        step with hub as ⟨b, hb⟩
        have hbS : (∀ y ∈ ss.val, A.unitRank y.val f.measure.val f.unit.val < rk.val) ↔
            ∀ d ∈ S, A.unitRank d xf.2.1 xf.2.2.1 < x.rank := by
          rw [hmv, huv, hrkv]
          constructor
          · intro h d hd
            have : d ∈ ids ss := by rw [hSrep.2.2] at hd; simpa using hd
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp this
            exact h y hy
          · intro h y hy
            apply h
            rw [hSrep.2.2]
            simp only [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, rfl⟩
        have hbiff : b = true ↔ ∀ d ∈ S, A.unitRank d xf.2.1 xf.2.2.1 < x.rank := by
          rw [hb, ← hbS]; simp
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
          refine ⟨trivial, fun h => ?_⟩
          obtain ⟨s, hs, hk⟩ := hcond.mp h
          obtain ⟨s0, hs0, hk0⟩ := hw.mp ⟨s, hs, hk⟩
          rw [hS] at hs0
          obtain rfl := Option.some.inj hs0
          exact (hbiff.not.mp (by simp)) hk0
        | true =>
          simp only [↓reduceIte]
          have : i.val + 1 ≤ Usize.max := by have := fs.property; omega
          step as ⟨i2, hi2⟩
          refine ⟨hi2, hcond.mpr ?_⟩
          exact hw.mpr ⟨S, hS, hbiff.mp rfl⟩
  · intro i hi
    unfold plan.ranking.unit_ranks_ok_loop.body
    have : ¬ i < Slice.len fs := by simp [Slice.len, UScalar.lt_equiv, hi]
    simp [this]

end Lemma.Link
