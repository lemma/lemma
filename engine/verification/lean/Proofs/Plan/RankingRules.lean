module
public import Proofs.Plan.RankingApply
public import Proofs.Plan.TypesElems
public import Proofs.Plan.TypesClone

/-! The loops of `engine/src/core/plan/ranking.rs` for the rules `unit`, `keyed` and `project`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem rk_unit_set_below {ra : ir.annotations.Annotations} {A : Annotations}
    (hAll : AnnRepAll ra A) (ss : Slice Usize) (m u rank : Usize) :
    plan.ranking.unit_set_below ra ss m u rank ⦃ r =>
      r = true ↔ ∀ y ∈ ss.val, A.unitRank y.val m.val u.val < rank.val ⦄ := by
  unfold plan.ranking.unit_set_below plan.ranking.unit_set_below_loop
  have h := scopeA_all_loop (n := ss.val.length) (plan.ranking.unit_set_below_loop.body ra ss m u rank)
    (P := fun j => ∀ y, ss.val[j]? = some y → A.unitRank y.val m.val u.val < rank.val) ?_ ?_ 0#usize
    (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    constructor
    · intro hall y hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact hall j (by simp) hj _ (by simp [hj])
    · intro hall j _ hj y hy
      exact hall y (List.mem_of_getElem? hy)
  · intro i hi
    unfold plan.ranking.unit_set_below_loop.body
    have hlt : i < Slice.len ss := by simpa [Slice.len, UScalar.lt_equiv] using hi
    simp only [hlt, ite_true]
    obtain ⟨y, hy⟩ : ∃ y, ss.val[i.val]? = some y := ⟨_, List.getElem?_eq_getElem hi⟩
    rw [slice_at i hy]
    simp only [bind_ok]
    have hur := rk_unit_rank hAll y m u
    step with hur as ⟨i2, hi2⟩
    by_cases hge : i2 ≥ rank
    · simp only [hge, ↓reduceIte, spec_ok]
      refine ⟨trivial, fun h => ?_⟩
      have := h y hy
      have hge' : i2.val ≥ rank.val := by simpa [UScalar.le_equiv] using hge
      omega
    · simp only [hge, ↓reduceIte]
      have : i.val + 1 ≤ Usize.max := by have := ss.property; omega
      step as ⟨i3, hi3⟩
      refine ⟨hi3, fun y' hy' => ?_⟩
      rw [hy] at hy'
      obtain rfl := Option.some.inj hy'
      have hge' : ¬ i2.val ≥ rank.val := by simpa [UScalar.le_equiv] using hge
      omega
  · intro i hi
    unfold plan.ranking.unit_set_below_loop.body
    have : ¬ i < Slice.len ss := by simp [Slice.len, UScalar.lt_equiv, hi]
    simp [this]

theorem rk_forall₂_nat {l : List Usize} {m : List Nat} (h : List.Forall₂ NatRep l m)
    (Q : Nat → Prop) : (∀ x ∈ l, Q x.val) ↔ ∀ n ∈ m, Q n := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    simp only [List.mem_cons, forall_eq_or_imp, ih, hr.1]

/-- The keys of a definition have a member of a rank below `rank`. -/
theorem rk_keys_below {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hP : ProgramRep rp P) (hAll : AnnRepAll ra A) (d rank : Usize) :
    plan.ranking.keys_below rp ra d rank ⦃ r =>
      r = true ↔ ∀ D, P.definitions[d.val]? = some D → ∀ k ∈ D.key,
        (A.member d.val k).rank < rank.val ⦄ := by
  unfold plan.ranking.keys_below
  have hlen := hP.1.length_eq
  by_cases hge : d ≥ alloc.vec.Vec.len rp.definitions
  · simp only [hge, ite_true, spec_ok]
    have : P.definitions[d.val]? = none := by
      apply List.getElem?_eq_none
      have : d.val ≥ rp.definitions.val.length := by simpa [UScalar.le_equiv] using hge
      omega
    simp [this]
  · simp only [hge, ite_false]
    have hlt : d.val < rp.definitions.val.length := by
      have : ¬ d.val ≥ rp.definitions.val.length := by simpa [UScalar.le_equiv] using hge
      omega
    have hD : DefRep rp.exprs.nodes.val (rp.definitions.val[d.val]'hlt)
        (P.definitions[d.val]'(by omega)) := forall₂_getElem hP.1 hlt (by omega)
    set D' := rp.definitions.val[d.val]'hlt with hD'
    unfold plan.ranking.keys_below_loop
    have h := scopeA_all_loop (n := D'.key.val.length)
      (plan.ranking.keys_below_loop.body rp.definitions ra d rank)
      (P := fun j => ∀ key, D'.key.val[j]? = some key → (A.member d.val key.val).rank < rank.val)
      ?_ ?_ 0#usize (by simp)
    · refine spec_mono h ?_
      intro r hr
      rw [hr]
      have hkey := rk_forall₂_nat hD.2.1 (fun k => (A.member d.val k).rank < rank.val)
      constructor
      · intro hall D2 hD2 k hk
        have : D2 = P.definitions[d.val]'(by omega) := by
          rw [List.getElem?_eq_getElem (by omega)] at hD2; exact (Option.some.inj hD2).symm
        subst this
        refine hkey.mp (fun key hkey' => ?_) k hk
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hkey'
        exact hall j (by simp) hj _ (by simp [hj])
      · intro hall j _ hj key hkey'
        have := hall _ (List.getElem?_eq_getElem (by omega)) 
        have hall' := hkey.mpr (fun k hk => hall _ (List.getElem?_eq_getElem (by omega)) k hk)
        exact hall' key (List.mem_of_getElem? hkey')
    · intro k hk
      unfold plan.ranking.keys_below_loop.body
      have hdv : rp.definitions.val[d.val]? = some D' := List.getElem?_eq_getElem hlt
      rw [alloc.vec.Vec.index_slice_index, vec_idx d hdv]
      simp only [bind_ok]
      have hlt2 : k < alloc.vec.Vec.len D'.key := (vec_len_lt D'.key k).mpr hk
      simp only [hlt2, ite_true]
      obtain ⟨key, hkey⟩ : ∃ key, D'.key.val[k.val]? = some key := ⟨_, List.getElem?_eq_getElem hk⟩
      rw [alloc.vec.Vec.index_slice_index, vec_idx k hkey]
      simp only [bind_ok]
      have hm := rk_member_ann hAll d key
      step with hm as ⟨ar, har⟩
      obtain ⟨i1, hi1, hi1v⟩ := har.rank
      rw [hi1]
      simp only [bind_ok]
      by_cases hge2 : i1 ≥ rank
      · simp only [hge2, ↓reduceIte, spec_ok]
        refine ⟨trivial, fun h => ?_⟩
        have := h key hkey
        have : i1.val ≥ rank.val := by simpa [UScalar.le_equiv] using hge2
        omega
      · simp only [hge2, ↓reduceIte]
        have : k.val + 1 ≤ Usize.max := by have := D'.key.property; omega
        step as ⟨k1, hk1⟩
        refine ⟨hk1, fun key' hkey' => ?_⟩
        rw [hkey] at hkey'
        obtain rfl := Option.some.inj hkey'
        have : ¬ i1.val ≥ rank.val := by simpa [UScalar.le_equiv] using hge2
        omega
    · intro k hk
      unfold plan.ranking.keys_below_loop.body
      have hdv : rp.definitions.val[d.val]? = some D' := List.getElem?_eq_getElem hlt
      rw [alloc.vec.Vec.index_slice_index, vec_idx d hdv]
      simp only [bind_ok]
      have : ¬ k < alloc.vec.Vec.len D'.key := by
        intro h; have := (vec_len_lt D'.key k).mp h; omega
      simp [this]

theorem rk_key_ranks_ok {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program}
    {A : Annotations} (hP : ProgramRep rp P) (hAll : AnnRepAll ra A) (s : Slice Usize)
    (rank : Usize) :
    plan.ranking.key_ranks_ok rp ra s rank ⦃ r =>
      r = true ↔ ∀ y ∈ s.val, ∀ D, P.definitions[y.val]? = some D → ∀ k ∈ D.key,
        (A.member y.val k).rank < rank.val ⦄ := by
  unfold plan.ranking.key_ranks_ok plan.ranking.key_ranks_ok_loop
  have h := scopeA_all_loop (n := s.val.length) (plan.ranking.key_ranks_ok_loop.body rp ra s rank)
    (P := fun j => ∀ y, s.val[j]? = some y → ∀ D, P.definitions[y.val]? = some D → ∀ k ∈ D.key,
        (A.member y.val k).rank < rank.val) ?_ ?_ 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    constructor
    · intro hall y hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact hall j (by simp) hj _ (by simp [hj])
    · intro hall j _ hj y hy
      exact hall y (List.mem_of_getElem? hy)
  · intro i hi
    unfold plan.ranking.key_ranks_ok_loop.body
    have hlt : i < Slice.len s := by simpa [Slice.len, UScalar.lt_equiv] using hi
    simp only [hlt, ite_true]
    obtain ⟨y, hy⟩ : ∃ y, s.val[i.val]? = some y := ⟨_, List.getElem?_eq_getElem hi⟩
    rw [slice_at i hy]
    simp only [bind_ok]
    have hk := rk_keys_below hP hAll y rank
    step with hk as ⟨b, hb⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨trivial, fun h => ?_⟩
      exact (hb.not.mp (by simp)) (h y hy)
    | true =>
      simp only [↓reduceIte]
      have : i.val + 1 ≤ Usize.max := by have := s.property; omega
      step as ⟨i3, hi3⟩
      refine ⟨hi3, fun y' hy' => ?_⟩
      rw [hy] at hy'
      obtain rfl := Option.some.inj hy'
      exact hb.mp rfl
  · intro i hi
    unfold plan.ranking.key_ranks_ok_loop.body
    have : ¬ i < Slice.len s := by simp [Slice.len, UScalar.lt_equiv, hi]
    simp [this]

theorem rk_project_ranks_ok (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    {Γ : Scope} (item : plan.ranking.Item) (env : RkEnv rp ra P A item.scope Γ)
    (hAll : AnnRepAll ra A) (x : Ann) (hx : AnnRefRep ra item.ann x) (e : Expr)
    (target : Usize × Usize) (hte : ExprRep rp.exprs.nodes.val target.1.val e)
    (s : Slice Usize) (S : Finset Nat) (hS : ∀ d, d ∈ S ↔ ∃ y ∈ s.val, y.val = d)
    (hlt : ∀ y ∈ s.val, y.val < nameLimit) (hfe : ∃ a : Ann, Ann.Fits a e ∧ a.size < nameLimit)
    (hbn : Γ.binders.length < nameLimit) :
    plan.ranking.project_ranks_ok rp ra item target s ⦃ r =>
      r = true ↔ ∀ d ∈ S, (A.member d target.2.val).rank < x.rank ∨
        (Typed P Γ e (.elem (.row d)) ∧ (A.member d target.2.val).rank ≤ x.rank) ⦄ := by
  unfold plan.ranking.project_ranks_ok
  obtain ⟨ri, hri, hriv⟩ := hx.rank
  rw [hri]
  simp only [bind_ok]
  unfold plan.ranking.project_ranks_ok_loop
  have h := scopeA_all_loop (n := s.val.length)
    (plan.ranking.project_ranks_ok_loop.body rp ra item.scope target s ri)
    (P := fun j => ∀ y, s.val[j]? = some y → (A.member y.val target.2.val).rank < x.rank ∨
        (Typed P Γ e (.elem (.row y.val)) ∧ (A.member y.val target.2.val).rank ≤ x.rank))
    ?_ ?_ 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    constructor
    · intro hall d hd
      obtain ⟨y, hy, rfl⟩ := (hS d).mp hd
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
      exact hall j (by simp) hj _ (by simp [hj])
    · intro hall j _ hj y hy
      exact hall y.val ((hS _).mpr ⟨y, List.mem_of_getElem? hy, rfl⟩)
  · intro i hi
    unfold plan.ranking.project_ranks_ok_loop.body
    have hlt' : i < Slice.len s := by simpa [Slice.len, UScalar.lt_equiv] using hi
    simp only [hlt', ite_true]
    obtain ⟨y, hy⟩ : ∃ y, s.val[i.val]? = some y := ⟨_, List.getElem?_eq_getElem hi⟩
    rw [slice_at i hy]
    simp only [bind_ok]
    obtain ⟨t1, t2⟩ := target
    simp only
    have hm := rk_member_ann hAll y t2
    step with hm as ⟨ar, har⟩
    obtain ⟨rk, hrk, hrkv⟩ := har.rank
    rw [hrk]
    simp only [bind_ok]
    have hyl := hlt y (List.mem_of_getElem? hy)
    have hrow : ∃ b, plan.typing.typed_as rp item.scope t1 (ir.syntax.Ty.Elem (ir.syntax.Elem.Row y)) = ok b ∧
        (b = true ↔ Typed P Γ e (.elem (.row y.val))) :=
      hTy rp ra P A item.scope t1 (ir.syntax.Ty.Elem (ir.syntax.Elem.Row y)) Γ e (.elem (.row y.val))
        env.inp env.scopeWF env.rep hte ⟨rfl, hyl⟩ hfe hbn
    obtain ⟨b, hb, hbiff⟩ := hrow
    have hle : (rk ≤ ri) ↔ rk.val ≤ ri.val := by scalar_tac
    have hltt : (rk < ri) ↔ rk.val < ri.val := by scalar_tac
    by_cases h1 : rk ≤ ri
    · simp only [h1, ↓reduceIte, hb, bind_ok]
      by_cases h2 : rk < ri
      · simp only [h2, ↓reduceIte]
        have : i.val + 1 ≤ Usize.max := by have := s.property; omega
        step as ⟨i5, hi5⟩
        refine ⟨hi5, fun y' hy' => ?_⟩
        rw [hy] at hy'; obtain rfl := Option.some.inj hy'
        left; rw [← hrkv, ← hriv]; exact hltt.mp h2
      · simp only [h2, ↓reduceIte]
        cases b with
        | true =>
          simp only [↓reduceIte]
          have : i.val + 1 ≤ Usize.max := by have := s.property; omega
          step as ⟨i5, hi5⟩
          refine ⟨hi5, fun y' hy' => ?_⟩
          rw [hy] at hy'; obtain rfl := Option.some.inj hy'
          right
          exact ⟨hbiff.mp rfl, by rw [← hrkv, ← hriv]; exact hle.mp h1⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
          refine ⟨trivial, fun h => ?_⟩
          rcases h y hy with h3 | ⟨h3, -⟩
          · rw [← hrkv, ← hriv] at h3; exact h2 (hltt.mpr h3)
          · exact absurd (hbiff.mpr h3) (by simp)
    · simp only [h1, ↓reduceIte, bind_ok]
      have h2 : ¬ rk < ri := fun h => h1 (by have := hltt.mp h; exact hle.mpr (by omega))
      simp only [h2, ↓reduceIte, Bool.false_eq_true, spec_ok]
      refine ⟨trivial, fun h => ?_⟩
      rcases h y hy with h3 | ⟨-, h3⟩
      · rw [← hrkv, ← hriv] at h3; exact h2 (hltt.mpr h3)
      · rw [← hrkv, ← hriv] at h3; exact h1 (hle.mpr h3)
  · intro i hi
    unfold plan.ranking.project_ranks_ok_loop.body
    have : ¬ i < Slice.len s := by simp [Slice.len, UScalar.lt_equiv, hi]
    simp [this]

end Lemma.Link
