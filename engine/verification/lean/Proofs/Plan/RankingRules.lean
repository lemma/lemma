module
public import Proofs.Plan.InferenceReady
public import Proofs.Reasons.InferenceCalls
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
    {A : Annotations} (hP : ProgramRep rp P) (hAll : AnnRepAll ra A)
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    (d rank : Usize) :
    plan.ranking.keys_below roots rp ra d rank ⦃ r =>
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
      (plan.ranking.keys_below_loop.body roots rp.definitions ra d rank)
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
      have hm := rk_root_annotation hAll hRoots d key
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
    {A : Annotations} (hP : ProgramRep rp P) (hAll : AnnRepAll ra A)
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    (s : Slice Usize)
    (rank : Usize) :
    plan.ranking.key_ranks_ok roots rp ra s rank ⦃ r =>
      r = true ↔ ∀ y ∈ s.val, ∀ D, P.definitions[y.val]? = some D → ∀ k ∈ D.key,
        (A.member y.val k).rank < rank.val ⦄ := by
  unfold plan.ranking.key_ranks_ok plan.ranking.key_ranks_ok_loop
  have h := scopeA_all_loop (n := s.val.length) (plan.ranking.key_ranks_ok_loop.body roots rp ra s rank)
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
    have hk := rk_keys_below hP hAll hRoots y rank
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

open SC.DiscoveryWriter

theorem rk_project_ranks_ok (hTy : Decide.typedAs) {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    {Γ : Scope} (item : plan.ranking.Item) (env : RkEnv rp ra P A item.scope Γ)
    (hAll : AnnRepAll ra A)
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    (x : Ann) (hx : AnnRefRep ra item.ann x) (e : Expr)
    (target : Usize × Usize) (hte : ExprRep rp.exprs.nodes.val target.1.val e)
    (s : Slice Usize) (S : Finset Nat) (hS : ∀ d, d ∈ S ↔ ∃ y ∈ s.val, y.val = d)
    (hlt : ∀ y ∈ s.val, y.val < nodeLimit) (hfe : ∃ a : Ann, Ann.Fits a e ∧ a.size < nodeLimit)
    (hbn : Γ.binders.length < nodeLimit) :
    Classifies (fun inst state =>
      plan.ranking.project_ranks_ok inst state (members,roots) rp ra item target s)
      (∀ d ∈ S, (A.member d target.2.val).rank < x.rank ∨
        (Typed P Γ e (.elem (.row d)) ∧ (A.member d target.2.val).rank ≤ x.rank)) := by
  obtain ⟨t1,t2⟩ := target
  obtain ⟨ri,hri,hriv⟩ := hx.rank
  simp only [plan.ranking.project_ranks_ok,hri,bind_ok]
  let accepts := fun d => (A.member d t2.val).rank < x.rank ∨
    (Typed P Γ e (.elem (.row d)) ∧ (A.member d t2.val).rank ≤ x.rank)
  have same : (∀ d ∈ S, accepts d) ↔ ∀ y ∈ s.val, accepts y.val := by
    constructor
    · exact fun h y hy => h y.val ((hS _).mpr ⟨y,hy,rfl⟩)
    · intro h d hd
      obtain ⟨y,hy,rfl⟩ := (hS d).mp hd
      exact h y hy
  rw [same]
  suffices ∀ i : Usize, Classifies (fun inst state =>
      plan.ranking.project_ranks_ok_loop inst state rp ra item.scope (t1,t2) s members roots ri i)
      (∀ y ∈ s.val.drop i.val, accepts y.val) by simpa using this 0#usize
  intro i
  induction i using WellFounded.induction (measure (fun i : Usize => s.val.length - i.val)).wf with
  | h i ih =>
    by_cases hi : i.val < s.val.length
    · have active := (slice_len_lt s i).mpr hi
      let y := s.val[i.val]
      have hy : s.val[i.val]? = some y := List.getElem?_eq_getElem hi
      obtain ⟨ar,root,har⟩ := spec_imp_exists (rk_root_annotation hAll hRoots y t2)
      obtain ⟨rk,hrk,hrkv⟩ := har.rank
      rw [List.drop_eq_getElem_cons hi,List.forall_mem_cons]
      obtain ⟨j,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
        (by have := s.property; scalar_tac))
      have succ : j.val = i.val + 1 := by rw [eq]; simp
      obtain ⟨rest,tail,result⟩ := ih j (by change s.val.length - j.val < s.val.length - i.val; omega)
      rw [← succ]
      by_cases over : rk > ri
      · have tooHigh : x.rank < (A.member y.val t2.val).rank := by
          rw [← hrkv,← hriv]; exact (UScalar.lt_equiv _ _).mp over
        refine ⟨false,Checks.constant _ ?_,?_⟩
        · intro M inst state
          unfold plan.ranking.project_ranks_ok_loop
          rw [loop.eq_def]
          simp only [plan.ranking.project_ranks_ok_loop.body,uncurry,active,ite_true,slice_at i hy,root,hrk,bind_ok,over]
        · change false = true ↔ accepts y.val ∧ _
          simp [accepts,not_lt.mpr tooHigh.le,not_le.mpr tooHigh]
      by_cases equal : rk = ri
      · have ranks : (A.member y.val t2.val).rank = x.rank := by rw [← hrkv,equal,hriv]
        have typed : accepts y.val ↔ Typed P Γ e (.elem (.row y.val)) := by simp [accepts,ranks]
        obtain ⟨b,hb,hbi⟩ := hTy rp ra P A (some members) (by intro t ht; cases ht; exact hMembers)
          item.scope t1 (ir.syntax.Ty.Elem (ir.syntax.Elem.Row y)) Γ e (.elem (.row y.val))
          env.inp env.scopeWF env.rep hte ⟨rfl,hlt y (List.mem_of_getElem? hy)⟩ hfe hbn
        obtain ⟨o,call,writes,_⟩ := tm_least_type_checked tyDec_tmNeeds env.inp
          (index := some members) (by intro t ht; cases ht; exact hMembers)
          item.scope t1 env.scopeWF env.rep hte hfe hbn
        unfold plan.typing.typed_with at hb
        rw [call,bind_ok] at hb
        change plan.typing.least_in (some members) rp item.scope none t1 = ok o at call
        have check := Checks.infer call writes
        change Classifies _ (accepts y.val ∧ _)
        rw [typed,← hbi,← result]
        refine ⟨b && rest,check.thenCall (second := fun inst state =>
            if b then plan.ranking.project_ranks_ok_loop inst state rp ra item.scope (t1,t2) s members roots ri j
            else ok (.Ok false,state)) ?_ ?_ ?_,by simp⟩
        · cases b
          · exact Checks.pure _
          · exact tail
        · intro M inst state mid h
          unfold plan.ranking.project_ranks_ok_loop
          rw [loop.eq_def]
          simp only [plan.ranking.project_ranks_ok_loop.body,active,ite_true,slice_at i hy,root,hrk,bind_ok,
            lt_irrefl,ite_false,equal,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
          cases o with
          | none =>
            simp only [ok.injEq] at hb
            subst b
            simp
          | some t =>
            simp only at hb
            cases b <;> simp [hb,inc,uncurry]
        · intro M inst state reason mid h
          unfold plan.ranking.project_ranks_ok_loop
          rw [loop.eq_def]
          simp only [plan.ranking.project_ranks_ok_loop.body,active,ite_true,slice_at i hy,root,hrk,bind_ok,
            lt_irrefl,ite_false,equal,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
          simp
      · have lower : accepts y.val := by
          left
          rw [← hrkv,← hriv]
          scalar_tac
        have skip : ∀ {M : Type} (inst : plan.reports.ReportBuffer M) (state : M),
            plan.ranking.project_ranks_ok_loop inst state rp ra item.scope (t1,t2) s members roots ri i =
            plan.ranking.project_ranks_ok_loop inst state rp ra item.scope (t1,t2) s members roots ri j := by
          intro M inst state
          unfold plan.ranking.project_ranks_ok_loop
          rw [loop.eq_def]
          simp only [plan.ranking.project_ranks_ok_loop.body,uncurry,active,ite_true,slice_at i hy,root,hrk,bind_ok,
            over,ite_false,equal,inc]
        simp only [skip]
        exact ⟨rest,tail,by change rest = true ↔ accepts y.val ∧ _; simpa only [lower,true_and] using result⟩
    · refine ⟨true,Checks.constant _ ?_,by simp [List.drop_of_length_le (Nat.le_of_not_gt hi)]⟩
      intro M inst state
      unfold plan.ranking.project_ranks_ok_loop
      rw [loop.eq_def]
      simp only [plan.ranking.project_ranks_ok_loop.body,mt (slice_len_lt s i).mp hi,ite_false,bind_ok]

end Lemma.Link
