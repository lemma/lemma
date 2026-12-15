module
public import Proofs.Plan.ScopeLoops
public import Proofs.Plan.TypesElems

/-! `name_ok` of `engine/src/core/plan/scope.rs`: the names of one expression resolve in the scope
(`Program.NameOk`). The factors of a unit use the least type of their instance expression, which
is `Decide.leastType`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

/-- The inputs of the decisions that use the least type: the data stand for a program, in a scope
of well formed binders. -/
structure scopeA_Env (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (s : plan.typing.Scope) (Γ : Scope) : Prop where
  inp : PlanInputs rp ra P A
  scopeWF : Γ.WF P
  rep : ScopeRep s Γ
  bl : Γ.binders.length < nameLimit

/-- An expression has evidence of its shape with fewer than `2^32` nodes. -/
def scopeA_FitE (e : Expr) : Prop := ∃ a : Ann, Ann.Fits a e ∧ a.size < nameLimit

theorem scopeA_factors_get {nodes : List ir.program.Node} {fs : List ir.program.Factor}
    {fl : List (Expr × Nat × Nat × Int)} (h : FactorsRep nodes fs fl) {j : Nat}
    {f : ir.program.Factor} (hj : fs[j]? = some f) :
    ∃ x, fl[j]? = some x ∧ ExprRep nodes f.instance.val x.1 ∧ NatRep f.measure x.2.1 ∧
      NatRep f.unit x.2.2.1 := by
  induction fs generalizing fl j with
  | nil => simp at hj
  | cons y ys ih =>
    cases h with
    | cons he hm hu hz hr =>
      cases j with
      | zero => simp at hj; subst hj; exact ⟨_, rfl, he, hm, hu⟩
      | succ j => exact ih hr hj

theorem scopeA_factors_get' {nodes : List ir.program.Node} {fs : List ir.program.Factor}
    {fl : List (Expr × Nat × Nat × Int)} (h : FactorsRep nodes fs fl) {j : Nat}
    {x : Expr × Nat × Nat × Int} (hj : fl[j]? = some x) :
    ∃ f, fs[j]? = some f ∧ ExprRep nodes f.instance.val x.1 ∧ NatRep f.measure x.2.1 ∧
      NatRep f.unit x.2.2.1 := by
  induction fs generalizing fl j with
  | nil => cases h; simp at hj
  | cons y ys ih =>
    cases h with
    | cons he hm hu hz hr =>
      cases j with
      | zero => simp at hj; subst hj; exact ⟨_, rfl, he, hm, hu⟩
      | succ j => exact ih hr hj

theorem scopeA_factors_length {nodes : List ir.program.Node} {fs : List ir.program.Factor}
    {fl : List (Expr × Nat × Nat × Int)} (h : FactorsRep nodes fs fl) :
    fs.length = fl.length := by
  induction fs generalizing fl with
  | nil => cases h; rfl
  | cons y ys ih => cases h with | cons he hm hu hz hr => simp [ih hr]

/-- What `factor_ok` decides: the measure is the program's, and the sizes exist in the definitions
of the instance when the instance has a least type with definitions (`Elem.instDefs`). -/
def scopeA_FactorOk (P : Program) (Γ : Scope) (x : Expr × Nat × Nat × Int) : Prop :=
  x.2.1 < P.measures.length ∧
    ∀ ss, (∃ E, Typed.Least P Γ x.1 (.elem E) ∧ E.instDefs = some ss) →
      ∀ d ∈ ss, ((P.definitions[d]?).bind (·.size x.2.1 x.2.2.1)).isSome

theorem scopeA_factor_ok (hL : Decide.leastType) {rp ra P A} {s : plan.typing.Scope} {Γ : Scope}
    (env : scopeA_Env rp ra P A s Γ) (f : ir.program.Factor) (x : Expr × Nat × Nat × Int)
    (he : ExprRep rp.exprs.nodes.val f.instance.val x.1) (hm : NatRep f.measure x.2.1)
    (hu : NatRep f.unit x.2.2.1) (hfit : scopeA_FitE x.1) :
    plan.scope.factor_ok rp s f ⦃ r => r = true ↔ scopeA_FactorOk P Γ x ⦄ := by
  unfold plan.scope.factor_ok
  have hlen := env.inp.1.2.1.length_eq
  by_cases hge : f.measure ≥ alloc.vec.Vec.len rp.measures
  · simp only [hge, ite_true, spec_ok]
    have : ¬ x.2.1 < P.measures.length := by
      have : f.measure.val ≥ rp.measures.val.length := by simpa [UScalar.le_equiv] using hge
      have := hm.1
      omega
    simp [scopeA_FactorOk, this]
  · simp only [hge, ite_false]
    have hml : x.2.1 < P.measures.length := by
      have : ¬ f.measure.val ≥ rp.measures.val.length := by simpa [UScalar.le_equiv] using hge
      have := hm.1
      omega
    obtain ⟨o, ho, hmatch⟩ := hL rp ra P A s f.instance Γ x.1 env.inp env.scopeWF
      env.rep he hfit env.bl
    rw [ho]
    simp only [bind_ok]
    cases o with
    | none =>
      have hi := rk_instance_set none none (Or.inl ⟨rfl, rfl⟩)
      step with hi as ⟨o1, ho1⟩
      cases o1 with
      | some v => simp at ho1
      | none =>
        simp only [spec_ok]
        exact ⟨fun _ => ⟨hml, fun ss ⟨E, hE, _⟩ => absurd hE.1 (hmatch _)⟩, fun _ => trivial⟩
    | some t =>
      obtain ⟨T, hT, hleast⟩ := hmatch
      have hi := rk_instance_set (some t) (some T) (Or.inr ⟨t, T, rfl, rfl, hT⟩)
      step with hi as ⟨o1, ho1⟩
      have hiff : ∀ ss, (∃ E, Typed.Least P Γ x.1 (.elem E) ∧ E.instDefs = some ss) ↔
          T.instDefs = some ss := by
        intro ss
        constructor
        · rintro ⟨E, hE, hs⟩
          rw [Typed.Least.unique hleast hE]
          exact hs
        · intro h
          cases T with
          | elem E => exact ⟨E, hleast, h⟩
          | list E => simp [Ty.instDefs] at h
          | keyed s ps => simp [Ty.instDefs] at h
      cases o1 with
      | none =>
        simp only [Option.bind_some] at ho1
        simp only [spec_ok]
        refine ⟨fun _ => ⟨hml, fun ss hss => ?_⟩, fun _ => trivial⟩
        rw [(hiff ss).mp hss] at ho1
        cases ho1
      | some v =>
        obtain ⟨S, hS, hSrep⟩ := ho1
        simp only [Option.bind_some] at hS
        have hs := scopeA_sizes_exist env.inp.1 (alloc.vec.Vec.deref v) f.measure f.unit
        simp only []
        refine spec_mono hs ?_
        intro r hr
        rw [hr]
        have hset : ∀ d, d ∈ S ↔ ∃ y ∈ v.val, y.val = d := by
          intro d
          rw [hSrep.2.2]
          simp [ids]
        have hmv := hm.1
        have huv := hu.1
        constructor
        · intro hall
          refine ⟨hml, fun ss hss => ?_⟩
          obtain rfl := Option.some.inj (hS.symm.trans ((hiff ss).mp hss))
          intro d hd
          obtain ⟨y, hy, rfl⟩ := (hset d).mp hd
          have := hall y (by simpa [alloc.vec.Vec.deref] using hy)
          simpa [hmv, huv] using this
        · rintro ⟨-, hall⟩ y hy
          have hy' : y ∈ v.val := by simpa [alloc.vec.Vec.deref] using hy
          have := hall S ((hiff S).mpr hS) y.val ((hset _).mpr ⟨y, hy', rfl⟩)
          simpa [hmv, huv] using this

theorem scopeA_factors_ok (hL : Decide.leastType) {rp ra P A} {s : plan.typing.Scope} {Γ : Scope}
    (env : scopeA_Env rp ra P A s Γ) (fs : Slice ir.program.Factor)
    (fl : List (Expr × Nat × Nat × Int)) (hF : FactorsRep rp.exprs.nodes.val fs.val fl)
    (hfit : ∀ x ∈ fl, scopeA_FitE x.1) :
    plan.scope.factors_ok rp s fs ⦃ r => r = true ↔ ∀ x ∈ fl, scopeA_FactorOk P Γ x ⦄ := by
  unfold plan.scope.factors_ok plan.scope.factors_ok_loop
  have hl := scopeA_factors_length hF
  have h := scopeA_all_loop (n := fs.val.length) (plan.scope.factors_ok_loop.body rp s fs)
    (P := fun j => ∀ x, fl[j]? = some x → scopeA_FactorOk P Γ x) ?_ ?_ 0#usize (by simp)
  · refine spec_mono h ?_
    intro r hr
    rw [hr]
    constructor
    · intro hall x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact hall j (by simp) (by omega) _ (by simp [hj])
    · intro hall j _ hj x hx
      exact hall x (List.mem_of_getElem? hx)
  · intro i hi
    unfold plan.scope.factors_ok_loop.body
    have hlt : i < Slice.len fs := by simpa [Slice.len, UScalar.lt_equiv] using hi
    simp only [hlt, ite_true]
    step as ⟨f, hf⟩
    obtain ⟨x, hx, he, hm, hu⟩ := scopeA_factors_get hF (j := i.val) (f := f)
      (by rw [hf]; exact List.getElem?_eq_getElem hi)
    have hfo := scopeA_factor_ok hL env f x he hm hu (hfit x (List.mem_of_getElem? hx))
    step with hfo as ⟨b, hb⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false, spec_ok]
      refine ⟨trivial, ?_⟩
      intro hall
      exact (hb.not.mp (by simp)) (hall x hx)
    | true =>
      simp only [ite_true]
      have : i.val + 1 ≤ Usize.max := by have := fs.property; omega
      step as ⟨i2, hi2⟩
      refine ⟨hi2, ?_⟩
      intro y hy
      rw [hx] at hy
      obtain rfl := Option.some.inj hy
      exact hb.mp rfl
  · intro i hi
    unfold plan.scope.factors_ok_loop.body
    have : ¬ i < Slice.len fs := by simp [Slice.len, UScalar.lt_equiv, hi]
    simp [this]

theorem scopeA_args_labels {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) :
    args.map (·.label.val) = ars.map Prod.fst := by
  induction args generalizing ars with
  | nil => cases h; rfl
  | cons y ys ih => cases h with | cons hl he hr => simp [hl.1, ih hr]

/-- `name_ok` decides `Program.NameOk`. -/
theorem scopeA_name_ok (hL : Decide.leastType) {rp ra P A} {s : plan.typing.Scope} {Γ : Scope}
    (env : scopeA_Env rp ra P A s Γ) {i : Nat} {e : Expr} (hE : ExprRep rp.exprs.nodes.val i e)
    {n : ir.program.Node} (hn : rp.exprs.nodes.val[i]? = some n)
    (hfit : ∀ e' ∈ e.parts, scopeA_FitE e') :
    plan.scope.name_ok rp s n ⦃ r => r = true ↔ P.NameOk Γ e ⦄ := by
  have hP := env.inp.1
  have hdef := env.rep.1
  have hbl := env.rep.2.length_eq
  cases hE with
  | boolean h' => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | number h' hv hq => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | text h' hp => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | @givenNone _ u _ h' hl =>
    rw [h'] at hn; cases hn
    unfold plan.scope.name_ok
    have hm := scopeA_member_ty hP s.definition u
    step with hm as ⟨o, ho⟩
    simp only [Program.NameOk]
    rw [← hdef.1, ← hl.1]
    simpa [core.option.Option.is_some] using ho
  | @givenSome _ u _ _ _ h' hl he =>
    rw [h'] at hn; cases hn
    unfold plan.scope.name_ok
    have hm := scopeA_member_ty hP s.definition u
    step with hm as ⟨o, ho⟩
    simp only [Program.NameOk]
    rw [← hdef.1, ← hl.1]
    simpa [core.option.Option.is_some] using ho
  | self h' => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | @«name» _ u _ h' hl =>
    rw [h'] at hn; cases hn
    unfold plan.scope.name_ok
    have hm := scopeA_member_ty hP s.definition u
    step with hm as ⟨o, ho⟩
    simp only [Program.NameOk]
    rw [← hdef.1, ← hl.1]
    simpa [core.option.Option.is_some] using ho
  | binder h' hk =>
    rw [h'] at hn; cases hn
    unfold plan.scope.name_ok
    simp only [Program.NameOk, spec_ok]
    simp [UScalar.lt_equiv, hk.1, hbl]
  | @project _ _ u ds _ _ l sS _ h' he hl hs ht =>
    rw [h'] at hn; cases hn
    unfold plan.scope.name_ok
    have hp := scopeA_project_ok hP u (alloc.vec.Vec.deref ds)
    simp only []
    refine spec_mono hp ?_
    intro r hr
    rw [hr]
    simp only [Program.NameOk]
    constructor
    · intro hall d' hd'
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ ds.val, y.val = d' := by
        rw [hs.2.2] at hd'; simpa [ids] using hd'
      have := hall y (by simpa [alloc.vec.Vec.deref] using hy)
      rw [hl.1] at this
      exact this
    · intro hall y hy
      have hy' : y ∈ ds.val := by simpa [alloc.vec.Vec.deref] using hy
      have := hall y.val (by rw [hs.2.2]; simpa [ids] using ⟨y, hy', rfl⟩)
      rw [← hl.1] at this
      exact this
  | @apply _ f _ args fl _ ars h' hd hn' ha =>
    rw [h'] at hn; cases hn
    unfold plan.scope.name_ok
    have hlen := hP.1.length_eq
    have hlab := scopeA_args_labels ha
    by_cases hlt : f < alloc.vec.Vec.len rp.definitions
    · simp only [hlt, ite_true]
      have hfl : f.val < rp.definitions.val.length := by simpa [UScalar.lt_equiv] using hlt
      have hld := scopeA_labels_distinct (alloc.vec.Vec.deref args)
      step with hld as ⟨b, hb⟩
      have hnd : b = true ↔ (ars.map Prod.fst).Nodup := by
        rw [hb, scopeA_deref_val, hlab]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ite_false, spec_ok]
        simp only [Program.NameOk]
        constructor
        · intro h; exact absurd h (by simp)
        · rintro ⟨-, hn2, -⟩; exact absurd (hnd.mpr hn2) (by simp)
      | true =>
        simp only [ite_true]
        have hag := scopeA_arguments_given hP f hfl (alloc.vec.Vec.deref args) ars
          (by simpa [alloc.vec.Vec.deref] using ha)
        refine spec_mono hag ?_
        intro r hr
        rw [hr]
        simp only [Program.NameOk]
        have hfd : f.val = fl := hd.1
        have hflP : fl < P.definitions.length := by omega
        rw [hfd]
        constructor
        · intro hall
          refine ⟨hflP, hnd.mp rfl, fun a ha' => ?_⟩
          obtain ⟨m, hm, hg⟩ := hall a ha'
          simp [hm, hg]
        · rintro ⟨-, -, hall⟩ a ha'
          have := hall a ha'
          cases ho : (P.definitions[fl]?.bind fun x => x.member a.1) with
          | none => simp [ho] at this
          | some m => exact ⟨m, rfl, by simpa [ho] using this⟩
    · simp only [hlt, ite_false, spec_ok]
      simp only [Program.NameOk]
      have : ¬ f.val < rp.definitions.val.length := by simpa [UScalar.lt_equiv] using hlt
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨h1, -, -⟩; have := hd.1; omega
  | @unit _ fs fl h' hf =>
    rw [h'] at hn; cases hn
    unfold plan.scope.name_ok
    have hfo := scopeA_factors_ok hL env (alloc.vec.Vec.deref fs) fl (by simpa [alloc.vec.Vec.deref] using hf)
      (fun x hx => hfit x.1 (by simp only [Expr.parts]; exact List.mem_map.mpr ⟨x, hx, rfl⟩))
    simp only []
    refine spec_mono hfo ?_
    intro r hr
    rw [hr]
    rfl
  | prim h' he => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | range h' hx hy => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | lower h' hx => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | upper h' hx => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | member h' hx hy => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | and h' he => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | or h' he => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | choose h' hd hb ht => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | violate h' hg he ht => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | list h' he ht => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | append h' hx hy => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | map h' hx hy => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | filter h' hx hy => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | sort h' hx hy => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | find h' hx hy => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | any h' hx hy => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | all h' hx hy => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | sum h' hx hy ht => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | product h' hx hy => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | top h' hx hy => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | first h' hx => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | last h' hx => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | unique h' hx => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | index h' hx => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | lookup h' hx he => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]
  | sizeOf h' hm hu => rw [h'] at hn; cases hn; simp [plan.scope.name_ok, Program.NameOk]

end Lemma.Link
