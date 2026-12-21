module
public import Proofs.CommonRust
public import Proofs.Plan.InferenceReady
public import Proofs.Plan.ScopeLoops
public import Proofs.Plan.TypesElems
public import Proofs.Reasons.InferenceCalls

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

namespace Lemma.Link

open SC SC.DiscoveryWriter

/-- The inputs of the decisions that use the least type: the data stand for a program, in a scope
of well formed binders. -/
structure scopeA_Env (rp : ir.program.Program) (ra : ir.annotations.Annotations) (P : Program)
    (A : Annotations) (s : plan.typing.Scope) (Γ : Scope) : Prop where
  inp : PlanInputs rp ra P A
  scopeWF : Γ.WF P
  rep : ScopeRep s Γ
  bl : Γ.binders.length < nodeLimit

/-- An expression has evidence of its shape with fewer than `2^32` nodes. -/
def scopeA_FitE (e : Expr) : Prop := ∃ a : Ann, Ann.Fits a e ∧ a.size < nodeLimit

/-- A valid factor requires that the measure is the program's, and the sizes exist in the definitions
of the instance when the instance has a least type with definitions (`Elem.instDefs`). -/
def scopeA_FactorOk (P : Program) (Γ : Scope) (x : Expr × Nat × Nat × Int) : Prop :=
  x.2.1 < P.measures.length ∧
    ∀ ss, (∃ E, Typed.Least P Γ x.1 (.elem E) ∧ E.instDefs = some ss) →
      ∀ d ∈ ss, ((P.definitions[d]?).bind (·.size x.2.1 x.2.2.1)).isSome

theorem scopeA_factor_sizes {rp ra P A} {s : plan.typing.Scope} {Γ : Scope}
    (env : scopeA_Env rp ra P A s Γ) (f : ir.program.Factor) (x : Expr × Nat × Nat × Int)
    (hm : NatRep f.measure x.2.1) (hu : NatRep f.unit x.2.2.1)
    (hml : x.2.1 < P.measures.length) (o : Option ir.syntax.Ty)
    (hmatch : match o with
      | none => ∀ T, ¬ Typed P Γ x.1 T
      | some t => ∃ T, TyRep t T ∧ Typed.Least P Γ x.1 T) :
    plan.scope.factor_sizes rp f o ⦃ r => r = true ↔ scopeA_FactorOk P Γ x ⦄ := by
  unfold plan.scope.factor_sizes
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
        rw [Lemma.Ir.Typing.least_unique hleast hE]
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
    | some defs =>
      obtain ⟨S, hS, v, read, hSrep⟩ := ho1
      simp only [read, bind_ok]
      simp only [Option.bind_some] at hS
      have hs := scopeA_sizes_exist env.inp.1 (alloc.vec.Vec.deref v) f.measure f.unit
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

theorem scopeA_factors_loop {rp ra P A}
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp)))
    {s : plan.typing.Scope} {Γ : Scope} (env : scopeA_Env rp ra P A s Γ)
    (fs : Slice ir.program.Factor) (fl : List (Expr × Nat × Nat × Int))
    (hF : FactorsRep rp.exprs.nodes.val fs.val fl)
    (hfit : ∀ x ∈ fl, scopeA_FitE x.1) (i : Usize) (hi : i.val ≤ fs.val.length) :
    Classifies (fun inst state => plan.scope.factors_ok_loop inst state members rp s fs i)
      (∀ x ∈ fl.drop i.val, scopeA_FactorOk P Γ x) := by
  have hl := scopeA_factors_length hF
  by_cases lt : i.val < fs.val.length
  · have active : i < Slice.len fs := by simpa [Slice.len, UScalar.lt_equiv] using lt
    obtain ⟨f,hf⟩ : ∃ f, fs.val[i.val]? = some f := ⟨_,List.getElem?_eq_getElem lt⟩
    obtain ⟨x,hx,he,hm,hu⟩ := scopeA_factors_get hF (j := i.val) (f := f) hf
    have drop : fl.drop i.val = x :: fl.drop (i.val + 1) := by
      have atHead := List.getElem?_eq_getElem (l := fl) (i := i.val) (by omega)
      rw [hx] at atHead
      exact (List.drop_eq_getElem_cons (by omega)).trans
        (congrArg (· :: fl.drop (i.val + 1)) (Option.some.inj atHead).symm)
    have hlen := env.inp.1.2.1.length_eq
    by_cases bad : f.measure ≥ alloc.vec.Vec.len rp.measures
    · refine ⟨false,Checks.constant _ ?_,?_⟩
      · intro M inst state
        unfold plan.scope.factors_ok_loop
        rw [loop.eq_def]
        simp only [plan.scope.factors_ok_loop.body,active,ite_true,slice_at i hf,bind_ok,bad]
      · have ge : f.measure.val ≥ rp.measures.val.length := by simpa [UScalar.le_equiv] using bad
        have := hm.1
        have impossible : ¬ x.2.1 < P.measures.length := by omega
        simp [drop,scopeA_FactorOk,impossible]
    have hml : x.2.1 < P.measures.length := by
      have : ¬ f.measure.val ≥ rp.measures.val.length := by simpa [UScalar.le_equiv] using bad
      have := hm.1
      omega
    obtain ⟨o,call,writes,typed⟩ := tm_least_type_checked tyDec_tmNeeds env.inp
      (index := some members) (by intro t ht; cases ht; exact hidx)
      s f.instance env.scopeWF env.rep he (hfit x (List.mem_of_getElem? hx)) env.bl
    obtain ⟨valid,read,iff⟩ := spec_imp_exists
      (scopeA_factor_sizes env f x hm hu hml o (by cases o <;> exact typed))
    change plan.typing.least_in (some members) rp s none f.instance = ok o at call
    have check := Checks.infer call writes
    cases valid with
    | false =>
      refine ⟨false,check.thenCall (Checks.pure false) ?_ ?_,?_⟩
      · intro M inst state next h
        unfold plan.scope.factors_ok_loop
        rw [loop.eq_def]
        simp only [plan.scope.factors_ok_loop.body,active,ite_true,slice_at i hf,bind_ok,bad,ite_false]
        simp [h,read,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason next h
        unfold plan.scope.factors_ok_loop
        rw [loop.eq_def]
        simp only [plan.scope.factors_ok_loop.body,active,ite_true,slice_at i hf,bind_ok,bad,ite_false]
        simp [h,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · simp [drop,← iff]
    | true =>
      obtain ⟨j,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
        (by have := fs.property; scalar_tac))
      have succ : j.val = i.val + 1 := by rw [eq]; simp
      obtain ⟨verdict,tail,result⟩ := scopeA_factors_loop hidx env fs fl hF hfit j (by omega)
      refine ⟨verdict,check.thenCall tail ?_ ?_,?_⟩
      · intro M inst state next h
        unfold plan.scope.factors_ok_loop
        rw [loop.eq_def]
        simp only [plan.scope.factors_ok_loop.body,active,ite_true,slice_at i hf,bind_ok,bad,ite_false]
        simp [h,read,inc,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason next h
        unfold plan.scope.factors_ok_loop
        rw [loop.eq_def]
        simp only [plan.scope.factors_ok_loop.body,active,ite_true,slice_at i hf,bind_ok,bad,ite_false]
        simp [h,uncurry,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      · simp [result,succ,drop,iff.mp rfl]
  · have inactive : ¬ i < Slice.len fs := by simp [Slice.len, UScalar.lt_equiv, lt]
    refine ⟨true,Checks.constant _ ?_,by simp [List.drop_of_length_le (show fl.length ≤ i.val by omega)]⟩
    intro M inst state
    unfold plan.scope.factors_ok_loop
    rw [loop.eq_def]
    simp [plan.scope.factors_ok_loop.body,inactive]
termination_by fs.val.length - i.val

end Lemma.Link
