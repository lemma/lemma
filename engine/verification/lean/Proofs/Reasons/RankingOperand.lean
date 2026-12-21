module
public import Proofs.Plan.TypingBinder
public import Proofs.Plan.PremisesInstance
public import Proofs.Reasons.RankingFactor
public import Proofs.Reasons.TypingSizeBools
public import Proofs.Reasons.TypingNoTypeExpand

/-! `unsupported` and `keyed_unsupported` of `engine/src/core/plan/ranking_reasons.rs` against
`Ranked.Unsupported`: the typer decides a typing that a rule of the ranking asks. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

open SC.DiscoveryWriter

/-- The loop over the factors of a unit: some factor has no least type that is an instance or a row. -/
theorem rr_unsup_loop1 {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) {s : plan.typing.Scope} {Γ : Scope} (hS : ScopeRep s Γ)
    (hΓ : Scope.WF P Γ) (fs : alloc.vec.Vec ir.program.Factor)
    (fl : List (Expr × Nat × Nat × Int)) (hF : FactorsRep rp.exprs.nodes.val fs.val fl)
    (hfe : ∀ f ∈ fl, ∃ a : Ann, Ann.Fits a f.1 ∧ a.size < nodeLimit)
    (hbn : Γ.binders.length < nodeLimit) (found : Bool) (i : Usize) (hi : i.val ≤ fs.val.length) :
    Classifies (fun inst state => plan.ranking_reasons.unsupported_loop1 inst state members
      rp.exprs.nodes rp.exprs.slots rp.definitions rp.measures rp.root s fs found i)
      (found = true ∨ ∃ f ∈ fl.drop i.val, NoInst P Γ f) := by
  have hl := scopeA_factors_length hF
  by_cases done : found = true
  · subst found
    refine ⟨true,?_,by simp⟩
    have eq : (fun {M : Type} (inst : plan.reports.ReportBuffer M) (state : M) =>
        plan.ranking_reasons.unsupported_loop1 inst state members rp.exprs.nodes rp.exprs.slots
          rp.definitions rp.measures rp.root s fs true i) =
        (fun {M : Type} (_ : plan.reports.ReportBuffer M) (state : M) => ok (core.result.Result.Ok true,state)) := by
      funext M inst state
      unfold plan.ranking_reasons.unsupported_loop1
      rw [loop.eq_def]
      simp [plan.ranking_reasons.unsupported_loop1.body]
    exact eq.symm ▸ Checks.pure true
  have no : found = false := by simpa using done
  subst found
  by_cases lt : i.val < fs.val.length
  · have active := (vec_len_lt fs i).mpr lt
    obtain ⟨f,hf⟩ : ∃ f, fs.val[i.val]? = some f := ⟨_,List.getElem?_eq_getElem lt⟩
    obtain ⟨xf,hxf,he,-,-⟩ := scopeA_factors_get hF (j := i.val) (f := f) hf
    obtain ⟨o,call,writes,typed⟩ := tm_least_type_checked tyDec_tmNeeds hin
      (index := some members) (by intro t ht; cases ht; exact hMembers)
      s f.instance hΓ hS he (hfe xf (List.mem_of_getElem? hxf)) hbn
    obtain ⟨instances,read,missing⟩ := factor_check (f := xf) (Γ := Γ) (P := P) o (by cases o <;> exact typed)
    obtain ⟨j,inc,eq⟩ := usize_succ i fs.val.length lt fs.property
    obtain ⟨value,tail,result⟩ := rr_unsup_loop1 hMembers hin hS hΓ fs fl hF hfe hbn
      instances.isNone j (by omega)
    change plan.typing.least_in (some members) rp s none f.instance = ok o at call
    refine ⟨value,(Checks.infer call writes).thenCall tail ?_ ?_,?_⟩
    · intro M inst state next h
      unfold plan.ranking_reasons.unsupported_loop1
      rw [loop.eq_def]
      simp only [plan.ranking_reasons.unsupported_loop1.body,Bool.false_eq_true,ite_false,
        active,ite_true,alloc.vec.Vec.index_slice_index,vec_idx i hf,bind_ok,h,uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch,read,inc]
      rfl
    · intro M inst state reason next h
      unfold plan.ranking_reasons.unsupported_loop1
      rw [loop.eq_def]
      simp [plan.ranking_reasons.unsupported_loop1.body,active,alloc.vec.Vec.index_slice_index,
        vec_idx i hf,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · have hdrop : fl.drop i.val = xf :: fl.drop (i.val + 1) :=
        (List.drop_eq_getElem_cons (by omega)).trans (congrArg (· :: fl.drop (i.val + 1))
          (by have := List.getElem?_eq_getElem (l := fl) (i := i.val) (by omega)
              rw [hxf] at this; exact (Option.some.inj this).symm))
      rw [result,missing,eq,hdrop]
      simp
  · have inactive : ¬ i < fs.len := fun h => lt ((vec_len_lt fs i).mp h)
    refine ⟨false,?_,by simp [List.drop_of_length_le (show fl.length ≤ i.val by omega)]⟩
    have eq : (fun {M : Type} (inst : plan.reports.ReportBuffer M) (state : M) =>
        plan.ranking_reasons.unsupported_loop1 inst state members rp.exprs.nodes rp.exprs.slots
          rp.definitions rp.measures rp.root s fs false i) =
        (fun {M : Type} (_ : plan.reports.ReportBuffer M) (state : M) => ok (core.result.Result.Ok false,state)) := by
      funext M inst state
      unfold plan.ranking_reasons.unsupported_loop1
      rw [loop.eq_def]
      simp [plan.ranking_reasons.unsupported_loop1.body,inactive]
    exact eq.symm ▸ Checks.pure false
termination_by fs.val.length - i.val

theorem rr_keyed_unsupported {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) {item : plan.ranking.Item} {Γ : Scope} (hS : ScopeRep item.scope Γ)
    (hΓ : Scope.WF P Γ) (x : Usize) (e' : Expr) (hx : ExprRep rp.exprs.nodes.val x.val e')
    (hfe : ∃ a : Ann, Ann.Fits a e' ∧ a.size < nodeLimit) (hbn : Γ.binders.length < nodeLimit) :
    Classifies (fun inst state => plan.ranking_reasons.keyed_unsupported inst state members rp item x)
      (¬ ∃ (E : Elem) (s : Finset Nat), Typed.LeastElem P Γ e' E ∧ E.instDefs = some s) := by
  obtain ⟨o,call,writes,typed⟩ := tm_least_type_checked tyDec_tmNeeds hin
    (index := some members) (by intro t ht; cases ht; exact hMembers)
    item.scope x hΓ hS hx hfe hbn
  change plan.typing.least_in (some members) rp item.scope none x = ok o at call
  obtain ⟨elem,read,valid⟩ := spec_imp_exists (rk_list_element_least hΓ o typed)
  have first := Checks.infer call writes
  cases elem with
  | none =>
    refine ⟨true,first.thenCall (Checks.pure true) ?_ ?_,?_⟩
    · intro M inst state next h
      simp [plan.ranking_reasons.keyed_unsupported,h,uncurry,read,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M inst state reason next h
      simp [plan.ranking_reasons.keyed_unsupported,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · simp only [true_iff]
      rintro ⟨E,_,least,-⟩
      exact valid E least
  | some elem =>
    obtain ⟨E,rep,least⟩ := valid
    refine ⟨_,first.thenCall (Checks.pure (!PremIsInst elem)) ?_ ?_,?_⟩
    · intro M inst state next h
      simp [plan.ranking_reasons.keyed_unsupported,h,uncurry,read,core.result.Result.Insts.CoreOpsTry.branch,
        PremInstance_spec]
    · intro M inst state reason next h
      simp [plan.ranking_reasons.keyed_unsupported,h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · have same := PremInstDefs_rep rep
      constructor
      · intro missing
        rintro ⟨E',s,least',hs⟩
        obtain rfl := Typed.leastElem_unique least least'
        have := same.mpr (by simp [hs])
        simp [this] at missing
      · intro impossible
        cases eq : PremIsInst elem with
        | false => rfl
        | true =>
          obtain ⟨S,hS⟩ := Option.isSome_iff_exists.mp (same.mp eq)
          exact (impossible ⟨E,S,least,hS⟩).elim

end Lemma.Link
