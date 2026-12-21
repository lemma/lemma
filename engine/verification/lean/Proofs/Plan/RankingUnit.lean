module
import Proofs.Heap.Bind
public import Proofs.Plan.RankingRules
public import Proofs.Plan.InferenceReady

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

open SC.DiscoveryWriter

theorem rk_factor_rank {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    {Γ : Scope} (hAll : AnnRepAll ra A) (f : ir.program.Factor) (xf : Expr × Nat × Nat × Int)
    (hm : NatRep f.measure xf.2.1) (hu : NatRep f.unit xf.2.2.1) (rk : Usize)
    (o : Option ir.syntax.Ty)
    (typed : match o with
      | none => ∀ T, ¬ Typed P Γ xf.1 T
      | some t => ∃ T, TyRep t T ∧ Typed.Least P Γ xf.1 T) :
    (do
      let ids ← plan.ranking.instance_set o
      match ids with
      | none => ok false
      | some defs => do
        let slice ← plan.types.InstanceDefs.as_slice defs
        plan.ranking.unit_set_below ra slice f.measure f.unit rk) ⦃ r =>
      r = true ↔ rkUnitCond P Γ A rk.val xf ⦄ := by
  cases o with
  | none =>
    simp only [plan.ranking.instance_set,bind_ok,spec_ok]
    refine ⟨by simp,?_⟩
    rintro ⟨_,⟨_,hE,_⟩,_⟩
    exact False.elim (typed _ hE.1)
  | some t =>
    obtain ⟨T,hT,hleast⟩ := typed
    have hinst := rk_instance_set (some t) (some T) (Or.inr ⟨t,T,rfl,rfl,hT⟩)
    step with hinst as ⟨o1,ho1⟩
    have hw := rkP_unit_witness (K := fun s => ∀ d ∈ s, A.unitRank d xf.2.1 xf.2.2.1 < rk.val) hleast
    cases o1 with
    | none =>
      simp only [spec_ok]
      refine ⟨by simp,?_⟩
      intro h
      obtain ⟨s0,hs0,_⟩ := hw.mp h
      simp [hs0] at ho1
    | some defs =>
      obtain ⟨S,hS,ss,read,hSrep⟩ := ho1
      simp only [read,bind_ok]
      simp only [Option.bind_some] at hS
      refine spec_mono (rk_unit_set_below (A := A) hAll ss.deref f.measure f.unit rk) ?_
      intro b hb
      have hbS : (∀ y ∈ ss.val, A.unitRank y.val f.measure.val f.unit.val < rk.val) ↔
          ∀ d ∈ S, A.unitRank d xf.2.1 xf.2.2.1 < rk.val := by
        rw [hm.1,hu.1]
        constructor
        · intro h d hd
          have : d ∈ ids ss := by rw [hSrep.2.2] at hd; simpa using hd
          obtain ⟨y,hy,rfl⟩ := List.mem_map.mp this
          exact h y hy
        · intro h y hy
          apply h
          rw [hSrep.2.2]
          simp only [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,rfl⟩
      rw [hb,← show (∃ s, T.instDefs = some s ∧ ∀ d ∈ s, A.unitRank d xf.2.1 xf.2.2.1 < rk.val) ↔
          rkUnitCond P Γ A rk.val xf from hw.symm]
      simp [hS,← hbS]

theorem rk_unit_ranks_ok {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations} {Γ : Scope}
    (item : plan.ranking.Item) (env : RkEnv rp ra P A item.scope Γ) (hAll : AnnRepAll ra A)
    (x : Ann) (hx : AnnRefRep ra item.ann x) (fs : Slice ir.program.Factor)
    (fl : List (Expr × Nat × Nat × Int)) (hF : FactorsRep rp.exprs.nodes.val fs.val fl)
    (hfe : ∀ f ∈ fl, ∃ a : Ann, Ann.Fits a f.1 ∧ a.size < nodeLimit)
    (hbn : Γ.binders.length < nodeLimit) :
    Classifies (fun inst state => plan.ranking.unit_ranks_ok inst state members rp ra item fs)
      (∀ f ∈ fl, rkUnitCond P Γ A x.rank f) := by
  unfold plan.ranking.unit_ranks_ok
  obtain ⟨rk,hrk,hrkv⟩ := hx.rank
  rw [hrk,← hrkv]
  simp only [bind_ok]
  have hl := scopeA_factors_length hF
  suffices ∀ i : Usize, Classifies (fun inst state =>
      plan.ranking.unit_ranks_ok_loop inst state members rp ra item.scope fs rk i)
      (∀ f ∈ fl.drop i.val, rkUnitCond P Γ A rk.val f) by
    simpa using this 0#usize
  intro i
  induction i using WellFounded.induction (measure (fun i : Usize => fs.val.length - i.val)).wf with
  | h i ih =>
    by_cases hi : i.val < fs.val.length
    · have hlt := (slice_len_lt fs i).mpr hi
      obtain ⟨f,hf⟩ : ∃ f, fs.val[i.val]? = some f := ⟨_,List.getElem?_eq_getElem hi⟩
      obtain ⟨xf,hxf,he,hm,hu⟩ := scopeA_factors_get hF (j := i.val) (f := f) hf
      obtain ⟨o,call,writes,typed⟩ := tm_least_type_checked tyDec_tmNeeds env.inp
        (index := some members) (by intro t ht; cases ht; exact hMembers)
        item.scope f.instance env.scopeWF env.rep he (hfe xf (List.mem_of_getElem? hxf)) hbn
      change plan.typing.least_in (some members) rp item.scope none f.instance = ok o at call
      have check := Checks.infer call writes
      obtain ⟨valid,read,iff⟩ := spec_imp_exists (rk_factor_rank (P := P) (Γ := Γ) hAll f xf hm hu rk o
        (by cases o <;> exact typed))
      have inside : i.val < fl.length := by omega
      rw [List.drop_eq_getElem_cons inside,List.forall_mem_cons,
        show fl[i.val] = xf from Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans hxf),← iff]
      obtain ⟨j,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
        (by have := fs.property; scalar_tac))
      have succ : j.val = i.val + 1 := by rw [eq]; simp
      obtain ⟨rest,tail,result⟩ := ih j (by change fs.val.length - j.val < fs.val.length - i.val; omega)
      rw [← succ]
      cases valid with
      | false =>
        refine ⟨false,check.thenCall (Checks.pure _) ?_ ?_,by simp⟩
        · intro M inst state mid h
          unfold plan.ranking.unit_ranks_ok_loop
          rw [loop.eq_def]
          simp only [plan.ranking.unit_ranks_ok_loop.body,hlt,ite_true,slice_at i hf,bind_ok,h,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch]
          obtain ⟨ids,first,post⟩ := (HeapSpec.bind_eq_ok ..).mp read
          rw [first,bind_ok]
          cases ids with
          | none => simp
          | some defs =>
            simp only at post
            obtain ⟨slice,view,below⟩ := (HeapSpec.bind_eq_ok ..).mp post
            simp only [view,bind_ok,below,Bool.false_eq_true,ite_false]
        · intro M inst state reason mid h
          unfold plan.ranking.unit_ranks_ok_loop
          rw [loop.eq_def]
          simp only [plan.ranking.unit_ranks_ok_loop.body,hlt,ite_true,slice_at i hf,bind_ok]
          simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      | true =>
        refine ⟨rest,check.thenCall tail ?_ ?_,by simpa using result⟩
        · intro M inst state mid h
          unfold plan.ranking.unit_ranks_ok_loop
          rw [loop.eq_def]
          simp only [plan.ranking.unit_ranks_ok_loop.body,hlt,ite_true,slice_at i hf,bind_ok,h,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch]
          obtain ⟨ids,first,post⟩ := (HeapSpec.bind_eq_ok ..).mp read
          rw [first,bind_ok]
          cases ids with
          | none => simp at post
          | some defs =>
            simp only at post
            obtain ⟨slice,view,below⟩ := (HeapSpec.bind_eq_ok ..).mp post
            simp only [view,bind_ok,below,ite_true,inc]
        · intro M inst state reason mid h
          unfold plan.ranking.unit_ranks_ok_loop
          rw [loop.eq_def]
          simp only [plan.ranking.unit_ranks_ok_loop.body,hlt,ite_true,slice_at i hf,bind_ok]
          simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · refine ⟨true,Checks.constant _ ?_,by simp [List.drop_of_length_le (show fl.length ≤ i.val by omega)]⟩
      intro M inst state
      unfold plan.ranking.unit_ranks_ok_loop
      rw [loop.eq_def]
      simp only [plan.ranking.unit_ranks_ok_loop.body,mt (slice_len_lt fs i).mp hi,ite_false,bind_ok]

end Lemma.Link
