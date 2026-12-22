module
public import Proofs.Plan.ScopeFactors
public import Proofs.CommonRust

/-! `name_ok` of `engine/src/core/plan/scope.rs`: the names of one expression resolve in the scope
(`Program.NameOk`). The factors of a unit use the least type of their instance expression, which
is `Decide.leastType`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

theorem scopeA_args_labels {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) :
    args.map (·.label.val) = ars.map Prod.fst := by
  induction args generalizing ars with
  | nil => cases h; rfl
  | cons y ys ih => cases h with | cons hl he hr => simp [hl.1, ih hr]

open SC SC.DiscoveryWriter

theorem scopeA_name_checked {rp ra P A} {s : plan.typing.Scope} {Γ : Scope}
    {members : eval.table.KeyTable} (hidx : KeyTableRep members (onTwo (memberAt rp)))
    (env : scopeA_Env rp ra P A s Γ) {i : Nat} {e : Expr} (hE : ExprRep rp.exprs.nodes.val i e)
    {n : ir.program.Node} (hn : rp.exprs.nodes.val[i]? = some n)
    (hfit : ∀ e' ∈ e.parts, scopeA_FitE e') :
    Classifies (fun inst state => plan.scope.try_name_ok inst state members rp s n) (P.NameOk Γ e) := by
  have hP := env.inp.1
  have hdef := env.rep.1
  have hbl := env.rep.2.length_eq
  cases hE with
  | boolean h' => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | number h' hv hq => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | text h' hp => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | @givenNone _ u _ h' hl =>
    rw [h'] at hn; cases hn
    have hm := scopeA_member_index hP hidx s.definition u
    obtain ⟨o,call,ho⟩ := spec_imp_exists hm
    refine ⟨o.isSome,Checks.constant _ ?_,?_⟩
    · intro M inst state; simp [plan.scope.try_name_ok,call,core.option.Option.is_some]
    simp only [Program.NameOk]
    rw [← hdef.1, ← hl.1]
    simpa [core.option.Option.is_some] using ho
  | @givenSome _ u _ _ _ h' hl he =>
    rw [h'] at hn; cases hn
    have hm := scopeA_member_index hP hidx s.definition u
    obtain ⟨o,call,ho⟩ := spec_imp_exists hm
    refine ⟨o.isSome,Checks.constant _ ?_,?_⟩
    · intro M inst state; simp [plan.scope.try_name_ok,call,core.option.Option.is_some]
    simp only [Program.NameOk]
    rw [← hdef.1, ← hl.1]
    simpa [core.option.Option.is_some] using ho
  | self h' => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | @«name» _ u _ h' hl =>
    rw [h'] at hn; cases hn
    have hm := scopeA_member_index hP hidx s.definition u
    obtain ⟨o,call,ho⟩ := spec_imp_exists hm
    refine ⟨o.isSome,Checks.constant _ ?_,?_⟩
    · intro M inst state; simp [plan.scope.try_name_ok,call,core.option.Option.is_some]
    simp only [Program.NameOk]
    rw [← hdef.1, ← hl.1]
    simpa [core.option.Option.is_some] using ho
  | binder h' hk =>
    rw [h'] at hn; cases hn
    refine ⟨_,Checks.pure _,?_⟩
    simp [Program.NameOk,UScalar.lt_equiv,hk.1,hbl]
  | @project _ _ u ds _ _ l sS _ h' he hl hs ht =>
    rw [h'] at hn; cases hn
    have hp := scopeA_project_ok hP hidx u (alloc.vec.Vec.deref ds)
    obtain ⟨r,call,hr⟩ := spec_imp_exists hp
    refine ⟨r,Checks.constant _ ?_,?_⟩
    · intro M inst state; simp [plan.scope.try_name_ok,call]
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
    have hlen := hP.1.length_eq
    have hlab := scopeA_args_labels ha
    by_cases hlt : f < alloc.vec.Vec.len rp.definitions
    · have hfl : f.val < rp.definitions.val.length := by simpa [UScalar.lt_equiv] using hlt
      have hld := scopeA_labels_distinct (alloc.vec.Vec.deref args)
      obtain ⟨b,labels,hb⟩ := spec_imp_exists hld
      have hnd : b = true ↔ (ars.map Prod.fst).Nodup := by
        rw [hb, Lemma.Proofs.deref_val, hlab]
      cases b with
      | false =>
        refine ⟨false,Checks.constant _ ?_,?_⟩
        · intro M inst state; simp [plan.scope.try_name_ok,hlt,labels]
        simp only [Program.NameOk]
        constructor
        · intro h; exact absurd h (by simp)
        · rintro ⟨-, hn2, -⟩; exact absurd (hnd.mpr hn2) (by simp)
      | true =>
        have hag := scopeA_arguments_given hP hidx f hfl (alloc.vec.Vec.deref args) ars
          (by simpa [alloc.vec.Vec.deref] using ha)
        obtain ⟨r,call,hr⟩ := spec_imp_exists hag
        refine ⟨r,Checks.constant _ ?_,?_⟩
        · intro M inst state; simp [plan.scope.try_name_ok,hlt,labels,call]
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
    · refine ⟨false,Checks.constant _ ?_,?_⟩
      · intro M inst state; simp [plan.scope.try_name_ok,hlt]
      simp only [Program.NameOk]
      have : ¬ f.val < rp.definitions.val.length := by simpa [UScalar.lt_equiv] using hlt
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨h1, -, -⟩; have := hd.1; omega
  | @unit _ fs fl h' hf =>
    rw [h'] at hn; cases hn
    have hfo := scopeA_factors_loop hidx env fs.deref fl (by simpa [alloc.vec.Vec.deref] using hf)
      (fun x hx => hfit x.1 (by simp only [Expr.parts]; exact List.mem_map.mpr ⟨x, hx, rfl⟩))
      0#usize (by simp)
    simp only [UScalar.ofNatCore_val_eq,List.drop_zero] at hfo
    exact hfo
  | prim h' he => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | range h' hx hy => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | lower h' hx => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | isVeto h' hx => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | upper h' hx => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | member h' hx hy => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | and h' he => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | or h' he => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | choose h' hd hb ht => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | violate h' hg he ht => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | list h' he ht => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | append h' hx hy => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | map h' hx hy => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | filter h' hx hy => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | sort h' hx hy => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | find h' hx hy => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | any h' hx hy => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | all h' hx hy => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | sum h' hx hy ht => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | product h' hx hy => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | top h' hx hy => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | first h' hx => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | last h' hx => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | unique h' hx => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | index h' hx => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | lookup h' hx he => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩
  | sizeOf h' hm hu => rw [h'] at hn; cases hn; exact ⟨true,Checks.pure _,by simp [Program.NameOk]⟩

end Lemma.Link
