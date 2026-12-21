module
public import Proofs.Plan.RankingCore

/-! `check_given` of `engine/src/core/plan/ranking.rs`: the rule `given`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs SC.DiscoveryWriter

theorem rk_member_ty_some {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hin : PlanInputs rp ra P A) (d l : Usize) :
    plan.measures.member_ty rp d l ⦃ r =>
      r.isSome = true ↔ (P.memberTy d.val l.val).isSome = true ⦄ :=
  scopeA_member_ty hin.1 d l

theorem rk_check_given_none {P : Program} {A : Annotations} {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} (hin : PlanInputs rp ra P A)
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp))) {item : plan.ranking.Item}
    {L : RkI} (hit : RkItemRep P rp ra item L) (u : Usize) (ll : Nat) (hul : NatRep u ll)
    (hE : L.e = .given ll none) (stack : alloc.vec.Vec plan.ranking.Item) :
    ∃ r, Checks (fun inst state => plan.ranking.check_given inst state members ra item u none stack) r ∧
      RkStep P A rp ra item L stack r := by
  unfold plan.ranking.check_given
  have hdef := hit.2.1.1.1
  have hm := scopeA_member_index hin.1 hMembers item.scope.definition u
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_ok]
  obtain ⟨o,locate,ho⟩ := spec_imp_exists hm
  rw [locate]
  simp only [bind_ok]
  obtain ⟨i, hi, hiv⟩ := hit.2.2.2.1.parts_len
  rw [hi]
  simp only [bind_ok]
  have hiso : (o.isSome = true) ↔ (P.memberTy L.Γ.definition ll).isSome = true := by
    rw [ho, hdef, hul.1]
  have hRk : Ranked P A L.Γ L.ops L.e L.a ↔ (∃ T, P.memberTy L.Γ.definition ll = some T) ∧
      L.a.parts.length = (none : Option Expr).toList.length ∧
      (∀ p ∈ (none : Option Expr).toList.zip L.a.parts, p.2.rank < L.a.rank) ∧
      ∀ p ∈ (none : Option Expr).toList.zip L.a.parts, Ranked P A L.Γ L.ops p.1 p.2 := by
    rw [hE]; exact rkP_given_iff
  have hsome : (∃ T, P.memberTy L.Γ.definition ll = some T) ↔ o.isSome = true := by
    rw [hiso]
    constructor
    · rintro ⟨T, hT⟩; simp [hT]
    · intro h
      cases hh : P.memberTy L.Γ.definition ll with
      | none => simp [hh] at h
      | some T => exact ⟨T, rfl⟩
  by_cases hs : o.isSome = true
  · have hnone : o.isNone = false := by cases o <;> simp_all
    simp only [core.option.Option.is_none,hnone, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : i = 0#usize
    · subst hc
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨(true,stack),Checks.pure _,?_⟩
      have hl0 : L.a.parts.length = 0 := by rw [← hiv]; rfl
      refine ⟨fun h => absurd h (by simp), fun _ => ⟨[], [], by simp, .nil, ?_, by simp, ?_, ?_⟩⟩
      · simpa using Lemma.Ir.Typing.Ann.size_pos L.t
      · simpa using wt_pos item.expr.val
      · rw [hRk]
        simp [hsome.mpr hs, hl0]
    · have hne : (i != 0#usize) = true := by simpa using hc
      simp only [hne, ↓reduceIte]
      refine ⟨(false,stack),Checks.pure _,?_⟩
      refine ⟨fun _ hR => ?_, fun h => absurd h (by simp)⟩
      have := (hRk.mp hR).2.1
      apply hc
      apply UScalar.eq_of_val_eq
      simp at this
      rw [hiv]; simpa using this
  · have hnone : o.isNone = true := by cases o <;> simp_all
    simp only [core.option.Option.is_none,hnone, ↓reduceIte]
    refine ⟨(false,stack),Checks.pure _,?_⟩
    refine ⟨fun _ hR => hs (hsome.mp (hRk.mp hR).1), fun h => absurd h (by simp)⟩

theorem rk_check_given_some {P : Program} {A : Annotations} {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} (hin : PlanInputs rp ra P A)
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp))) {item : plan.ranking.Item}
    {L : RkI} (hit : RkItemRep P rp ra item L) (u j : Usize) (ll : Nat) (hul : NatRep u ll)
    (e' : Expr) (hj : ExprRep rp.exprs.nodes.val j.val e') (hjlt : j.val < item.expr.val)
    (hE : L.e = .given ll (some e')) (stack : alloc.vec.Vec plan.ranking.Item)
    (hS : stack.val.length + L.t.size ≤ nodeLimit) (copies : RankCopies item) :
    ∃ r, Checks (fun inst state => plan.ranking.check_given inst state members ra item u (some j) stack) r ∧
      RkStep P A rp ra item L stack r := by
  unfold plan.ranking.check_given
  have hdef := hit.2.1.1.1
  have hm := scopeA_member_index hin.1 hMembers item.scope.definition u
  simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, bind_ok]
  obtain ⟨o,locate,ho⟩ := spec_imp_exists hm
  rw [locate]
  simp only [bind_ok]
  obtain ⟨i, hi, hiv⟩ := hit.2.2.2.1.parts_len
  rw [hi]
  simp only [bind_ok]
  have hiso : (o.isSome = true) ↔ (P.memberTy L.Γ.definition ll).isSome = true := by
    rw [ho, hdef, hul.1]
  have hRk : Ranked P A L.Γ L.ops L.e L.a ↔ (∃ T, P.memberTy L.Γ.definition ll = some T) ∧
      L.a.parts.length = (some e' : Option Expr).toList.length ∧
      (∀ p ∈ (some e' : Option Expr).toList.zip L.a.parts, p.2.rank < L.a.rank) ∧
      ∀ p ∈ (some e' : Option Expr).toList.zip L.a.parts, Ranked P A L.Γ L.ops p.1 p.2 := by
    rw [hE]; exact rkP_given_iff
  have hsome : (∃ T, P.memberTy L.Γ.definition ll = some T) ↔ o.isSome = true := by
    rw [hiso]
    constructor
    · rintro ⟨T, hT⟩; simp [hT]
    · intro h
      cases hh : P.memberTy L.Γ.definition ll with
      | none => simp [hh] at h
      | some T => exact ⟨T, rfl⟩
  by_cases hs : o.isSome = true
  · have hnone : o.isNone = false := by cases o <;> simp_all
    simp only [core.option.Option.is_none,hnone, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : i = 1#usize
    · subst hc
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hl1 : L.a.parts.length = 1 := by rw [← hiv]; rfl
      obtain ⟨a0, ha0⟩ := List.length_eq_one_iff.mp hl1
      have hx1 : 0 < L.a.parts.length := by omega
      obtain ⟨part, hpart, hprep⟩ := AnnRefRep.part hin.2.2.2.1 hit.2.2.2.1 0#usize (by simpa using hx1)
      rw [hpart]
      simp only [bind_ok]
      obtain ⟨r1, hr1, hr1v⟩ := hprep.rank
      obtain ⟨r2, hr2, hr2v⟩ := hit.2.2.2.1.rank
      rw [hr1, hr2]
      simp only [bind_ok]
      have ha00 : L.a.parts[(0#usize).val] = a0 := by simp [ha0]
      rw [ha00] at hr1v
      by_cases hge : r1 ≥ r2
      · simp only [hge, ↓reduceIte]
        refine ⟨(false,stack),Checks.pure _,?_⟩
        refine ⟨fun _ hR => ?_, fun h => absurd h (by simp)⟩
        have h3 := (hRk.mp hR).2.2.1 (e', a0) (by simp [ha0])
        have : r1.val ≥ r2.val := by simpa [UScalar.le_equiv] using hge
        simp at h3
        omega
      · simp only [hge, ↓reduceIte]
        have hlt : ¬ r1.val ≥ r2.val := by simpa [UScalar.le_equiv] using hge
        have hfit := hit.2.2.2.2.2
        have hsz := hfit.2
        obtain ⟨hf, -⟩ := hfit
        have hpl := Lemma.Ir.fits_parts hf
        have hep : L.e.parts = [e'] := by rw [hE]; rfl
        have htl : L.t.parts.length = 1 := by rw [hpl.1, hep]; rfl
        obtain ⟨t0, ht0⟩ := List.length_eq_one_iff.mp htl
        have hcap : stack.val.length < nodeLimit := by
          have h1 := Lemma.Ir.Typing.Ann.size_eq L.t
          have h2 : L.t.size = 1 + (t0.size + 0) := by rw [h1, ht0]; simp
          have := Lemma.Ir.Typing.Ann.size_pos t0
          omega
        obtain ⟨st1,push,hst1⟩ := rk_push_part stack item j part copies hcap
        refine ⟨(true,st1),push.thenCall (Checks.pure _) ?_ ?_,?_⟩
        · intro M inst state mid h
          simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        · intro M inst state reason mid h
          simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
        refine ⟨fun h => absurd h (by simp), fun _ => ⟨[rkMk item (j, part)], [⟨e', L.Γ, L.ops, a0, t0⟩], hst1, ?_, ?_, ?_, ?_, ?_⟩⟩
        · refine .cons ⟨hj, hit.2.1, hit.2.2.1, ?_, hit.2.2.2.2.1, ?_, ?_⟩ .nil
          · show AnnRefRep ra part a0
            rw [← ha00]; exact hprep
          · have := hpl.2 (t0, e') (by simp [ht0, hep])
            exact this
          · have := rk_child_size_le (t := L.t) (u := t0) (by simp [ht0])
            dsimp only
            omega
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have := rk_child_size_le (t := L.t) (u := t0) (by simp [ht0])
          omega
        · intro q hq
          simp only [List.mem_singleton] at hq
          subst hq
          have := rk_child_size_le (t := L.t) (u := t0) (by simp [ht0])
          dsimp only
          omega
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rkMk, Nat.add_zero]
          unfold wt
          exact Nat.pow_lt_pow_right (by omega) hjlt
        · have hr12 : a0.rank < L.a.rank := by
            have := hlt; rw [hr1v, hr2v] at this; omega
          rw [hRk]
          simp only [ha0, Option.toList_some, List.zip_cons_cons, List.zip_nil_right, List.length_singleton,
            List.mem_singleton, forall_eq]
          simp [hsome.mpr hs, hr12]
    · have hne : (i != 1#usize) = true := by simpa using hc
      simp only [hne, ↓reduceIte]
      refine ⟨(false,stack),Checks.pure _,?_⟩
      refine ⟨fun _ hR => ?_, fun h => absurd h (by simp)⟩
      have := (hRk.mp hR).2.1
      apply hc
      apply UScalar.eq_of_val_eq
      simp at this
      rw [hiv]; simpa using this
  · have hnone : o.isNone = true := by cases o <;> simp_all
    simp only [core.option.Option.is_none,hnone, ↓reduceIte]
    refine ⟨(false,stack),Checks.pure _,?_⟩
    refine ⟨fun _ hR => hs (hsome.mp (hRk.mp hR).1), fun h => absurd h (by simp)⟩

end Lemma.Link
