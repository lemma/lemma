module
public import Proofs.Plan.RankingProject

/-! `check_other` of `engine/src/core/plan/ranking.rs` for a unit: the rule `unit`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs SC.DiscoveryWriter

theorem rk_zip_map_fst {α β γ : Type} (f : α → γ) (Q : γ × β → Prop) :
    ∀ (l1 : List α) (l2 : List β),
      (∀ p ∈ (l1.map f).zip l2, Q p) ↔ ∀ p ∈ l1.zip l2, Q (f p.1, p.2)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: u, b :: v => by
    have := rk_zip_map_fst f Q u v
    simp only [List.map_cons, List.zip_cons_cons, List.forall_mem_cons, this]

/-- The sets `ss` of `Ranked.unit`, one for each factor, are chosen factor by factor. -/
theorem rk_unit_choice (P : Program) (Γ : Scope) (A : Annotations) (rank : Nat) :
    ∀ fs : List (Expr × Nat × Nat × Int),
      (∃ ss : List (Finset Nat), ss.length = fs.length ∧
        (∀ p ∈ fs.zip ss, ∃ E, Typed.Least P Γ p.1.1 (.elem E) ∧ E.instDefs = some p.2) ∧
        ∀ p ∈ fs.zip ss, ∀ d ∈ p.2, A.unitRank d p.1.2.1 p.1.2.2.1 < rank) ↔
      ∀ f ∈ fs, rkUnitCond P Γ A rank f
  | [] => by simp
  | f :: fs => by
    have ih := rk_unit_choice P Γ A rank fs
    constructor
    · rintro ⟨ss, hl, ht, hu⟩
      cases ss with
      | nil => simp at hl
      | cons s ss =>
        simp only [List.zip_cons_cons, List.forall_mem_cons] at ht hu
        have hrest := ih.mp ⟨ss, by simpa using hl, ht.2, hu.2⟩
        exact List.forall_mem_cons.mpr ⟨⟨s, ht.1, hu.1⟩, hrest⟩
    · intro h
      rw [List.forall_mem_cons] at h
      obtain ⟨s, hs, hu⟩ := h.1
      obtain ⟨ss, hl, ht, hu'⟩ := ih.mpr h.2
      refine ⟨s :: ss, by simp [hl], ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.forall_mem_cons]; exact ⟨hs, ht⟩
      · simp only [List.zip_cons_cons, List.forall_mem_cons]; exact ⟨hu, hu'⟩

theorem rk_forall₂_map_mem {α β γ : Type} {R : γ → β → Prop} {f : α → γ} {l : List α} {m : List β}
    (h : List.Forall₂ R (l.map f) m) {x : α} (hx : x ∈ l) : ∃ y, R (f x) y := by
  induction l generalizing m with
  | nil => simp at hx
  | cons a u ih =>
    cases h with
    | cons hr hrs =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, hr⟩
      · exact ih hrs hx

theorem rk_check_unit {P : Program} {A : Annotations}
    {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp))) {ra : ir.annotations.Annotations} (hin : PlanInputs rp ra P A)
    (hAll : AnnRepAll ra A)
    (roots : eval.table.KeyTable)
    {item : plan.ranking.Item} {L : RkI} (hit : RkItemRep P rp ra item L)
    (fs : alloc.vec.Vec ir.program.Factor) (fl : List (Expr × Nat × Nat × Int))
    (hE : L.e = .unit fl) (hF : FactorsRep rp.exprs.nodes.val fs.val fl) (parts : Slice Usize)
    (view : parts.val.map (·.val) = nodeParts (ir.program.Node.Unit fs))
    (hparts : List.Forall₂ (fun (w : Usize) (e : Expr) => ExprRep rp.exprs.nodes.val w.val e)
      parts.val L.e.parts)
    (hlt : ∀ y ∈ parts.val, y.val < item.expr.val)
    (stack : alloc.vec.Vec plan.ranking.Item)
    (hcap : stack.val.length + parts.val.length ≤ nodeLimit) (copies : RankCopies item)
    (hbn : L.Γ.binders.length < nodeLimit) :
    ∃ r, Checks (fun inst state => plan.ranking.check_other inst state (members,roots) rp ra item (ir.program.Node.Unit fs) stack) r ∧
      RkStep P A rp ra item L stack r := by
  simp only [plan.ranking.check_other,uncurry]
  obtain ⟨i, hi, hiv⟩ := hit.2.2.2.1.parts_len
  rw [hi]
  simp only [bind_ok]
  have hep : L.e.parts = fl.map (·.1) := by rw [hE]; rfl
  have hRk : Ranked P A L.Γ L.ops L.e L.a ↔
      (L.a.parts.length = L.e.parts.length ∧ ∀ q ∈ L.a.parts, Ann.Below q L.a) ∧
      (∀ f ∈ fl, rkUnitCond P L.Γ A L.a.rank f) ∧
        ∀ p ∈ L.e.parts.zip L.a.parts, Ranked P A L.Γ L.ops p.1 p.2 := by
    have h := rkP_unit_iff (P := P) (A := A) (Γ := L.Γ) (ops := L.ops) (fs := fl) (a := L.a)
    rw [hE, h]
    simp only [Expr.parts]
    have hz := rk_zip_map_fst (fun f : Expr × Nat × Nat × Int => f.1)
      (fun p => Ranked P A L.Γ L.ops p.1 p.2) fl L.a.parts
    rw [hz, ← rk_unit_choice P L.Γ A L.a.rank fl]
    simp only [List.length_map]
    constructor
    · rintro ⟨hl, hb, hr, hu⟩
      refine ⟨⟨hl, ?_⟩, hu, hr⟩
      exact (rk_zip_snd_forall (fun q => Ann.Below q L.a) fl L.a.parts hl.symm).mp hb
    · rintro ⟨⟨hl, hb⟩, hu, hr⟩
      refine ⟨hl, ?_, hr, hu⟩
      exact (rk_zip_snd_forall (fun q => Ann.Below q L.a) fl L.a.parts hl.symm).mpr hb
  have hfe : ∀ f ∈ fl, ∃ a : Ann, Ann.Fits a f.1 ∧ a.size < nodeLimit := by
    intro f hf
    have h := rk_fits_forall₂' hit.2.2.2.2.2.1 hit.2.2.2.2.2.2
    rw [hep] at h
    obtain ⟨t, ht⟩ := rk_forall₂_map_mem h hf
    exact ⟨t, ht.1, ht.2⟩
  have hpush := rk_push_parts_below hin.2.2.2.1 item L.a hit.2.2.2.1 (ir.program.Node.Unit fs) parts view stack hcap copies
  obtain ⟨⟨b,st1⟩,push,hb1,hb2⟩ := hpush
  by_cases hb : b = true
  · subst b

    have hun := rk_unit_ranks_ok hMembers item ⟨hin, hit.2.2.2.2.1, hit.2.1⟩ hAll L.a hit.2.2.2.1
      (alloc.vec.Vec.deref fs) fl (by simpa [alloc.vec.Vec.deref] using hF) hfe hbn
    obtain ⟨b1,read,hb1'⟩ := hun
    refine ⟨(b1,st1),?_,?_⟩
    · apply push.thenCall
      case success =>
        intro M inst state mid h
        simp only [h,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,ite_true]
        rfl
      case failure =>
        intro M inst state reason mid h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      apply read.thenCall (Checks.pure _)
      · intro M inst state mid h
        simp [h,uncurry]
      · intro M inst state reason mid h
        simp [h,uncurry,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    exact rk_step_core hit _ parts.val parts.property hparts hlt
      ⟨⟨fun h => ⟨hb1.mp rfl, hb1'.mp h⟩, fun h => hb1'.mpr h.2⟩, fun _ => hb2 rfl⟩ hRk
  · have fail : b = false := by simpa using hb
    subst b
    refine ⟨(false,st1),push.thenCall (Checks.pure _) ?_ ?_,?_⟩
    · intro M inst state mid h
      simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    · intro M inst state reason mid h
      simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    exact rk_step_core hit (X := ∀ f ∈ fl, rkUnitCond P L.Γ A L.a.rank f) parts.val parts.property
      hparts hlt
      ⟨⟨fun h => absurd h (by simp), fun h => absurd (hb1.mpr h.1) hb⟩, fun h => absurd h (by simp)⟩ hRk

end Lemma.Link
