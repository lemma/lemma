module
public import Proofs.Plan.RankingForms

/-! `check_other` of `engine/src/core/plan/ranking.rs` for a projection: the rule `project`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs SC.DiscoveryWriter

/-- The shape tree of an expression that has one part gives one for the part. -/
theorem rk_part_fit {P : Program} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {item : plan.ranking.Item} {L : RkI} (hit : RkItemRep P rp ra item L) {e' : Expr}
    (hp : L.e.parts = [e']) : ∃ t0, Ann.Fits t0 e' ∧ t0.size < nodeLimit := by
  obtain ⟨hf, hsz⟩ := hit.2.2.2.2.2
  have h := rk_fits_forall₂' hf hsz
  rw [hp] at h
  generalize L.t.parts = ts at h
  cases h with
  | cons hr _ => exact ⟨_, hr.1, hr.2⟩

/-- The parts of an expression with one part, in the Lean, as a singleton. -/
theorem rk_ranked_one {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)}
    {e e' : Expr} {a : Ann} (hp : e.parts = [e']) (X : Prop) :
    (∃ al, a.parts = [al] ∧ Ann.Below al a ∧ Ranked P A Γ ops e' al ∧ X) ↔
      (a.parts.length = e.parts.length ∧ ∀ q ∈ a.parts, Ann.Below q a) ∧ X ∧
        ∀ p ∈ e.parts.zip a.parts, Ranked P A Γ ops p.1 p.2 := by
  rw [hp]
  constructor
  · rintro ⟨al, hap, hb, hr, hX⟩
    rw [hap]
    simp [hb, hr, hX]
  · rintro ⟨⟨hl, hb⟩, hX, hr⟩
    obtain ⟨al, hal⟩ := List.length_eq_one_iff.mp (by simpa using hl)
    rw [hal] at hb hr
    exact ⟨al, hal, hb al (by simp), by simpa using hr, hX⟩

theorem rk_check_project (hTy : Decide.typedAs) {P : Program} {A : Annotations}
    {rp : ir.program.Program}
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp))) {ra : ir.annotations.Annotations} (hin : PlanInputs rp ra P A)
    (hAll : AnnRepAll ra A)
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {item : plan.ranking.Item} {L : RkI} (hit : RkItemRep P rp ra item L)
    (j u : Usize) (ds : alloc.vec.Vec Usize) (ty : ir.syntax.Ty) (e' : Expr) (ll : Nat)
    (S : Finset Nat) (T : Ty) (hE : L.e = .project e' ll S T)
    (hj : ExprRep rp.exprs.nodes.val j.val e') (hul : NatRep u ll) (hS : SetRep ds S)
    (parts : Slice Usize)
    (view : parts.val.map (·.val) = nodeParts (ir.program.Node.Project j u ds ty))
    (hparts : List.Forall₂ (fun (w : Usize) (e : Expr) => ExprRep rp.exprs.nodes.val w.val e)
      parts.val L.e.parts)
    (hlt : ∀ y ∈ parts.val, y.val < item.expr.val)
    (stack : alloc.vec.Vec plan.ranking.Item)
    (hcap : stack.val.length + parts.val.length ≤ nodeLimit) (copies : RankCopies item)
    (hbn : L.Γ.binders.length < nodeLimit) :
    ∃ r, Checks (fun inst state => plan.ranking.check_other inst state (members,roots) rp ra item (ir.program.Node.Project j u ds ty) stack) r ∧
      RkStep P A rp ra item L stack r := by
  simp only [plan.ranking.check_other,uncurry]
  obtain ⟨i, hi, hiv⟩ := hit.2.2.2.1.parts_len
  rw [hi]
  simp only [bind_ok]
  have hep : L.e.parts = [e'] := by rw [hE]; rfl
  have hX := rk_ranked_one (P := P) (A := A) (Γ := L.Γ) (ops := L.ops) (a := L.a) hep
    (∀ d ∈ S, (A.member d ll).rank < L.a.rank ∨
      (Typed P L.Γ e' (.elem (.row d)) ∧ (A.member d ll).rank ≤ L.a.rank))
  have hRk : Ranked P A L.Γ L.ops L.e L.a ↔
      (L.a.parts.length = L.e.parts.length ∧ ∀ q ∈ L.a.parts, Ann.Below q L.a) ∧
      (∀ d ∈ S, (A.member d ll).rank < L.a.rank ∨
        (Typed P L.Γ e' (.elem (.row d)) ∧ (A.member d ll).rank ≤ L.a.rank)) ∧
        ∀ p ∈ L.e.parts.zip L.a.parts, Ranked P A L.Γ L.ops p.1 p.2 := by
    rw [← hX, hE]; exact rkP_project_iff
  have hlen1 : parts.val.length = 1 := by have := hparts.length_eq; rw [hep] at this; simpa using this
  by_cases hc : i = 1#usize
  · simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hpush := rk_push_parts_below hin.2.2.2.1 item L.a hit.2.2.2.1 (ir.program.Node.Project j u ds ty) parts view stack hcap copies
    obtain ⟨⟨b,st1⟩,push,hb1,hb2⟩ := hpush
    by_cases hb : b = true
    · subst b

      have hfe := rk_part_fit hit hep
      have hproj := rk_project_ranks_ok hTy hMembers item ⟨hin, hit.2.2.2.2.1, hit.2.1⟩ hAll hRoots L.a hit.2.2.2.1 e'
        (j, u) hj (alloc.vec.Vec.deref ds) S (by
          intro d
          rw [hS.2.2]; simp [ids, alloc.vec.Vec.deref]) (by
          intro y hy
          exact hS.2.1 y.val (by simp [ids]; exact ⟨y, by simpa [alloc.vec.Vec.deref] using hy, rfl⟩)) hfe hbn
      obtain ⟨b1,read,hb1'⟩ := hproj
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
      have hXiff : b1 = true ↔ (∀ d ∈ S, (A.member d ll).rank < L.a.rank ∨
          (Typed P L.Γ e' (.elem (.row d)) ∧ (A.member d ll).rank ≤ L.a.rank)) := by
        rw [hb1', hul.1]
      exact rk_step_core hit _ parts.val parts.property hparts hlt
        ⟨⟨fun h => ⟨hb1.mp rfl, hXiff.mp h⟩, fun h => hXiff.mpr h.2⟩, fun _ => hb2 rfl⟩ hRk
    · have fail : b = false := by simpa using hb
      subst b
      refine ⟨(false,st1),push.thenCall (Checks.pure _) ?_ ?_,?_⟩
      · intro M inst state mid h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      · intro M inst state reason mid h
        simp [h,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
      exact rk_step_core hit (X := ∀ d ∈ S, (A.member d ll).rank < L.a.rank ∨
          (Typed P L.Γ e' (.elem (.row d)) ∧ (A.member d ll).rank ≤ L.a.rank)) parts.val parts.property hparts hlt
        ⟨⟨fun h => absurd h (by simp), fun h => absurd (hb1.mpr h.1) hb⟩, fun h => absurd h (by simp)⟩ hRk
  · have hne : (i != 1#usize) = true := by simpa using hc
    simp only [hne, ↓reduceIte]
    refine ⟨(false,stack),Checks.pure _,?_⟩
    refine ⟨fun _ hR => ?_, fun h => absurd h (by simp)⟩
    have := (hRk.mp hR).1.1
    apply hc
    apply UScalar.eq_of_val_eq
    rw [hiv, this, hep]; rfl

end Lemma.Link
