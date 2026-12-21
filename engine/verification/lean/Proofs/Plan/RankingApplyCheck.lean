module
public import Proofs.Plan.RankingUnitCheck

/-! `check_other` of `engine/src/core/plan/ranking.rs` for an application: the rule `apply`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir Lemma.Proofs SC.DiscoveryWriter

theorem rk_args_parts {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) :
    List.Forall₂ (fun (w : Usize) (e : Expr) => ExprRep nodes w.val e) (args.map (·.expr))
      (ars.map (·.2)) := by
  induction args generalizing ars with
  | nil => cases h; exact .nil
  | cons a xs ih => cases h with | cons hl he hr => exact .cons he (ih hr)

theorem rk_check_apply (members : eval.table.KeyTable) {P : Program} {A : Annotations} {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {item : plan.ranking.Item} {L : RkI} (hit : RkItemRep P rp ra item L) (f n : Usize)
    (args : alloc.vec.Vec ir.program.Argument) (dl nl : Nat) (ars : List (Nat × Expr))
    (hE : L.e = .apply dl nl ars) (hf : NatRep f dl)
    (hargs : ArgsRep rp.exprs.nodes.val args.val ars)
    (hlt : ∀ y ∈ args.val.map (·.expr), y.val < item.expr.val)
    (stack : alloc.vec.Vec plan.ranking.Item)
    (hcap : stack.val.length + args.val.length ≤ nodeLimit) (copies : RankCopies item) :
    ∃ r, Checks (fun inst state => plan.ranking.check_other inst state (members,roots) rp ra item (ir.program.Node.Apply f n args) stack) r ∧
      RkStep P A rp ra item L stack r := by
  simp only [plan.ranking.check_other,uncurry]
  obtain ⟨i, hi, hiv⟩ := hit.2.2.2.1.parts_len
  rw [hi]
  simp only [bind_ok]
  have hep : L.e.parts = ars.map (·.2) := by rw [hE]; rfl
  have hal := scopeA_args_length hargs
  have hRk : Ranked P A L.Γ L.ops L.e L.a ↔
      (L.a.parts.length = L.e.parts.length ∧ ∀ q ∈ L.a.parts, Ann.Below q L.a) ∧
      (∀ p ∈ ars.zip L.a.parts, p.2.rank < (A.member dl p.1.1).rank) ∧
        ∀ p ∈ L.e.parts.zip L.a.parts, Ranked P A L.Γ L.ops p.1 p.2 := by
    have h := rkP_apply_iff (P := P) (A := A) (Γ := L.Γ) (ops := L.ops) (f := dl) (n := nl)
      (args := ars) (a := L.a)
    rw [hE, h]
    simp only [Expr.parts]
    have hz := rk_zip_map_fst (fun f : Nat × Expr => f.2)
      (fun p => Ranked P A L.Γ L.ops p.1 p.2) ars L.a.parts
    rw [hz]
    simp only [List.length_map]
    constructor
    · rintro ⟨hl, hb, hr, hk⟩
      exact ⟨⟨hl, (rk_zip_snd_forall (fun q => Ann.Below q L.a) ars L.a.parts hl.symm).mp hb⟩, hk, hr⟩
    · rintro ⟨⟨hl, hb⟩, hk, hr⟩
      exact ⟨hl, (rk_zip_snd_forall (fun q => Ann.Below q L.a) ars L.a.parts hl.symm).mpr hb, hr, hk⟩
  have hap := rk_apply_ranks_ok hin.2.2.2.1 hAll hRoots item L.a hit.2.2.2.1 f
    (alloc.vec.Vec.deref args) ars (by simpa [alloc.vec.Vec.deref] using hargs) stack
    (by simpa [alloc.vec.Vec.deref] using hcap) copies
  simp only [alloc.vec.Vec.deref] at hap ⊢
  obtain ⟨r,checks,hb1,hb2⟩ := hap
  refine ⟨r,checks,?_⟩
  have hfd : f.val = dl := hf.1
  refine rk_step_core hit (X := ∀ p ∈ ars.zip L.a.parts, p.2.rank < (A.member dl p.1.1).rank)
    (args.val.map (·.expr)) (by simp) (by rw [hep]; exact rk_args_parts hargs) hlt
    ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩ hRk
  · obtain ⟨hl, hall⟩ := hb1.mp h
    have hlen : L.a.parts.length = ars.length := hl
    refine ⟨⟨by simpa [hal] using hl, ?_⟩, ?_⟩
    · exact (rk_zip_snd_forall (fun q => Ann.Below q L.a) ars L.a.parts hlen.symm).mp
        (fun p hp => (hall p hp).1)
    · intro p hp; rw [← hfd]; exact (hall p hp).2
  · obtain ⟨⟨hl, hb⟩, hk⟩ := h
    have hlen : L.a.parts.length = ars.length := by simpa [hal] using hl
    apply hb1.mpr
    refine ⟨hlen, fun p hp => ⟨?_, ?_⟩⟩
    · exact (rk_zip_snd_forall (fun q => Ann.Below q L.a) ars L.a.parts hlen.symm).mpr hb p hp
    · rw [hfd]; exact hk p hp
  · simpa using hb2 h

end Lemma.Link
