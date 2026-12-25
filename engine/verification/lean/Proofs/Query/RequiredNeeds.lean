module

public import Proofs.QueryRequired
public import Proofs.Query.WorldStage
public import Proofs.QueryLateMade

/-! **What a place of `required` needs is good, and below it** (`needs_good`): the places that the rule of a
good place needs (`RequiredRule.Needs`), with the instances that a round of `World::ensure` finds, are good,
and each is below it in the order `μ` or below a row that a request may yet give. -/

@[expose] public section

open Classical

namespace Lemma.Link.RequiredLoop

open Lemma.Ir Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RequiredRule Lemma.Ir.Possible

variable {c : Ctx} {w : Late.World}

/-- A part that `required` needs for every operand: the list of a list operator, or a part of an
operator that is no list operator, no `given`, no size and no application. -/
theorem strict_part {e p : Expr} (hp : p ∈ e.strictParts) :
    (∃ b, e.bodyOp? = some (p, b)) ∨
      (p ∈ e.parts ∧ e.bodyOp? = none ∧ ¬ e.IsGiven ∧ (∀ m u, e ≠ .sizeOf m u) ∧
        ∀ f n args, e ≠ .apply f n args) := by
  cases e <;> simp_all [Expr.strictParts, Expr.parts, Expr.bodyOp?, Expr.IsGiven]

/-- The instances that the place may be in the round `w`. -/
def Insts (w : Late.World) (π : Place) (j : Instance) : Prop := Late.MayOut w π (.val (.inst j))

/-- Other instances of the operand of a projection give the same places needed. -/
theorem needs_map {R R' : Place → Instance → Prop} {π σ : Place}
    (h : ∀ Φ e l ds ty j, π = ⟨Φ, .project e l ds ty⟩ → R ⟨Φ, e⟩ j → R' ⟨Φ, e⟩ j)
    (hn : Needs c R π σ) : Needs c R' π σ := by
  cases hn with
  | bound hb => exact .bound hb
  | «name» hD hm => exact .name hD hm
  | binder ht hj => exact .binder ht hj
  | and hp => exact .and hp
  | or hp => exact .or hp
  | choose hp => exact .choose hp
  | strict hp => exact .strict hp
  | operand => exact .operand
  | member hj hD hm => exact .member (h _ _ _ _ _ _ rfl hj) hD hm

theorem needs_good (F : FamWorld w c.ann) (hP : w.ctx.prog = c.prog) {π σ : Place}
    (hg : Late.GoodP w c.ann π) (hn : Needs c (Insts w) π σ) :
    Late.GoodP w c.ann σ ∧ (AtRow σ ∨ μ w c.ann σ < μ w c.ann π) := by
  have H := F.hyp
  have part : ∀ {Φ : Frame} {e p : Expr}, Late.GoodP w c.ann ⟨Φ, e⟩ → p ∈ e.parts → e.bodyOp? = none →
      ¬ e.IsGiven → (∀ m u, e ≠ .sizeOf m u) → (∀ f n args, e ≠ .apply f n args) →
      Late.GoodP w c.ann ⟨Φ, p⟩ ∧ (AtRow ⟨Φ, p⟩ ∨ μ w c.ann ⟨Φ, p⟩ < μ w c.ann ⟨Φ, e⟩) :=
    fun hg hp hn hgv hs ha => by
      obtain ⟨h1, h2⟩ := RKB.part H hp hn hgv hs ha hg.1
      exact ⟨⟨h1, hg.2⟩, Or.inr h2⟩
  cases hn with
  | @bound Φ Φ' l fb e hb =>
    obtain ⟨e', Ψ, he, hgA, hrk⟩ := RKP.goodI_arg (Lemma.Ir.QueryDepthW.Rank.RKR.goodF_inst hg.1.inv.2) hb
    cases he
    have hnl : ¬ LeafW w ⟨Φ, .given l fb⟩ := fun hL => by
      rw [(RKP.leaf_given hL).1] at hb
      cases hb
    exact ⟨⟨hgA, fun hc => ((hg.2 hc).inst.arg hb).reads (by simp [Thunk.reads])⟩,
      Or.inr (RKP.good_lt_given H hg.1 hnl hgA hrk)⟩
  | @«name» Φ l D m hD hm =>
    rw [← hP] at hD
    obtain ⟨h1, h2⟩ := Late.via_rank (M := fun _ => none) (pre := []) (σ := ⟨Φ.instance.frame l, m.expr⟩) F hg (by simp)
      (by simp [Expr.through?]) (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) (by simp) (by simp)
      (by simp) (.name rfl hD hm)
    exact ⟨h1, Or.inr h2⟩
  | @binder Φ Φ' i e ht hj =>
    obtain ⟨jj, op, hb, -⟩ := TS.binders_getElem ht
    obtain ⟨κ, htt, hlt⟩ := RKR.binder_below H hg.1 hb
    obtain ⟨h1, h2⟩ := RKR.reads_lt htt hlt ⟨Φ', e⟩ (by simp [Thunk.reads])
    exact ⟨⟨h1, fun hc => ((hg.2 hc).binder ht).reads (by simp [Thunk.reads])⟩, Or.inr h2⟩
  | and hp => exact part hg hp rfl (by simp [Expr.IsGiven]) (by simp) (by simp)
  | or hp => exact part hg hp rfl (by simp [Expr.IsGiven]) (by simp) (by simp)
  | choose hp =>
    refine part hg ?_ rfl (by simp [Expr.IsGiven]) (by simp) (by simp)
    simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
    rcases hp with rfl | ⟨b, hb, h1 | h1⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨b, hb, by simp [h1]⟩
    · exact Or.inr ⟨b, hb, by simp [h1]⟩
  | strict hp =>
    rcases strict_part hp with ⟨b, hb⟩ | ⟨hp', hn, hgv, hse, hap⟩
    · obtain ⟨h1, h2⟩ := F.ranked.operand hg (Or.inl (by rw [hb]; rfl))
      exact ⟨h1, Or.inr h2⟩
    · exact part hg hp' hn hgv hse hap
  | operand => exact (F.ranked.project hg).imp_right Or.inr
  | @member Φ e l ds ty j D m hj hD hm =>
    rw [← hP] at hD
    have hgm := WorldEnsure.member_goodF F hg hj hD hm
    refine ⟨hgm, ?_⟩
    by_cases ha : j.path = rowPath
    · exact Or.inl ⟨[], ha⟩
    · have hge := (F.ranked.project hg).1
      have hf := Late.fact_of F hj
      exact Or.inr (RKR.project_lt H hg.1 hf.out (hf.goodI hge) hD hm fun _ => ha).2

/-- **What a place of `required` needs is made**, when the place is. -/
theorem needs_made {S : Start} (F : FamWorld w c.ann) (T : Late.MadeTable w c.ann S)
    (hP : w.ctx.prog = c.prog) {π σ : Place} (hm : Late.MadeP w c.ann S π) (hn : Needs c (Insts w) π σ) :
    Late.MadeP w c.ann S σ := by
  refine ⟨(needs_good F hP hm.1 hn).1, ?_⟩
  have hF := hm.2
  cases hn with
  | bound hb => exact FrameHold.pending_frame (hF.instance'.argument hb)
  | «name» _ _ => exact hF.instance'.frame _
  | binder ht _ => exact FrameHold.pending_frame (hF.binder ht)
  | member hj _ _ =>
    exact (((Late.kept_of F.ranked T).out ((Late.kept_of F.ranked T).project hm) hj).inst_inv).frame _
  | _ => exact hF

end Lemma.Link.RequiredLoop
