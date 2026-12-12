module
public import Proofs.Query.RoomCountCntMustSplitStruct

/-! The mixed semantic bound by induction on the planner's member recurrence. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family Lemma.Ir.QueryDepthW.QueryTwo Lemma.Link.QueryTop Lemma.Link.RoomQ CntS

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

/-- Exactly the lower member entries visible when the planner counts an argument. -/
def LowerMembers (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry)
    (M : Nat → Nat → Cnt) (R : Nat) : Prop :=
  let w := c.accepting A L
  ∀ j l D m, GoodI w A j → InstTyW c.prog A j → HoldI (SelectedBind w es) j →
    HoldI (CWM w (c.widening A L) A) j → c.prog.definitions[j.definition]? = some D →
    D.member l = some m → (A.member j.definition l).rank < R →
    ReadBudget w es ⟨j.frame l,m.expr⟩ (M j.definition l)

theorem argument_path_budget (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {R M} (lower : LowerMembers c A L es M R) {E Φ os}
    (path : OperandEnv c.prog A L.rows (fun d => levelEnv M M M d) E Φ os)
    (good : GoodF (c.accepting A L) A Φ) (frame : ForceFrame c A L es Φ) :
    ∀ X : Ann, X.rank < R → BudgetEnv c A L es E Φ os X False := by
  induction path with
  | @root i ow ty =>
    intro X rank
    refine ⟨rfl, (fun k t pos op l b hk => by simp [Frame.bound] at hk), ?_, ?_, ?_, fun h => h.elim⟩
    · intro l D m hd hm below
      exact lower i l D m (goodF_instance good) (TS.frameW_inv ty).2.1 frame.selected.instance'
        frame.made.instance' hd hm (by unfold Ann.Below at below; dsimp only [Frame.instance] at below; omega)
    · intro j l D m gi jt sel made hd hm lt
      exact lower j l D m gi jt sel made hd hm (lt_trans lt rank)
    · intro j l D m _ gi jt sel made hd hm le
      exact lower j l D m gi jt sel made hd hm (lt_of_le_of_lt le rank)
  | @push E Φ os Γ ns op l b a al ab parent occ ty hb pa t pos ih =>
    cases Φ with
    | mk i bs ow =>
      have gf := goodF_cons good
      have fs : ForceFrame c A L es (.mk i bs ow) := ⟨CntS.holdF_tail frame.selected, CntS.holdF_tail frame.made⟩
      intro X rank
      apply (ih gf fs X rank).push hb
      intro below
      have small : al.rank < R := by unfold NotAboveP at below; omega
      exact mixed_struct hS hT _ (Nat.lt_succ_self _)
        ⟨⟨Γ, ns, OccR.operand occ hb pa, ty⟩,gf,fs.selected⟩ fs.made (notAbove_refl _)
        (ih gf fs al small) (Or.inr (occR_part_inner occ (by rw [Expr.parts_of_bodyOp hb,pa]; simp)))

theorem mixed_argument (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {R M} (lower : LowerMembers c A L es M R) {j : Instance} {l : Nat} {x : Expr} {Ψ : Frame}
    (sel : HoldI (SelectedBind (c.accepting A L) es) j)
    (made : HoldI (CWM (c.accepting A L) (c.widening A L) A) j)
    (bound : j.argument l = some (.pending x Ψ)) (rank : (A.member j.definition l).rank ≤ R) :
    ReadBudget (c.accepting A L) es ⟨Ψ,x⟩ (argCnt c.prog A L.rows M j.definition l) := by
  obtain ⟨E,a,Γ,ns,os,path,occ,ty,good,inner,small,cost⟩ :=
    argument_occurrence (famW_accepting hS) L.rows M (argApp_of_madeLM made.holds.1) bound
  have fs : ForceFrame c A L es Ψ := by
    constructor
    · cases CntS.HoldI.argument sel bound with | pending h => exact h
    · cases CntS.HoldI.argument made bound with | pending h => exact h
  exact (mixed_struct hS hT _ (Nat.lt_succ_self _) ⟨⟨Γ,ns,occ,ty⟩,good,fs.selected⟩
    fs.made (notAbove_refl _) (argument_path_budget hS hT lower path good fs a (lt_of_lt_of_le small rank))
    (Or.inr inner)).mono cost

/-- An arbitrary computed member, including in an instance absent from the original
memo. Same-rank names keep the row budget, row projections consume one, and lower
ranks restart with the full table. -/
theorem mixed_mc (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {j : Instance} {l n : Nat} {D : Definition} {m : MemberDecl}
    (good : GoodI (c.accepting A L) A j) (ty : InstTyW c.prog A j)
    (held : HoldI (SelectedBind (c.accepting A L) es) j)
    (made : HoldI (CWM (c.accepting A L) (c.widening A L) A) j)
    (hd : c.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (available : L.rows + 1 - Key.rows j.path ≤ n) :
    ReadBudget (c.accepting A L) es ⟨j.frame l,m.expr⟩ (mc c.prog A L.rows n j.definition l) := by
  let w := c.accepting A L
  let N := L.rows
  suffices all : ∀ n d l (j : Instance) D m, j.definition = d → GoodI w A j →
      InstTyW c.prog A j → HoldI (SelectedBind w es) j → HoldI (CWM w (c.widening A L) A) j →
      c.prog.definitions[d]? = some D → D.member l = some m → N + 1 - Key.rows j.path ≤ n →
      ReadBudget w es ⟨j.frame l,m.expr⟩ (mc c.prog A N n d l) by
    exact all n _ l j D m rfl good ty held made hd hm available
  apply mc.induct c.prog A N
  · intro rows d l m found low row arg j D m' defn gi jt hs hmade hD field hn
    subst d
    rw [hD, Option.bind_some, field] at found
    cases found
    rw [mc]
    simp only [hD, Option.bind_some, field]
    apply mixed_struct hS hT _ (Nat.lt_succ_self _) (member_site_check gi jt hs hD field)
      (hmade.frame l) (notAbove_refl _) _ (Or.inl trivial)
    refine ⟨rfl, fun k t pos op src b hk => by simp [Instance.frame, Frame.bound] at hk,
      ?_, ?_, ?_, ?_⟩
    · intro p D' m' hd' hm' below
      dsimp only [Instance.frame, Frame.instance] at below hd' ⊢
      simp only [below, ↓reduceDIte]
      apply low _ p below j D' m' rfl gi jt hs hmade hd' hm'
      split <;> first | exact Nat.sub_le _ _ | exact hn
    · intro u p D' m' gu tu su mu hd' hm' smaller
      dsimp only
      simp only [show (A.member u.definition p).Below (A.member j.definition l) from Or.inl smaller,
        smaller, ↓reduceDIte]
      exact arg _ p smaller u D' m' rfl gu tu su mu hd' hm' (Nat.sub_le _ _)
    · intro u p D' m' child gu tu su mu hd' hm' le
      obtain ⟨_,rm,pos,_,_,_,rfl⟩ := child
      have extra := rows_row j.path rm.label pos
      have limit : Key.rows (j.path ++ [.label rm.label,.position pos]) ≤ N := by cases gu with | mk h _ => exact h
      have posRows : 0 < rows := by omega
      have next : N + 1 - Key.rows (j.path ++ [.label rm.label,.position pos]) ≤ rows - 1 := by omega
      dsimp only [Instance.frame,Frame.instance,Instance.definition] at le hd' ⊢
      simp only [posRows,le,and_self,↓reduceDIte]
      exact row _ p ⟨posRows,le⟩ _ D' m' rfl gu tu su mu hd' hm' next
    · intro _ p x Ψ bound le
      apply mixed_argument hS hT (R := (A.member j.definition l).rank) _ hs hmade bound le
      intro u p' D' m' gu tu su mu hd' hm' smaller
      simp only [smaller,↓reduceDIte]
      exact arg _ p' smaller u D' m' rfl gu tu su mu hd' hm' (Nat.sub_le _ _)
  · intro rows d l missing _ _ _ j D m _ _ _ _ _ hd' hm'
    simp [hd',hm'] at missing

end Lemma.Link.RoomCount.MustSplit
