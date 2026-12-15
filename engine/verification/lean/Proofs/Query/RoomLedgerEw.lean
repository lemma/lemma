module
public import Proofs.Query.QueryAStepEw
public import Proofs.Query.RoomLedgerHelperSite

/-! Charge the fixed operand at the lifted frame of the same occurrence.
The ordinary read terms cover two accepting families even after reserving
the helper allowance. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.AbsStep
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.QueryAStep
  Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS

variable {w : World} {A : Annotations} {L : Limits} {N : Nat} {π : Place} {o : Occ}
  {M : Memo} {Φ : Frame} {l e : Expr} {Cr Cost Ck : Place → Nat}

theorem pin_at_length {Ψ : Frame} (ok : GoodP w A ⟨Ψ,l⟩) (pin : PinAt w A M Ψ Φ) :
    pinLen w ⟨Ψ,l⟩ ≤ lenOf (M ⟨Φ,l⟩) := by
  refine csSup_le' ?_
  rintro n ⟨v,ts,hp,hv,rfl⟩
  rw [pin _ _ ok (ew_closed hp) ((hp _).mpr rfl),lenOf_asList hv]

theorem body_pin_length (F : FamWorld w A L) (good : GoodP w A π)
    (pin : PinAt w A M π.frame Φ) (op : π.expr.bodyOp? = some (l,e)) :
    pinLen w ⟨π.frame,l⟩ ≤ lenOf (M ⟨Φ,l⟩) := by
  have ok := (F.ranked.operand good (l := l) (.inl (by rw [op]; rfl))).1
  exact pin_at_length ok pin

theorem ew_pin_length (F : FamWorld w A L) (good : GoodP w A π)
    (pin : PinAt w A M π.frame Φ) (hx : EwX π.expr l e) :
    pinLen w ⟨π.frame,l⟩ ≤ lenOf (M ⟨Φ,l⟩) := by
  have op : π.expr.bodyOp? = some (l,e) := by
    rcases hx with eq | ⟨_,eq⟩ | ⟨_,eq⟩ | eq <;> rw [eq] <;> rfl
  exact body_pin_length F good pin op

theorem ew_site (F : FamWorld w A L) (good : GoodP w A π) (pin : PinAt w A M π.frame Φ)
    {families : Nat} (count : families ≤ 2) (form : π.expr = o.e) (hx : EwX π.expr l e) :
    families * drAS w Cr Cost (dxOf w Cr Cost (ewDb w)) Ck π ≤
      Cm * siteCells w.ctx.prog A N M o π.frame Φ -
        families * helperAllowance w.ctx.prog A N M o π.frame Φ := by
  apply Nat.le_sub_of_add_le
  rw [← Nat.mul_add]
  apply LE.le.trans (Nat.mul_le_mul_right _ count)
  apply LE.le.trans _ (Nat.mul_le_mul_left Cm (Nat.le_add_right (frameCells w.ctx.prog A N M o Φ) _))
  have pinBound := ew_pin_length F good pin hx
  obtain ⟨Ψ,x⟩ := π
  change x = o.e at form
  change EwX x l e at hx
  change pinLen w ⟨Ψ,l⟩ ≤ _ at pinBound
  have read := Nat.mul_le_mul_right (1 + (lenOf (M ⟨Φ,l⟩) + 1))
    (show 15 ≤ 3 * (5 + o.W.ops.length) by omega)
  have dx := ew_dx (w := w) (Φ := Ψ) (Cr := Cr) (Cost := Cost) hx
  rcases hx with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl
  all_goals
    simp [drAS,dx,helperAllowance,frameCells,← form,memberCells,cMember,findCharge,findKind,
      Expr.IsGiven,appParts,Λ,rd0,rd1,rc,s0,shape,operandLength,Expr.parts,cKey,Cm]
    omega

end Lemma.Link.QueryTop
