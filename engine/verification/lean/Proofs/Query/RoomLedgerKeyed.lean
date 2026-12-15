module
public import Proofs.Query.RoomLedgerEw

/-! A Top list pays for shared frames. A pinned list instead pays for the
physical scan, including every repeated position. Both use the same site. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.AbsStep Lemma.Ir.Record
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.QueryAStep
  Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS

variable {w : World} {A : Annotations} {L : Limits} {N : Nat} {π : Place} {o : Occ}
  {M : Memo} {Φ : Frame} {l : Expr} {Cr Cost : Place → Nat}

theorem pinned_scan_le (F : FamWorld w A L) (good : GoodP w A π)
    (pin : PinAt w A M π.frame Φ) (form : π.expr = o.e) (visits : KeyVisits w A N π o)
    (shared : keyCharge w π ≤ cKey w.ctx.prog (o.kidW w.ctx.prog A N) o.e)
    (hx : π.expr = .unique l ∨ π.expr = .index l) :
    pinnedBill w ⟨π.frame,l⟩ + keyCharge w π ≤
      (3 + 2 * κ w.ctx.prog) * lenOf (M ⟨Φ,l⟩) + 2 + cKey w.ctx.prog (o.kidW w.ctx.prog A N) o.e := by
  by_cases top : MayBePresent w ⟨π.frame,l⟩
  · have zero : pinnedBill w ⟨π.frame,l⟩ ≤ 0 := by
      refine csSup_le' ?_
      rintro n ⟨v,ts,hp,-,-⟩
      exact (ew_closed hp top).elim
    omega
  have list : keyList? π.expr = some l := by rcases hx with h | h <;> rw [h] <;> rfl
  have zero : keyCharge w π = 0 := by simp [keyCharge,list,top]
  have budget : cKey w.ctx.prog (o.kidW w.ctx.prog A N) o.e =
      (o.kidW w.ctx.prog A N 0).ei * κ w.ctx.prog :=
    ite_eq_left ⟨l,form ▸ hx⟩
  rw [zero,Nat.add_zero,budget]
  have ok := (F.ranked.operand good (Or.inr (Or.inr hx))).1
  refine csSup_le' ?_
  rintro n ⟨v,ts,hp,hv,rfl⟩
  have out := (hp _).mpr rfl
  have positions := (visits l hx).of_list out hv
  rw [pin _ _ ok top out,lenOf_asList hv]
  unfold keyedBill
  calc
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left (κ w.ctx.prog)
      (Nat.add_le_add_left positions ts.length)) _
    _ = _ := by ring

theorem keyed_site (F : FamWorld w A L) (good : GoodP w A π) (pin : PinAt w A M π.frame Φ)
    {lf : Frame → Frame} (lift : lf π.frame = Φ) {families : Nat} (count : families ≤ 2)
    (form : π.expr = o.e) (ordinary : ¬ π.expr.IsSizeOf) (scan : ¬ Junction π.expr)
    (counts : KeyVisits w A N π o ∧ keyCharge w π ≤ cKey w.ctx.prog (o.kidW w.ctx.prog A N) o.e ∧
      nd w π ≤ memberCells w.ctx.prog A N o π.frame) (key : KeyRule π.expr) :
    families * producerDr w (fun p => M ⟨lf p.frame,p.expr⟩) Cr Cost (keyedCost w) (ewDb w) π ≤
      Cm * siteCells w.ctx.prog A N M o π.frame Φ := by
  have split := producer_split (M := M) (Cr := Cr) (Cost := Cost) (Db := ewDb w)
    (Ck := keyedCost w) lift form ordinary scan counts.2
  apply LE.le.trans (Nat.mul_le_mul_right _ count)
  apply LE.le.trans _ (Nat.mul_le_mul_left Cm (Nat.le_add_right (frameCells w.ctx.prog A N M o Φ) _))
  have keyed (l : Expr) (hx : π.expr = .unique l ∨ π.expr = .index l) :=
    pinned_scan_le F good pin form counts.1 counts.2.1 hx
  obtain ⟨Ψ,x⟩ := π
  change x = o.e at form
  change KeyRule x at key
  cases x <;> simp only [KeyRule] at key
  case lookup t ks =>
    have read := Nat.mul_le_mul_right (1 + ks.length)
      (show 15 ≤ 3 * (5 + o.W.ops.length) by omega)
    simp [drAS,lookupBill,helperAllowance,frameCells,← form,memberCells,cMember,findCharge,findKind,
      Expr.IsGiven,appParts,Λ,rd0,rd1,rd,rc,s0,shape,cKey,Cm,keyCharge,keyList?] at split ⊢
    omega
  all_goals
    rename_i l
    specialize keyed l (by simp)
    have read := Nat.mul_le_mul_right (1 + (1 + κ w.ctx.prog) * (lenOf (M ⟨Φ,l⟩) + 1))
      (show 15 ≤ 3 * (5 + o.W.ops.length) by omega)
    simp [drAS,keyedCost,helperAllowance,frameCells,← form,memberCells,cMember,findCharge,findKind,
      Expr.IsGiven,appParts,Λ,rd0,rd1,rc,s0,shape,operandLength,Expr.parts,cKey,Cm] at split keyed ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at read keyed ⊢
    omega

end Lemma.Link.QueryTop
