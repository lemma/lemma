module
public import Proofs.Query.RoomLedgerEndTree

/-! The three short-circuit loops use the pinned operand. Map uses its
pinned result. At an end, the original frame determines which occurrence
count bounds the Pass tree, including a zero binder in an accepting frame. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.AbsStep
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.OutcomeReach
  Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.QueryAStep
  Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.QueryLists

variable {w : World} {A : Annotations} {L : Limits} {π : Place} {o : Occ}
  {M : Memo} {Φ Ψ : Frame} {l b : Expr} {Cr Cost Ck : Place → Nat}
  {first : Bool} {N families : Nat}

theorem end_leaves_eq (P : Program) (A : Annotations) (N : Nat) (mode : Bool)
    (E : Room.Env) (a : Ann) (form : endX first l = o.e) :
    Λ P A N mode E o.e a = 3 + (kidCnt P A N mode E o.e a 0).ei := by
  have eq : Λ P A N mode E o.e a = 2 + (cntB P A N mode E o.e a).v := by
    rw [← form]; cases first <;> rfl
  rw [eq,RoomQ.cntB_unfold,← form]
  cases first <;> change 2 + (1 + _) = 3 + _ <;> rw [← Nat.add_assoc] <;> rfl

theorem end_cells (P : Program) (A : Annotations) (N : Nat) (M : Memo) (Ψ Φ : Frame)
    (form : endX first l = o.e) :
    let n := if Concrete Ψ then (o.kidC P A N 0).ei else (o.kidW P A N 0).ei
    28 * (3+n) + 4 * lenOf (M ⟨Φ,o.e⟩) ≤ siteCells P A N M o Ψ Φ := by
  have fixed := s0_ge o.W o.e
  have base : 28 * (3 + (o.kidC P A N 0).ei) + 4 * lenOf (M ⟨Φ,o.e⟩) ≤
      frameCells P A N M o Φ := by
    unfold frameCells
    rw [end_leaves_eq P A N true o.C o.a form,Nat.mul_comm 28]
    change (3 + (kidCnt P A N true o.C o.e o.a 0).ei) * 28 + _ ≤ _
    apply LE.le.trans _ (Nat.le_add_right _ _)
    apply LE.le.trans _ (Nat.le_add_right _ _)
    apply LE.le.trans _ (Nat.le_add_right _ _)
    rw [Nat.mul_add _ (_ + _)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (fixed.trans (Nat.le_add_right _ _)))
      ((Nat.mul_le_mul_left 4 (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have extra : 28 * (3 + (o.kidW P A N 0).ei) ≤ abstractCells P A N o := by
    unfold abstractCells
    rw [end_leaves_eq P A N false o.W o.a form,Nat.mul_comm 28]
    exact (Nat.mul_le_mul_left _ (fixed.trans (Nat.le_add_right _ _ |>.trans
      (Nat.le_add_right _ _)))).trans (Nat.le_add_right _ _)
  unfold siteCells
  split_ifs <;> omega

theorem end_demand_room (form : endX first l = o.e) (room : o.rrOne w.ctx.prog A N ≤ 2 ^ 56)
    (el : AtMost (ElemPl w ⟨Ψ,l⟩) (o.kidW w.ctx.prog A N 0).el) :
    asDem w ⟨Ψ,endX first l⟩ ≤ 2 ^ 56 := by
  apply LE.le.trans _ room
  have all := (AtMost.singleton (⟨Ψ,l⟩ : Place)).union el
  apply AtMost.ncard
  refine all.mono (fun _ h => end_demand h) ?_
  unfold Occ.rrOne Occ.rdW
  rw [← form]
  cases first <;> simp [endX,rd0,rd,rd1,Expr.bodyOp?]

theorem end_site (F : FamWorld w A L) (reach : Reached w A ⟨Ψ,endX first l⟩)
    (count : families ≤ 2) (form : endX first l = o.e)
    (room : o.rrOne w.ctx.prog A N ≤ 2 ^ 56) (ends : EndCounts w A N ⟨Ψ,endX first l⟩ o) :
    families * drAS w Cr Cost (dxOf w Cr Cost (ewDb w)) Ck ⟨Ψ,endX first l⟩ ≤
      Cm * siteCells w.ctx.prog A N M o Ψ Φ -
        families * helperAllowance w.ctx.prog A N M o Ψ Φ := by
  apply Nat.le_sub_of_add_le
  rw [← Nat.mul_add]
  apply LE.le.trans (Nat.mul_le_mul_right _ count)
  obtain ⟨el,ei⟩ := ends first l rfl
  dsimp only at el ei
  have dem := end_demand_room form room el
  obtain ⟨nodes,wit⟩ := end_nodes F reach ei
  have helper : helperAllowance w.ctx.prog A N M o Ψ Φ = 6 + 2 * lenOf (M ⟨Φ,o.e⟩) := by
    cases first <;> simp [helperAllowance,← form,endX,memberCells,cMember,findCharge,findKind,
      Expr.IsGiven,cKey]
  have step : drAS w Cr Cost (dxOf w Cr Cost (ewDb w)) Ck ⟨Ψ,endX first l⟩ =
      asT w ⟨Ψ,endX first l⟩ .pass * 12 + min (Cr ⟨Ψ,endX first l⟩) 2 +
        (asDem w ⟨Ψ,endX first l⟩ - 2 ^ 56) + 2 * asWit w ⟨Ψ,l⟩ := by cases first <;> rfl
  rw [step,helper]
  apply LE.le.trans _ (Nat.mul_le_mul_left Cm (end_cells w.ctx.prog A N M Ψ Φ form))
  simp only [Cm]
  omega

theorem list_site (F : FamWorld w A L) (reach : Reached w A π) (pin : PinAt w A M π.frame Φ)
    (count : families ≤ 2) (form : π.expr = o.e) (room : o.rrOne w.ctx.prog A N ≤ 2 ^ 56)
    (ends : EndCounts w A N π o) (rule : ListRule π.expr) :
    families * drAS w (foldCr (listCr Cr)) (foldCost (listCost w Cost))
      (dxOf w (foldCr (listCr Cr)) (foldCost (listCost w Cost)) (ewDb w)) Ck π ≤
      Cm * siteCells w.ctx.prog A N M o π.frame Φ -
        families * helperAllowance w.ctx.prog A N M o π.frame Φ := by
  obtain ⟨Ψ,x⟩ := π
  change x = o.e at form
  change ListRule x at rule
  cases x <;> simp only [ListRule] at rule
  case first => exact end_site (first := true) F reach count form room ends
  case last => exact end_site (first := false) F reach count form room ends
  all_goals
    apply Nat.le_sub_of_add_le
    rw [← Nat.mul_add]
    apply LE.le.trans (Nat.mul_le_mul_right _ count)
    refine LE.le.trans ?_ (Nat.mul_le_mul_left Cm (Nat.le_add_right (frameCells w.ctx.prog A N M o Φ) _))
  case map l b =>
    have len := pin_at_length (reached_good reach) pin
    have dem := asDem_map_le_two w Ψ l b
    simp [drAS,dxOf,mapDr,foldCr,foldCost,Folded,listCost,listCr,helperAllowance,frameCells,
      ← form,memberCells,cMember,findCharge,findKind,Expr.IsGiven,appParts,Λ,rd0,rd1,rd,rc,s0,
      shape,cKey,Cm]
    omega
  all_goals
    rename_i l b
    have len := body_pin_length (l := l) (e := b) F (reached_good reach) pin rfl
    change pinLen w ⟨Ψ,l⟩ ≤ _ at len
    have read := Nat.mul_le_mul_right (1 + (lenOf (M ⟨Φ,l⟩) + 1))
      (show 15 ≤ 3 * (5 + o.W.ops.length) by omega)
    simp [drAS,dxOf,helperAllowance,frameCells,← form,memberCells,cMember,findCharge,findKind,
      Expr.IsGiven,appParts,Λ,rd0,rd1,rc,s0,shape,operandLength,Expr.parts,cKey,Cm]
    omega

end Lemma.Link.QueryTop
