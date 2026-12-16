module
public import Proofs.Query.RoomLedgerGivenStep

/-! A supplied request searches a chain. A bound argument or fallback can
branch only at its actual read, including a thunk in a foreign frame. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.AbsStep
  Lemma.Ir.Demand Lemma.Ir.OutcomeReach Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Link.QueryAStep Lemma.Link.QuerySearch Lemma.Link.QueryLists Lemma.Link.RoomCount
  Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit

variable {w : World} {A : Annotations} {L : Limits} {π : Place} {Φ : Ir.Frame}
  {l : Nat} {fb : Option Expr} {Cr Cost : Place → Nat}

theorem given_leaves (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.given l fb⟩)
    (hc : Φ.instance.argument l ≠ none ∨ w.ctx.req (Φ.keyOf l) = none)
    {k : Cnt} (cnt : CntOK w ⟨Φ,.given l fb⟩ k) :
    PassLeaves w ⟨Φ,.given l fb⟩ (3 + k.v) := by
  rintro R gs ⟨-,rep,dem,parts⟩
  obtain ⟨_,H,-,hW⟩ := QueryAStep.reached_hyp reach
  let K := SK w.ctx R gs .pass ⟨Φ,.given l fb⟩
  have ne : ¬ (⟨Φ,.given l fb⟩ : Place).IsElement := by rintro ⟨_,h,_⟩; cases h
  have ht : SearchTotal w.ctx ⟨Φ,.given l fb⟩ K [] := searchTotal_searched H
    (qWorld_rowsFixed hW) rep (fun p hp => reached_good (reached_demand reach (dem p hp)))
    (reached_good reach) ne (show Searched (.given l fb) from trivial)
  change leafCount K [] gs.length ≤ _
  cases gs.length with
  | zero => simp only [leafCount]; omega
  | succ d =>
    cases hk : K [] with
    | leaf => rw [leafCount_leaf (by rw [hk]; trivial)]; omega
    | branch q ws =>
      obtain ⟨need,hq,hws,-⟩ := kindOf_branch hk
      obtain ⟨M,rs,o,-,step,miss⟩ := stepRes_need need (ht [] (.nil []))
      have mem := firstMissing_mem miss
      rcases given_forward hc step with rfl | ⟨p,rfl,fwd⟩
      · cases mem
      obtain rfl := List.mem_singleton.mp mem
      have width : ws.length ≤ 3 + k.v := by
        rw [hws]
        exact (witnesses_le_asWit (rep q hq) (parts q hq) w.ctx .pass).trans
          (forward_wit F reach (by simp [Expr.IsSizeOf]) (dem q hq)
            (fun v hv => forward_out reach ne rfl hv.1 (fwd _)) cnt)
      have child := single_read_children (m := .pass) ht (by
        intro M rs o hs
        rcases given_forward hc hs with rfl | ⟨_,rfl,-⟩ <;> simp) hk
      simp only [leafCount,hk,List.nil_append]
      rw [sumBelow_congr (g' := fun _ => 1) (fun j hj => leafCount_leaf (child j hj) d)]
      exact (sumBelow_le_mul (g := fun _ => 1) (B := 1) (fun _ => le_rfl) ws.length).trans (by omega)

/-- Use the demand theorem at one occurrence frame. The concrete and wide
environments agree on the definition but can have different binder counts. -/
theorem given_step_le {Dx Ck : Place → Nat} {o : Occ} {E : Room.Env} {k : Cnt}
    (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.given l fb⟩)
    (form : o.e = .given l fb) (hd : E.d = Φ.instance.definition)
    (cnt : CntOK w ⟨Φ,.given l fb⟩ k) :
    drAS w (foldCr (listCr (immediateCr (nameBinderCr (givenCr w Cr)))))
      (foldCost (listCost w (immediateCost (nameBinderCost (givenCost Cost))))) Dx Ck
      ⟨Φ,.given l fb⟩ ≤ 50 + 12 * k.v + 14 * max 1 (supRd w.ctx.prog A L.rows E.d l) := by
  have tree := givenCount_at_demand (o := {o with F := 1, C := E}) (N := L.rows)
    reach form hd le_rfl F.hyp.rows.le (cap := 3 + k.v) (by omega)
    (fun h => given_leaves F reach (h.imp_right And.left) cnt)
  simp [drAS,foldCr,foldCost,Folded,listCr,listCost,immediateCr,immediateCost,
    Immediate,Fam.leaf,nameBinderCr,nameBinderCost,Fam.nameBinder,givenCr,givenCost,
    Expr.IsGiven,modeOf,searchDr]
  cases tree with
  | leaves nodes demands reads | chain nodes demands reads =>
    simp only [Occ.rdC,form,rd0,rd,readSupply_prepared,rd1,Nat.one_mul,Nat.zero_mul,Nat.add_zero] at demands
    omega

theorem given_site {Dx Ck : Place → Nat} {families : Nat} {o : Occ} {M : Memo}
    (F : FamWorld w A L) (reach : Reached w A π) (count : families ≤ 2)
    (form : π.expr = o.e) (rule : π.expr.IsGiven)
    (defs : o.W.d = π.frame.instance.definition ∧ (Concrete π.frame → o.C.d = π.frame.instance.definition))
    (counts : CntOK w π (cnt w.ctx.prog A L.rows o.W o.e o.a) ∧
      (Concrete π.frame → CntOK w π (cntB w.ctx.prog A L.rows true o.C o.e o.a))) :
    families * drAS w (foldCr (listCr (immediateCr (nameBinderCr (givenCr w Cr)))))
      (foldCost (listCost w (immediateCost (nameBinderCost (givenCost Cost))))) Dx Ck π ≤
      Cm * siteCells w.ctx.prog A L.rows M o π.frame Φ -
        families * helperAllowance w.ctx.prog A L.rows M o π.frame Φ := by
  obtain ⟨Ψ,x⟩ := π
  cases x <;> simp only [Expr.IsGiven] at rule
  rename_i l fb
  have he : o.e = .given l fb := form.symm
  let P := w.ctx.prog
  let N := L.rows
  have helper : helperAllowance P A N M o Ψ Φ =
      6 + 2 * lenOf (M ⟨Φ,o.e⟩) + (15 + 2 * lenOf (M ⟨Φ,o.e⟩)) := by
    simp [helperAllowance,he,memberCells,cMember,findCharge,QueryWorld.findKind,Expr.IsGiven,cKey]
  have leaves (b : Bool) (E : Room.Env) :
      Λ P A N b E o.e o.a = 1 + (cntB P A N b E o.e o.a).v := by rw [he]; rfl
  have reads (b : Bool) (E : Room.Env) :
      rd0 P A N b E o.e o.a = max 1 (supRd P A N E.d l) := by rw [he]; rfl
  have fixed := s0_ge o.W o.e
  have concrete : 28 * (1 + (cntB P A N true o.C o.e o.a).v) +
      4 * (lenOf (M ⟨Φ,o.e⟩) + 1) + 15 * max 1 (supRd P A N o.C.d l) + 16 ≤
      frameCells P A N M o Φ := by
    unfold frameCells
    rw [leaves,reads,show appParts o.e o.W.ops.length = 0 by rw [he]; rfl,Nat.mul_comm 28]
    have base := Nat.mul_le_mul_left (1 + (cntB P A N true o.C o.e o.a).v) fixed
    have length := Nat.le_mul_of_pos_left (4 * (lenOf (M ⟨Φ,o.e⟩) + 1))
      (show 0 < 1 + (cntB P A N true o.C o.e o.a).v by omega)
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.sub_zero] at base length ⊢
    omega
  have wide : 28 * (1 + (cnt P A N o.W o.e o.a).v) + 15 * max 1 (supRd P A N o.W.d l) ≤
      abstractCells P A N o := by
    unfold abstractCells Occ.rdW cnt
    rw [leaves,reads,Nat.mul_comm 28]
    have base := Nat.mul_le_mul_left (1 + (cntB P A N false o.W o.e o.a).v) fixed
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at base ⊢
    omega
  apply Nat.le_sub_of_add_le
  rw [← Nat.mul_add,helper]
  apply LE.le.trans (Nat.mul_le_mul_right _ count)
  have pay {E : Room.Env} {k : Cnt} (hd : E.d = Ψ.instance.definition)
      (hc : CntOK w ⟨Ψ,.given l fb⟩ k) :=
    given_step_le (Cr := Cr) (Cost := Cost) (Dx := Dx) (Ck := Ck) F reach he hd hc
  dsimp only [P,N] at concrete wide
  simp only [siteCells,Cm]
  split
  · rename_i hc
    have step := pay (defs.2 hc) (counts.2 hc)
    omega
  · have step := pay defs.1 counts.1
    omega

end Lemma.Link.QueryTop
