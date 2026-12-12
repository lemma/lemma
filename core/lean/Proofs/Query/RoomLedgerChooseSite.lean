module
public import Proofs.Query.RoomLedgerChooseStep
public import Proofs.Query.RoomLedgerEntryRetry
import Proofs.Bytes.Reads

/-! The default and each possible branch are paid at their own operand
index. Both entry modes use the original bindings for these counts and
retain the concrete allowance for the result at the lifted frame. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.AbsStep
  Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.OutcomeReach
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.QueryAStep
  Lemma.Link.QuerySearch Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS
  Lemma.Link.RoomCount.MustSplit Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits} {π : Place} {o : Occ}
  {c : Ctx} {es : List Entry} {e : Entry} {Φ : Ir.Frame} {d : Expr}
  {bs : List (Expr × Expr)} {ty : Ty}

noncomputable def entryCr (w : World) : Place → Nat :=
  foldCr (listCr (immediateCr (nameBinderCr (givenCr w (projectCr (pairCr (unitCr chooseCr)))))))

noncomputable def entryCost (w : World) : Place → Nat :=
  foldCost (listCost w (immediateCost (nameBinderCost (givenCost
    (projectCost (pairCost w (unitCost chooseCost)))))))

noncomputable def entryStep (w : World) : Place → Nat :=
  drAS w (entryCr w) (entryCost w) (dxOf w (entryCr w) (entryCost w) (ewDb w)) (keyedCost w)

theorem choose_bill :
    entryStep w ⟨Φ,.choose d bs ty⟩ =
      searchDr w ⟨Φ,.choose d bs ty⟩ .cond (bs.length + 1) 7 := by
  simp [entryStep,entryCr,entryCost,drAS,modeOf,foldCr,foldCost,Folded,listCr,listCost,
    immediateCr,immediateCost,Immediate,Fam.leaf,nameBinderCr,nameBinderCost,Fam.nameBinder,
    givenCr,givenCost,Expr.IsGiven,projectCr,projectCost,Fam.project,pairCr,pairCost,ListPair,
    unitCr,unitCost,Fam.unit,chooseCr,Expr.operandCount,chooseCost]

theorem choose_step_le (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.choose d bs ty⟩)
    {K : Nat → Cnt}
    (kids : ∀ i x, (Expr.choose d bs ty).parts[i]? = some x → CntOK w ⟨Φ,x⟩ (K i)) :
    let b := ((List.range bs.length).map fun i => 4 + (K (2*i+2)).v).sum + 3 + (K 0).v
    2 * (entryStep w ⟨Φ,.choose d bs ty⟩ + 6) ≤
      Cm * (b * 28 + 15 * (Expr.choose d bs ty).parts.length) := by
  have nodes := choose_tree F reach kids
  have reads := choose_reads (w := w) (Φ := Φ) (d := d) (bs := bs) (ty := ty)
  rw [choose_bill,searchDr]
  simp only [Expr.parts,List.length_cons,Lemma.Bytes.flatMap_pairs_length,Cm] at reads ⊢
  omega

theorem choose_site {families : Nat} {M : Memo} (F : FamWorld w A L) (reach : Reached w A π)
    (count : families ≤ 2) (form : π.expr = o.e) (rule : π.expr = .choose d bs ty)
    (counts : PartCounts w A L.rows π o) :
    families * entryStep w π ≤ Cm * siteCells w.ctx.prog A L.rows M o π.frame Φ -
      families * helperAllowance w.ctx.prog A L.rows M o π.frame Φ := by
  obtain ⟨Ψ,x⟩ := π
  change x = _ at rule
  subst x
  have he : o.e = .choose d bs ty := form.symm
  let mode := decide (Concrete Ψ)
  have hc : mode = true ↔ Concrete Ψ := decide_eq_true_iff
  have bound := choose_step_le F reach (counts mode hc)
  apply Nat.le_sub_of_add_le
  rw [← Nat.mul_add]
  apply LE.le.trans (Nat.mul_le_mul_right _ count)
  refine LE.le.trans ?_ (ordinary_search_cells (bill := 28) (by rw [he]; simp [Junction])
    (by rw [he]; rfl) (by unfold s0; omega) (by unfold s0; omega) mode hc)
  simp only [he,Λ,rd0,rd] at bound ⊢
  simp at bound
  simp [helperAllowance,memberCells,cMember,findCharge,findKind,Expr.IsGiven,cKey,he]
  omega

theorem remaining_choose {x : Expr} (scan : ¬ Junction x) (ew : ¬ ∃ l e, EwX x l e)
    (key : ¬ KeyRule x) (fold : ¬ Folded x) (rule : ¬ ListRule x) (imm : ¬ Immediate x)
    (nb : ¬ Fam.nameBinder x) (given : ¬ x.IsGiven) (project : ¬ Fam.project x)
    (pair : ¬ ListPair x) (unit : ¬ Fam.unit x) : ∃ d bs ty, x = .choose d bs ty := by
  cases x <;> simp [Junction,EwX,KeyRule,Folded,ListRule,Immediate,Fam.leaf,Fam.nameBinder,
    Expr.IsGiven,Fam.project,ListPair,Fam.unit] at scan ew key fold rule imm nb given project pair unit ⊢

theorem query_choose_charges (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : queryCharges hS hT he (entryStep (c.widening A L)) := by
  let w := c.widening A L
  intro t run
  let s := ordinaryAt .query w A e.place (queryRuns hS hT he) t
  constructor
  intro P π inside scan ew key fold rule imm nb given project pair unit d D defn ro root x node Φ frame lift
  obtain ⟨_,_,_,op⟩ := remaining_choose scan ew key fold rule imm nb given project pair unit
  have mem := (Finset.mem_filter.mp (Finset.mem_filter.mp inside).1).1
  obtain ⟨good,cw⟩ := queryRuns_frame hS hT he mem
  obtain ⟨_,_,_,rt,ask,done⟩ := Finset.mem_filter.mp mem
  have pos := forall₂_mem_zip (CntS.rootNodes_pos (famW_widening hS) L.rows
    (hN_of_reqRowsIn hS.intake.2.2) le_rfl false (gMemo w A) liftOK_liftF defn root
    (instS_defn (w := w) (A := A) s d) (c.prog.framesOf A L.rows d) (c.prog.framesOf A L.rows d))
    x node
  have site := pos.2.2 Φ frame π.frame (congrArg Place.frame lift) good.inv.2
    (legitA_of_cw cw) (goodP_instTyW good)
  have form : π.expr = x.2.e := (congrArg Place.expr lift).trans pos.1
  exact choose_site (famW_widening hS) (reached_qAsk hS hT he rt ask done) (by decide) form op
    (query_part_counts hS site form good cw (by rw [op]; simp) (by rw [op]; rfl))

theorem must_choose_charges (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : mustCharges hS hT he (entryStep (c.accepting A L)) := by
  let w := c.accepting A L
  let u := c.widening A L
  intro t run b
  let s := ordinaryAt .must w A e.place (mustRuns hS hT he) t
  have mem := fun p (h : p ∈ s) => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  have checks := fun p h => mustRuns_frame hS hT he (mem p h)
  constructor
  intro P π inside scan ew key fold rule imm nb given project pair unit d D defn ro root x node Φ frame lift
  obtain ⟨_,_,_,op⟩ := remaining_choose scan ew key fold rule imm nb given project pair unit
  have h := (Finset.mem_filter.mp inside).1
  obtain ⟨good,force⟩ := checks π h
  obtain ⟨_,_,_,rt,ask,done⟩ := Finset.mem_filter.mp (mem π h)
  have typed := fun i (hi : i ∈ instSMb w u A b s d) =>
    instSM_instTyW (w' := u) (fun p h => (checks p h).1) d i (instSMb_sub hi)
  have pos := fun mode => receiverSites hS hT mode defn root (instSMb_defn b s d)
    typed (c.prog.framesOf A L.rows d) x node
  have lifted : liftFM w π.frame = Φ := congrArg Place.frame lift
  have form : π.expr = x.2.e := (congrArg Place.expr lift).trans (pos false).1
  exact choose_site (famW_accepting hS) (reached_mAsk hS hT he rt ask done) (by decide) form op
    (must_part_counts hS hT (fun mode => (pos mode).2) (lifted.symm ▸ frame) form good force
      (by rw [op]; rfl))

end Lemma.Link.QueryTop
