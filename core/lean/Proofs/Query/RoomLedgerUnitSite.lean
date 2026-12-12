module
public import Proofs.Query.RoomLedgerUnitStep

/-! Payment at the original unit frame, using the concrete kid counts at
positive positions and the wide counts at any zero. The concrete frame
always retains the allowance for the lifted result. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.AbsStep
  Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.OutcomeReach
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.QueryAStep
  Lemma.Link.QuerySearch Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS
  Lemma.Link.RoomCount.MustSplit Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits} {π : Place} {o : Occ}
  {c : Ctx} {es : List Entry} {Φ : Ir.Frame} {xs : List (Expr × Nat × Nat × Int)}
  {Cr Cost Dx Ck : Place → Nat}

def UnitAt (w : World) (A : Annotations) (N : Nat) (π : Place) (o : Occ) : Prop :=
  ∀ xs, π.expr = .unit xs → ∀ mode : Bool, (mode = true ↔ Concrete π.frame) →
    UnitKids w π.frame xs (kidCnt w.ctx.prog A N mode (if mode then o.C else o.W) o.e o.a)

/-- Counts of ordinary operands at the original frame. Any zero position
selects the wide environment, including below positive bindings. -/
def PartCounts (w : World) (A : Annotations) (N : Nat) (π : Place) (o : Occ) : Prop :=
  ∀ mode : Bool, (mode = true ↔ Concrete π.frame) → ∀ i x, π.expr.parts[i]? = some x →
    CntOK w ⟨π.frame,x⟩ (kidCnt w.ctx.prog A N mode (if mode then o.C else o.W) o.e o.a i)

theorem query_part_counts (setup : Setup c A L) (pos : PosOK (c.widening A L) A o π.frame)
    (form : π.expr = o.e) (good : GoodP (c.widening A L) A π)
    (held : HoldF (CW (c.widening A L) A) π.frame)
    (ng : ∀ l fb, π.expr ≠ .given l fb) (ordinary : π.expr.bodyOp? = none) :
    PartCounts (c.widening A L) A L.rows π o := by
  intro mode hc i x hi
  obtain ⟨d,Γ,ns,os,occ,scope,wide,con⟩ := pos
  have site : Site (c.widening A L) A π.frame os o.e o.a :=
    ⟨⟨Γ,ns,d ▸ occ,scope⟩,good.inv.2,legitA_of_cw held⟩
  have env : EnvOK (c.widening A L) A (if mode then o.C else o.W) π.frame os o.a True := by
    split
    · exact con (hc.mp (by assumption)) _
    · exact wide _
  rw [← form] at site ⊢
  exact routeKidsOK (famW_widening setup) L.rows (hN_of_reqRowsIn setup.intake.2.2)
    site ng env hc.mp i x hi (.inl ordinary)

theorem must_part_counts (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es)
    {fs : Finset Ir.Frame} (pos : ∀ mode, ReceiverSite c A L es mode fs o)
    (frame : liftFM (c.accepting A L) π.frame ∈ fs) (form : π.expr = o.e)
    (good : GoodP (c.accepting A L) A π) (held : ForceFrame c A L es π.frame)
    (ordinary : π.expr.bodyOp? = none) :
    PartCounts (c.accepting A L) A L.rows π o := by
  intro mode hc i x hi
  obtain ⟨_,_,_,_,_,_,_,kids⟩ :=
    entry_mixed_kids_ok setup total (pos mode) frame good.inv.2 held hc.mp
  rw [← form] at kids ⊢
  exact kids i x hi (.inl ordinary)

theorem query_unit_counts (setup : Setup c A L) (pos : PosOK (c.widening A L) A o π.frame)
    (form : π.expr = o.e) (good : GoodP (c.widening A L) A π)
    (held : HoldF (CW (c.widening A L) A) π.frame) :
    UnitAt (c.widening A L) A L.rows π o := by
  intro xs eq mode hc i x hi
  exact query_part_counts setup pos form good held (by rw [eq]; simp)
    (by rw [eq]; rfl) mode hc i x (by rw [eq]; exact hi)

theorem must_unit_counts (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es)
    {fs : Finset Ir.Frame} (pos : ∀ mode, ReceiverSite c A L es mode fs o)
    (frame : liftFM (c.accepting A L) π.frame ∈ fs) (form : π.expr = o.e)
    (good : GoodP (c.accepting A L) A π) (held : ForceFrame c A L es π.frame) :
    UnitAt (c.accepting A L) A L.rows π o := by
  intro xs eq mode hc i x hi
  exact must_part_counts setup total pos frame form good held
    (by rw [eq]; rfl) mode hc i x (by rw [eq]; exact hi)

theorem unit_step_le (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.unit xs⟩)
    {K : Nat → Cnt} (kids : UnitKids w Φ xs K) :
    let b := ((List.range xs.length).map fun i => 1 + (K i).v).prod
    let r := xs.length + cUsize K (.unit xs)
    2 * (unitDr w ⟨Φ,.unit xs⟩ (2 * xs.length) (16 + 9 * xs.length) + 6) ≤
      Cm * (b * (28 + 9 * xs.length) + 15 * r) := by
  intro b r
  have pos : 0 < b := product_positive _ (fun i => (K i).v)
  have read : asDem w ⟨Φ,.unit xs⟩ ≤ r := unit_reads kids
  have raw : xs.length ≤ r := Nat.le_add_right _ _
  obtain ⟨leaves,nodes⟩ := unit_tree F reach kids
  have objs : (xs.length + 4) * passLeafMax w ⟨Φ,.unit xs⟩ ≤ (xs.length + 4) * b :=
    Nat.mul_le_mul_left _ leaves
  change _ ≤ (2 * xs.length + 1) * b at nodes
  simp only [unitDr,searchDr,shapeCost,Cm,Nat.add_mul,Nat.mul_add,Nat.one_mul,
    Nat.mul_assoc,Nat.mul_comm xs.length b,Nat.mul_left_comm b] at nodes objs ⊢
  omega

theorem ordinary_search_cells {P : Program} {N : Nat} {M : Memo} {Ψ : Ir.Frame}
    {bill : Nat} (ordinary : ¬ Junction o.e) (flat : rd1 P o.e = 0)
    (baseC : bill ≤ s0 o.W o.e + 4 * rc P A N true o.C o.e o.a)
    (baseW : bill ≤ s0 o.W o.e + 4 * o.rcW P A N)
    (mode : Bool) (hc : mode = true ↔ Concrete Ψ) :
    let E := if mode then o.C else o.W
    let b := Λ P A N mode E o.e o.a
    let r := rd0 P A N mode E o.e o.a
    Cm * (b * bill + 15 * r) + 4 * lenOf (M ⟨Φ,o.e⟩) ≤
      Cm * siteCells P A N M o Ψ Φ := by
  have concrete :
      Λ P A N true o.C o.e o.a * bill +
        15 * rd0 P A N true o.C o.e o.a + 4 * lenOf (M ⟨Φ,o.e⟩) ≤ frameCells P A N M o Φ := by
    have pos := leaves_positive P A N o.C o.e o.a ordinary
    have read := Nat.mul_le_mul_right (rd0 P A N true o.C o.e o.a)
      (show 15 ≤ 3 * (5 + o.W.ops.length) by omega)
    have len := Nat.le_mul_of_pos_left (4 * lenOf (M ⟨Φ,o.e⟩)) pos
    have base := Nat.mul_le_mul_left (Λ P A N true o.C o.e o.a)
      baseC
    unfold frameCells
    rw [flat]
    simp only [Nat.zero_mul,Nat.add_zero,Nat.mul_add] at base read len ⊢
    omega
  have wide : Λ P A N false o.W o.e o.a * bill +
      15 * rd0 P A N false o.W o.e o.a ≤ abstractCells P A N o := by
    unfold abstractCells
    apply Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul (by omega) ?_)
    · exact baseW.trans (Nat.le_add_right _ _)
    exact Nat.le_add_right _ _
  cases mode <;> simp only [siteCells,← hc,Cm,Bool.false_eq_true,↓reduceIte] <;> omega

theorem unit_cells {P : Program} {N : Nat} {M : Memo} {Ψ : Ir.Frame}
    (form : o.e = .unit xs) (mode : Bool) (hc : mode = true ↔ Concrete Ψ) :
    let E := if mode then o.C else o.W
    let b := Λ P A N mode E o.e o.a
    let r := rd0 P A N mode E o.e o.a
    Cm * (b * (28 + 9 * xs.length) + 15 * r) + 4 * lenOf (M ⟨Φ,o.e⟩) ≤
      Cm * siteCells P A N M o Ψ Φ := by
  apply ordinary_search_cells (by rw [form]; simp [Junction]) (by rw [form]; rfl) _ _ mode hc
  · simp [form,s0,shape,rc]; omega
  · simp [form,s0,shape,Occ.rcW,rc,rd1]; omega

theorem unit_site {families : Nat} {M : Memo} (F : FamWorld w A L) (reach : Reached w A π)
    (count : families ≤ 2) (form : π.expr = o.e) (rule : Fam.unit π.expr)
    (counts : UnitAt w A L.rows π o) :
    families * drAS w
      (foldCr (listCr (immediateCr (nameBinderCr (givenCr w (projectCr (pairCr (unitCr Cr))))))))
      (foldCost (listCost w (immediateCost (nameBinderCost (givenCost (projectCost (pairCost w (unitCost Cost))))))))
      Dx Ck π ≤ Cm * siteCells w.ctx.prog A L.rows M o π.frame Φ -
        families * helperAllowance w.ctx.prog A L.rows M o π.frame Φ := by
  obtain ⟨Ψ,x⟩ := π
  cases x <;> simp only [Fam.unit] at rule
  rename_i xs
  have he : o.e = .unit xs := form.symm
  let mode := decide (Concrete Ψ)
  have hc : mode = true ↔ Concrete Ψ := decide_eq_true_iff
  have bound := unit_step_le F reach (counts xs rfl mode hc)
  apply Nat.le_sub_of_add_le
  rw [← Nat.mul_add]
  apply LE.le.trans (Nat.mul_le_mul_right _ count)
  apply LE.le.trans _ (unit_cells he mode hc)
  simp only [he,Λ,rd0,rd,cUsize] at bound ⊢
  simp [drAS,foldCr,foldCost,Folded,listCost,listCr,immediateCr,immediateCost,Immediate,
    Fam.leaf,nameBinderCr,nameBinderCost,Fam.nameBinder,givenCr,givenCost,projectCr,projectCost,
    Fam.project,pairCr,pairCost,ListPair,unitCr,unitCost,Fam.unit,shapeCost,helperAllowance,
    memberCells,cMember,findCharge,findKind,Expr.IsGiven,cKey,he]
  omega

end Lemma.Link.QueryTop
