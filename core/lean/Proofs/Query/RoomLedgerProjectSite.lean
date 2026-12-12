module
public import Proofs.Query.RoomLedgerProjectStep

/-! The projection uses the occurrence at the lifted frame, but counts
receivers and members in the original frame. Any zero position selects
the wide count. A foreign positive binder retains its selected thunk. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.AbsStep
  Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.OutcomeReach
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.QueryAStep
  Lemma.Link.QuerySearch Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS
  Lemma.Link.RoomCount.MustSplit

variable {w : World} {A : Annotations} {L : Limits} {π : Place} {o : Occ}
  {c : Ctx} {es : List Entry} {Φ : Ir.Frame} {x : Expr} {l : Nat}
  {ds : Finset Nat} {ty : Ty} {Cr Cost Db Ck : Place → Nat}

def ProjectAt (w : World) (A : Annotations) (N : Nat) (π : Place) (o : Occ) : Prop :=
  ∀ x l ds ty, π.expr = .project x l ds ty → ∀ mode : Bool, (mode = true ↔ Concrete π.frame) →
    let E := if mode then o.C else o.W
    ProjectCounts w π.frame x l (kidCnt w.ctx.prog A N mode E o.e o.a 0) (projCnt A E l ds o.a)

theorem query_project_counts (setup : Setup c A L) (pos : PosOK (c.widening A L) A o π.frame)
    (form : π.expr = o.e) (good : GoodP (c.widening A L) A π)
    (held : HoldF (CW (c.widening A L) A) π.frame) :
    ProjectAt (c.widening A L) A L.rows π o := by
  intro x l ds ty eq mode hc E
  obtain ⟨d,Γ,ns,os,occ,scope,wide,con⟩ := pos
  have site : Site (c.widening A L) A π.frame os o.e o.a :=
    ⟨⟨Γ,ns,d ▸ occ,scope⟩,good.inv.2,legitA_of_cw held⟩
  have env : EnvOK (c.widening A L) A E π.frame os o.a True := by
    unfold E
    split
    · exact con (hc.mp (by assumption)) _
    · exact wide _
  have F := famW_widening setup
  rw [← form,eq] at site ⊢
  exact ⟨routeKidsOK F L.rows (hN_of_reqRowsIn setup.intake.2.2) site
    (fun _ _ h => nomatch h) env hc.mp 0 x rfl (.inr rfl),
    project_member_count F site (notAbove_refl _) env⟩

theorem must_project_counts (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es)
    {fs : Finset Ir.Frame} (pos : ∀ mode, ReceiverSite c A L es mode fs o)
    (frame : liftFM (c.accepting A L) π.frame ∈ fs) (form : π.expr = o.e)
    (good : GoodP (c.accepting A L) A π) (held : ForceFrame c A L es π.frame) :
    ProjectAt (c.accepting A L) A L.rows π o := by
  intro x l ds ty eq mode hc E
  obtain ⟨_,_,_,site,_,_,env,kids⟩ :=
    entry_mixed_kids_ok setup total (pos mode) frame good.inv.2 held hc.mp
  rw [← form,eq] at site kids ⊢
  exact ⟨kids 0 x rfl (.inr rfl),mixed_project_member setup site held.made (notAbove_refl _) (env _)⟩

/-- Two retained reads, all hidden demands, the receiver witnesses for
abstract_member, and twelve cells for each visited search node. -/
theorem project_step_le (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.project x l ds ty⟩)
    {k m : Cnt} (counts : ProjectCounts w Φ x l k m) :
    drAS w Cr Cost (dxOf w Cr Cost Db) Ck ⟨Φ,.project x l ds ty⟩ ≤
      66 + 26 * k.v + 24 * (k.v * m.v) := by
  obtain ⟨nodes,wit⟩ := project_nodes F reach counts
  have demands := project_reads (l := l) (ds := ds) (ty := ty) counts.1
  let p : Place := ⟨Φ,.project x l ds ty⟩
  change asT w p .pass * 12 + min (Cr p) 2 + asDem w p + asWit w ⟨Φ,x⟩ ≤ _
  dsimp only [p]
  omega

theorem project_site {families : Nat} {M : Memo} (F : FamWorld w A L) (reach : Reached w A π)
    (count : families ≤ 2) (form : π.expr = o.e) (rule : Fam.project π.expr)
    (counts : ProjectAt w A L.rows π o) :
    families * drAS w Cr Cost (dxOf w Cr Cost Db) Ck π ≤
      Cm * siteCells w.ctx.prog A L.rows M o π.frame Φ -
        families * helperAllowance w.ctx.prog A L.rows M o π.frame Φ := by
  obtain ⟨Ψ,y⟩ := π
  cases y <;> simp only [Fam.project] at rule
  rename_i x l ds ty
  have he : o.e = .project x l ds ty := form.symm
  refine selector_cells count (by simp [he,rd0,rd]) (by rw [he]; rfl)
    (by simp [he,Λ]) ?_
  intro mode hc
  have cost := project_step_le (Cr := Cr) (Cost := Cost) (Db := Db) (Ck := Ck)
    F reach (counts x l ds ty rfl mode hc)
  change mode = true ↔ Concrete Ψ at hc
  cases mode <;>
    simp [helperAllowance,memberCells,← hc,he,cMember,findCharge,QueryWorld.findKind,Expr.IsGiven,
      cKey,Occ.kidC,Occ.kidW,Λ,Nat.mul_add] at cost ⊢ <;> omega

end Lemma.Link.QueryTop
