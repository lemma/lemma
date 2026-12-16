module
public import Proofs.Query.RoomLedgerRequestGiven
public import Proofs.Query.RoomLedgerRequestPlaces

/-! Instantiate the per-site retry and step bounds for one admitted request. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.AbsStep
  Lemma.Ir.Demand Lemma.Ir.OutcomeReach Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Link.QueryAStep Lemma.Link.QuerySearch Lemma.Link.QueryLists Lemma.Link.RoomCount
  Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit Lemma.Link.QueryWorld

/-- Only the given search has a smaller local rate when the request is fixed. -/
noncomputable def readDr (w : World) (limited : Bool) (M : Memo) (dr : Place → Nat)
    (p : Place) : Nat :=
  if limited then
    match p.expr with
    | .given l fb =>
      let n := lenOf (M p)
      requestGivenStep w p.frame l fb + (6 + 2 * n + (15 + 2 * n))
    | _ => dr p
  else dr p

theorem readDr_ordinary (w : World) (limited : Bool) (M : Memo) (dr : Place → Nat)
    {p : Place} (other : ¬ p.expr.IsGiven) : readDr w limited M dr p = dr p := by
  cases limited
  · rfl
  · unfold readDr
    cases eq : p.expr <;> try rfl
    exact (other (by rw [eq]; trivial)).elim

theorem prepared_ordinary (P : Program) (policy : ReadPolicy P) (A : Annotations)
    (N : Nat) (o : Occ) (M : Memo) (Φ Ψ : Ir.Frame) (other : ¬ o.e.IsGiven) :
    @Occ.runs P policy A N o = @Occ.runs P (.prepared P) A N o ∧
    @siteCells P policy A N M o Φ Ψ = @siteCells P (.prepared P) A N M o Φ Ψ := by
  have zero (b : Bool) (E : Room.Env) :
      @rd0 P policy A N b E o.e o.a = @rd0 P (.prepared P) A N b E o.e o.a := by
    cases eq : o.e <;> try rfl
    exact (other (by rw [eq]; trivial)).elim
  have leaf (b : Bool) (E : Room.Env) :
      @rc P policy A N b E o.e o.a = @rc P (.prepared P) A N b E o.e o.a := by
    cases eq : o.e <;> try rfl
    exact (other (by rw [eq]; trivial)).elim
  simp only [Occ.runs, Occ.rrOne, Occ.rdW, siteCells, frameCells, abstractCells,
    Occ.rcW, zero, leaf, and_self]

variable {w : World} {A : Annotations} {L : Limits} {o : Occ} {M : Memo} {π : Place}
  {families : Nat} {lifted : Ir.Frame} {dr : Place → Nat}

theorem readSite (policy : ReadPolicy w.ctx.prog) (coverage : ReadCoverage w policy)
    (F : FamWorld w A L) (reach : Reached w A π)
    (lf : Ir.Frame → Ir.Frame) (lift : lf π.frame = lifted) (count : families ≤ 2)
    (form : π.expr = o.e)
    (defs : o.W.d = π.frame.instance.definition ∧ (Concrete π.frame → o.C.d = π.frame.instance.definition))
    (counts : CntOK w π (cnt w.ctx.prog A L.rows o.W o.e o.a) ∧
      (Concrete π.frame → CntOK w π (cntB w.ctx.prog A L.rows true o.C o.e o.a)))
    (prepared : retryMult w π ≤ @Occ.runs w.ctx.prog (.prepared w.ctx.prog) A L.rows o ∧
      families * dr π ≤ Cm * @siteCells w.ctx.prog (.prepared w.ctx.prog) A L.rows M o π.frame lifted) :
    retryMult w π ≤ @Occ.runs w.ctx.prog policy A L.rows o ∧
    families * readDr w policy.chunks.isSome (fun p => M ⟨lf p.frame,p.expr⟩) dr π ≤
      Cm * @siteCells w.ctx.prog policy A L.rows M o π.frame lifted := by
  cases policy with
  | mk chunks =>
    cases chunks with
    | none => exact prepared
    | some n =>
      by_cases given : π.expr.IsGiven
      case neg =>
        obtain ⟨runs,cells⟩ := prepared_ordinary w.ctx.prog ⟨some n⟩ A L.rows o M π.frame lifted
          (form ▸ given)
        rw [runs,cells,readDr_ordinary _ _ _ _ given]
        exact prepared
      obtain ⟨Φ,x⟩ := π
      cases x <;> simp only [Expr.IsGiven] at given
      rename_i l fb
      have hg : o.e = .given l fb := form.symm
      obtain ⟨_,cells,cost,rfl⟩ := coverage.limited n rfl
      have countRuns := requestGivenRetries F reach cost
      have site := given_request_site (M := M) (lifted := lifted) F reach cost count hg defs counts
      constructor
      · rw [Occ.runs,@rrOne_given_at w.ctx.prog (.request w.ctx.prog cells) A L.rows o l fb hg,defs.1]
        exact countRuns
      · have charge : @siteCells w.ctx.prog (.request w.ctx.prog cells) A L.rows M o Φ lifted =
            requestGivenSite w.ctx.prog A L.rows cells M o l Φ lifted := by
          simp [siteCells,frameCells,abstractCells,Occ.rcW,Occ.rdW,hg,rc,rd0,rd,rd1,
            appParts,cKey,requestGivenSite,requestGivenFrame,requestGivenCap,readSupply]
          rfl
        rw [charge]
        change lf Φ = lifted at lift
        simpa [readDr,lift,helperAllowance,hg,memberCells,cMember,findCharge,QueryWorld.findKind,
          Expr.IsGiven,cKey] using site

end Lemma.Link.QueryTop
