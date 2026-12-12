module
public import Proofs.Query.RoomLedgerUnitTree
public import Proofs.Query.RoomLedgerPair
import Proofs.Machine.ShapeCost

/-! A unit reads all its factors and at most one size per factor. The
instance witness determines the size place, whose Pass width is at most
one. A violation can remove a size, without hiding any sibling. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.AbsStep Lemma.Ir.Demand Lemma.Ir.OutcomeReach
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.QueryAStep
  Lemma.Link.QuerySearch Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS

variable {w : World} {A : Annotations} {L : Limits} {Φ : Ir.Frame} {π : Place}
  {xs : List (Expr × Nat × Nat × Int)} {Cr Cost : Place → Nat} {K : Nat → Cnt}

noncomputable def unitCr (f : Place → Nat) (p : Place) : Nat :=
  if Fam.unit p.expr then 2 * shapeCost p else f p

noncomputable def unitCost (f : Place → Nat) (p : Place) : Nat :=
  if Fam.unit p.expr then 16 + 9 * shapeCost p else f p

theorem unit_step_reads {c : Ctx} {M : Memo} {rs : List Place} {o : Outcome}
    (st : Step c M ⟨Φ,.unit xs⟩ rs o) : rs.length ≤ 2 * xs.length ∧ o.listLen = 0 := by
  cases st with
  | @unit _ _ os osS _ get sizes out =>
    constructor
    · have h := sizePlaces_length_le (xs.map fun f => (f.2.1,f.2.2.1)) os
      simp only [List.length_append,List.length_map] at h ⊢
      omega
    cases o with
    | violation => rfl
    | val v =>
      obtain ⟨vs,_,hv⟩ := strict_val_of out
      have rig := QuerySimStepStrict.unitOut_scalar hv
      cases v <;> first | rfl | exact absurd rig (TS.not_rigid_of_asList rfl)

theorem unit_search (H : TS.Hyp w A L) (good : GoodP w A ⟨Φ,.unit xs⟩) :
    SearchStatic w ⟨Φ,.unit xs⟩ (2 * xs.length) (16 + 9 * xs.length) := by
  obtain ⟨d,Γ,ns,a,site⟩ := good_placeTyW good
  have raw := (Lemma.Machine.occ_small H.setup site.1 (by simp [Expr.IsSizeOf])).1
  simp only [Expr.operandCount,Expr.parts,List.length_map] at raw
  refine ⟨(fun _ h => nomatch h),Lemma.Machine.occ_hasExpr site.1,?_,?_,
    needCost_of (by simp [shapeCost]; omega),?_⟩
  · intro R gs rep dem fs hr rs o step
    obtain ⟨bound,len⟩ := unit_step_reads step
    have := rs.dedup_sublist.length_le
    unfold largest at raw
    unfold longest
    omega
  · intro R gs rep dem ng fs rs o hr done
    obtain ⟨bound,len⟩ := unit_step_reads (done_memo_step done)
    apply (searchStepCost_le ..).trans
    have := rs.dedup_sublist.length_le
    simp only [shapeCost]
    omega
  · intro R gs rep dem fs rs o hr leaf
    obtain ⟨_,_,_,step,_⟩ := leaf_done_sound hr leaf
    exact rs.dedup_sublist.length_le.trans (unit_step_reads step).1

theorem unit_static (H : TS.Hyp w A L)
    (other : ∀ p, Reached w A p → ¬ p.IsElement → ¬ p.expr.IsSizeOf → ¬ KeyRule p.expr →
      ¬ Folded p.expr → ¬ ListRule p.expr → ¬ Immediate p.expr → ¬ Fam.nameBinder p.expr →
      ¬ p.expr.IsGiven → ¬ Fam.project p.expr → ¬ ListPair p.expr → ¬ Fam.unit p.expr →
      StepStatic w A L.rows Cr Cost (keyedCost w) p)
    (p : Place) (reach : Reached w A p) (ne : ¬ p.IsElement)
    (ns : ¬ p.expr.IsSizeOf) (nk : ¬ KeyRule p.expr) (nf : ¬ Folded p.expr)
    (nl : ¬ ListRule p.expr) (ni : ¬ Immediate p.expr) (nb : ¬ Fam.nameBinder p.expr)
    (ng : ¬ p.expr.IsGiven) (np : ¬ Fam.project p.expr) (pair : ¬ ListPair p.expr) :
    StepStatic w A L.rows (unitCr Cr) (unitCost Cost) (keyedCost w) p := by
  by_cases rule : Fam.unit p.expr
  · simp only [StepStatic,unitCr,unitCost,rule,↓reduceIte]
    obtain ⟨Ψ,x⟩ := p
    cases x <;> first | exact rule.elim | exact unit_search H (reached_good reach)
  simpa only [StepStatic,unitCr,unitCost,rule,↓reduceIte] using
    other p reach ne ns nk nf nl ni nb ng np pair rule

def UnitKids (w : World) (Φ : Ir.Frame) (xs : List (Expr × Nat × Nat × Int)) (K : Nat → Cnt) :=
  ∀ i x, (Expr.unit xs).parts[i]? = some x → CntOK w ⟨Φ,x⟩ (K i)

theorem unit_reads (kids : UnitKids w Φ xs K) :
    asDem w ⟨Φ,.unit xs⟩ ≤ xs.length + cUsize K (.unit xs) := by
  have parts := part_atMost (Φ := Φ) (e := .unit xs)
  simp only [cPart,readParts,Expr.bodyOp?,Expr.parts,List.length_map] at parts
  have sizes := usize_atMost (e := .unit xs) (K := K) (fun i x hi _ => (kids i x hi).toCntB)
  refine AtMost.ncard (AtMost.of_or parts sizes ?_)
  intro p h
  have ng : ∀ l fb, Expr.unit xs ≠ .given l fb := by simp
  cases read_class ng (own_of_nonGiven_demand ng h) with
  | part hx => exact .inl ⟨_,hx,rfl⟩
  | usize he hf hj => exact .inr ⟨_,_,_,he,hf,hj,rfl⟩
  | pick hx => rcases hx with h | h | h <;> cases h
  | key hx => rcases hx with h | h <;> cases h
  | cond hb | body0 hb => cases hb
  | size he | «name» he | binder he | member he | elem0 he => cases he

theorem unit_tree (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.unit xs⟩)
    (kids : UnitKids w Φ xs K) :
    let p : Place := ⟨Φ,.unit xs⟩
    let b := ((List.range xs.length).map fun i => 1 + (K i).v).prod
    passLeafMax w p ≤ b ∧ asT w p .pass ≤ (2 * xs.length + 1) * b := by
  intro p b
  have tree (R : Place → ARec) (gs : List Place) (run : RunGiven w p R gs) :
      leafCount (SK w.ctx R gs .pass p) [] gs.length ≤ b ∧
      tsize (SK w.ctx R gs .pass p) [] gs.length ≤ (2 * xs.length + 1) * b := by
    obtain ⟨_,rep,dem,parts⟩ := run
    obtain ⟨_,H,_,hw⟩ := QueryAStep.reached_hyp reach
    have good := fun q h => reached_good (reached_demand reach (dem q h))
    have ne : ¬ p.IsElement := by rintro ⟨_,h,-⟩; cases h
    have total : SearchTotal w.ctx p (SK w.ctx R gs .pass p) [] :=
      searchTotal_searched H (qWorld_rowsFixed hw) rep good (reached_good reach) ne trivial
    refine counted_subtree (ps := foldParts p) (fun i => (K i).v) total ?_ (List.range xs.length)
      (.nil []) ?_ ?_ gs.length
    · intro pre q ys hr br
      obtain ⟨need,hq,rfl,_⟩ := kindOf_branch br
      obtain ⟨M,rs,o,_,st,miss⟩ := stepRes_need need (total pre hr)
      have mem := (firstMissing_some miss).1
      unfold p at st
      cases st with
      | unit get sizes out =>
        rcases List.mem_append.mp mem with factor | size
        · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp factor
          obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hf
          have atF : (Expr.unit xs).parts[i]? = some f.1 := by simp [Expr.parts,hi]
          refine .inr ⟨i,by simp [foldParts,p,atF],?_⟩
          exact pass_width (rep _ hq) (parts _ hq) (counted_wit F (good _ hq) (kids i _ atF))
        obtain ⟨m,u,j,_,rfl⟩ := sizePlaces_mem size
        exact .inl (pass_wit_le_one (rep _ hq) (partOuts_nodup_of_rec (rep _ hq) (parts _ hq))
          (fun nt _ _ => pinned F (good _ hq) nt) (fun _ _ h => .inl (sizeOf_val_rigid h)))
    · intro M rs o ext step dim
      exact List.countP_le_length.trans (unit_step_reads step).1
    · intro i q atQ miss
      have hi := (List.getElem?_eq_some_iff.mp atQ).choose
      simpa [foldParts,p,Expr.parts] using hi
  constructor
  · refine csSup_le' ?_
    rintro n ⟨R,gs,run,rfl⟩
    exact (tree R gs run).1
  refine csSup_le' ?_
  rintro n ⟨R,gs,run,rfl⟩
  exact (tree R gs run).2

end Lemma.Link.QueryTop
