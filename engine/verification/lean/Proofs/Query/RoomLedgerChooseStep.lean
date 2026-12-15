module
public import Proofs.Query.RoomLedgerChooseTree
public import Proofs.Query.RoomLedgerUnitSite
import Proofs.Bytes.Reads
import Proofs.Machine.ShapeCost

/-! The condition search forwards the selected outcome, including a list
or a violation. Only witnesses can grow the heap. The search still checks
the full raw scan, distinct retained reads and result length. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.AbsStep Lemma.Ir.OutcomeReach
  Lemma.Ir.Demand Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Link.QueryAStep Lemma.Link.QuerySearch Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS

variable {w : World} {A : Annotations} {L : Limits} {π q : Place} {Φ : Ir.Frame}
  {d : Expr} {bs : List (Expr × Expr)} {ty : Ty} {K : Nat → Cnt}

def chooseCr (p : Place) : Nat := p.expr.operandCount + 1

def chooseCost : Place → Nat := fun _ => 7

theorem choose_step_reads {c : Ctx} {M : Memo} {rs : List Place} {o : Outcome}
    (st : Step c M ⟨Φ,.choose d bs ty⟩ rs o) : rs.dedup.length ≤ bs.length + 1 := by
  cases st with
  | choose h =>
    simpa using rs.dedup_sublist.length_le.trans (Lemma.Bytes.chooses_reads_le h)

theorem choose_search (H : TS.Hyp w A L) (reach : Reached w A ⟨Φ,.choose d bs ty⟩) :
    SearchStatic w ⟨Φ,.choose d bs ty⟩ (bs.length + 1) 7 := by
  obtain ⟨expr,fits⟩ := reached_search_expr reach
  obtain ⟨u,Γ,ns,a,site⟩ := good_placeTyW (reached_good reach)
  have raw := (Lemma.Machine.occ_small H.setup site.1 (by simp [Expr.IsSizeOf])).1
  simp only [Expr.operandCount,largest] at raw
  refine ⟨fits,expr,?_,fun _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _,
    ⟨fun _ => Nat.zero_le _,le_rfl⟩,?_⟩
  · intro R gs rep dem fs hr rs o step
    refine ⟨(choose_step_reads step).trans (by unfold longest; omega),?_⟩
    exact pass_length H (reached_good reach) (by rintro ⟨_,h,_⟩; cases h)
      (by simp [Expr.IsSizeOf]) rep hr step
  · intro R gs rep dem fs rs o hr leaf
    obtain ⟨_,_,_,step,_⟩ := leaf_done_sound hr leaf
    exact choose_step_reads step

theorem choose_static (H : TS.Hyp w A L) (p : Place) (reach : Reached w A p)
    (ne : ¬ p.IsElement) (ns : ¬ p.expr.IsSizeOf) (nk : ¬ KeyRule p.expr)
    (nf : ¬ Folded p.expr) (nl : ¬ ListRule p.expr) (ni : ¬ Immediate p.expr)
    (nb : ¬ Fam.nameBinder p.expr) (ng : ¬ p.expr.IsGiven) (np : ¬ Fam.project p.expr)
    (pair : ¬ ListPair p.expr) (nu : ¬ Fam.unit p.expr) :
    StepStatic w A L.rows chooseCr chooseCost (keyedCost w) p := by
  obtain ⟨Ψ,x⟩ := p
  cases x <;> simp only [KeyRule,Folded,ListRule,Immediate,Fam.leaf,Fam.nameBinder,Expr.IsGiven,
    Fam.project,ListPair,Fam.unit,not_true_eq_false] at ns nk nf nl ni nb ng np pair nu <;>
    first | trivial | exact choose_search H reach

theorem choose_reads :
    asDem w ⟨Φ,.choose d bs ty⟩ ≤ (Expr.choose d bs ty).parts.length := by
  have parts := part_atMost (Φ := Φ) (e := .choose d bs ty)
  simp only [cPart,readParts,Expr.bodyOp?] at parts
  apply AtMost.ncard
  refine parts.mono ?_ le_rfl
  intro p h
  have ng : ∀ l fb, Expr.choose d bs ty ≠ .given l fb := by simp
  cases read_class ng (own_of_nonGiven_demand ng h) with
  | part hx => exact ⟨_,hx,rfl⟩
  | pick hx => rcases hx with h | h | h <;> cases h
  | key hx => rcases hx with h | h <;> cases h
  | cond hb | body0 hb => cases hb
  | usize he | size he | «name» he | binder he | member he | elem0 he => cases he

theorem condition_choices {a : ARec} (rep : ARec.Rep w q a)
    (typed : ∀ v, .val v ∈ witnesses w.ctx q a.rep .cond → ∃ x : Bool, v = .bool x)
    (nonempty : witnesses w.ctx q a.rep .cond ≠ []) :
    CondChoices (witnesses w.ctx q a.rep .cond) := by
  have empty : partOuts a.rep.parts = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr ?_
    intro o ho
    obtain ⟨v,rfl,_,kind⟩ := (partOuts_char rep o).mp ho
    have mem : Outcome.val v ∈ witnesses w.ctx q a.rep .cond := by
      cases eq : a.rep <;> rw [eq] at ho
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho))
      · simp [ARep.parts,AParts.empty,partOuts] at ho
      · exact List.mem_append_right _ ho
    obtain ⟨x,rfl⟩ := typed v mem
    rcases kind with ⟨_,h⟩ | ⟨⟨_,h⟩,_⟩ | ⟨h,_⟩
    · cases h
    · cases h
    · exact h (Decide.rigid_bool x)
  cases eq : a.rep with
  | single r => exact .inl ⟨_,rfl⟩
  | top p =>
    rw [eq] at empty
    change partOuts p = [] at empty
    exact .inr ⟨presentWitness w.ctx q, (by intro v h; cases h),by simp [witnesses,empty]⟩
  | plain f p =>
    rw [eq] at empty nonempty
    change partOuts p = [] at empty
    cases f
    · simp [witnesses,empty] at nonempty
    exact .inl ⟨finalWitness w.ctx q,by simp [witnesses,empty]⟩

theorem choose_tree (F : FamWorld w A L) (reach : Reached w A ⟨Φ,.choose d bs ty⟩)
    (kids : ∀ i x, (Expr.choose d bs ty).parts[i]? = some x → CntOK w ⟨Φ,x⟩ (K i)) :
    asT w ⟨Φ,.choose d bs ty⟩ .cond ≤
      2 * (((List.range bs.length).map fun i => 4 + (K (2*i+2)).v).sum + 3 + (K 0).v) := by
  refine csSup_le' ?_
  rintro n ⟨R,gs,⟨_,rep,dem,parts⟩,rfl⟩
  obtain ⟨_,H,_,hw⟩ := QueryAStep.reached_hyp reach
  have good := fun q h => reached_good (reached_demand reach (dem q h))
  let p : Place := ⟨Φ,.choose d bs ty⟩
  have ne : ¬ p.IsElement := by rintro ⟨_,h,-⟩; cases h
  have total : SearchTotal w.ctx p (SK w.ctx R gs .cond p) [] :=
    searchTotal_searched H (qWorld_rowsFixed hw) rep good (reached_good reach) ne trivial
  have width (i : Nat) (x : Expr) (hi : (Expr.choose d bs ty).parts[i]? = some x)
      (ys : List Outcome) (pre : List LFrame)
      (branch : SK w.ctx R gs .cond p pre = .branch ⟨Φ,x⟩ ys) :
      ys.length ≤ 3 + (K i).v := by
    obtain ⟨_,hq,rfl,_⟩ := kindOf_branch branch
    exact (witnesses_le_asWit (rep _ hq) (parts _ hq) w.ctx .cond).trans
      (counted_wit F (good _ hq) (kids i x hi))
  refine choose_subtree (fun i => (K i).v) (width 0 d rfl)
    (fun i b hi => width (2*i+2) b.2 (by rw [choose_parts,hi]; rfl)) ?_
    (choose_needs total rfl) (.nil []) gs.length
  intro b hb ys pre branch
  obtain ⟨_,hq,rfl,nonempty⟩ := kindOf_branch branch
  apply condition_choices (rep _ hq) _ nonempty
  obtain ⟨u,Γ,ns,a,site⟩ := good_placeTyW (reached_good reach)
  obtain ⟨T,typed⟩ := TS.typedP_of H site (by simp [Expr.IsSizeOf])
  cases typed with
  | choose hd hc hb' hw' =>
    have hp : b.1 ∈ (Expr.choose d bs ty).parts := by
      simp only [Expr.parts,List.mem_cons,List.mem_flatMap]
      exact .inr ⟨b,hb,.inl rfl⟩
    obtain ⟨pa,hpa⟩ := TS.occ_part H site.1 rfl (by simp [Expr.IsGiven]) hp
    exact fun _ h => TS.witness_bool H (rep _ hq) (good _ hq) (a' := pa)
      ⟨hpa,site.2⟩ (hc b hb) .cond h

end Lemma.Link.QueryTop
