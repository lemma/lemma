module
public import Proofs.Query.RoomLedgerListStep
public import Proofs.Query.QueryAStepCover4

/-! Immediate results of a Pass search. List elements and application
arguments become pending thunks in the original frame. Neither is read. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.AbsStep Lemma.Ir.OutcomeReach
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.QueryAStep
  Lemma.Link.QuerySearch Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS

variable {w : World} {A : Annotations} {L : Limits} {π : Place} {Cr Cost : Place → Nat}

def Immediate : Expr → Prop
  | .apply .. | .list .. => True
  | x => Lemma.Link.Fam.leaf x

def immediateLength : Expr → Nat
  | .list es _ => es.length
  | _ => 0

noncomputable def immediateCr (f : Place → Nat) (p : Place) : Nat :=
  if Immediate p.expr then 0 else f p

noncomputable def immediateCost (f : Place → Nat) (p : Place) : Nat :=
  if Immediate p.expr then 16 + 4 * immediateLength p.expr + shapeCost p else f p

theorem immediate_step {c : Ctx} {M : Memo} {rs : List Place} {o : Outcome}
    (rule : Immediate π.expr) (step : Step c M π rs o) :
    rs = [] ∧ o.listLen = immediateLength π.expr := by
  obtain ⟨Φ,x⟩ := π
  cases x <;> simp only [Immediate,Lemma.Link.Fam.leaf] at rule
  all_goals cases step; simp [Outcome.listLen,immediateLength]

theorem immediate_search (H : TS.Hyp w A L) (reach : Reached w A π)
    (ne : ¬ π.IsElement) (ns : ¬ π.expr.IsSizeOf) (rule : Immediate π.expr) :
    SearchStatic w π 0 (16 + 4 * immediateLength π.expr + shapeCost π) := by
  obtain ⟨expr,fits⟩ := reached_search_expr reach
  refine ⟨fits,expr,?_,?_,needCost_of (by omega),?_⟩
  · intro R gs rep dem fs hr rs o step
    have mode : modeOf π.expr = .pass := by
      obtain ⟨Φ,x⟩ := π
      cases x <;> first | rfl | exact rule.elim
    rw [mode] at hr
    refine ⟨?_,pass_length H (reached_good reach) ne ns rep hr step⟩
    simp [(immediate_step rule step).1]
  · intro R gs rep dem ng fs rs o hr done
    obtain ⟨rfl,len⟩ := immediate_step rule (done_memo_step done)
    apply (searchStepCost_le _ _).trans
    simp [len]
  · intro R gs rep dem fs rs o hr leaf
    obtain ⟨_,_,_,step,_⟩ := leaf_done_sound hr leaf
    simp [(immediate_step rule step).1]

theorem immediate_static (H : TS.Hyp w A L)
    (other : ∀ p, Reached w A p → ¬ p.IsElement → ¬ p.expr.IsSizeOf → ¬ KeyRule p.expr →
      ¬ Folded p.expr → ¬ ListRule p.expr → ¬ Immediate p.expr →
      StepStatic w A L.rows Cr Cost (keyedCost w) p)
    (p : Place) (reach : Reached w A p) (ne : ¬ p.IsElement)
    (ns : ¬ p.expr.IsSizeOf) (nk : ¬ KeyRule p.expr) (nf : ¬ Folded p.expr)
    (nl : ¬ ListRule p.expr) :
    StepStatic w A L.rows (immediateCr Cr) (immediateCost Cost) (keyedCost w) p := by
  by_cases rule : Immediate p.expr
  · have search := immediate_search H reach ne ns rule
    simp only [StepStatic,immediateCr,immediateCost,rule,↓reduceIte]
    obtain ⟨Φ,x⟩ := p
    cases x <;> first | exact rule.elim | exact search
  simpa only [StepStatic,immediateCr,immediateCost,rule,↓reduceIte] using
    other p reach ne ns nk nf nl rule

theorem immediate_demands (w : World) (rule : Immediate π.expr) :
    {q | Demand.Demands w π q} = ∅ := by
  obtain ⟨Φ,x⟩ := π
  change Immediate x at rule
  have ng : ∀ l fb, x ≠ .given l fb := by rintro l fb rfl; exact rule.elim
  have parts : readParts x = [] := by cases x <;> first | exact rule.elim | rfl
  have body : x.bodyOp? = none := by cases x <;> first | exact rule.elim | rfl
  apply Set.eq_empty_of_forall_notMem
  intro q h
  cases read_class ng (own_of_nonGiven_demand ng h) with
  | part hx => simp [parts] at hx
  | pick hx => simpa [parts] using (pick_part hx).2
  | key hx => rcases hx with rfl | rfl <;> exact rule.elim
  | cond hb | body0 hb => rw [body] at hb; cases hb
  | size he | «name» he | binder he | member he | elem0 he | usize he =>
    subst x
    exact rule.elim

/-- The literal step is valid on the empty read set, including when a
pending item has no outcome. PinAt transfers all positions to the lift. -/
theorem immediate_length {M : Memo} {Φ : Ir.Frame} (reach : Reached w A π)
    (pin : PinAt w A M π.frame Φ) :
    immediateLength π.expr ≤ lenOf (M ⟨Φ,π.expr⟩) := by
  obtain ⟨Ψ,x⟩ := π
  cases x <;> try exact Nat.zero_le _
  rename_i es ty
  have step := Step.list (c := w.ctx) (M := M) (Φ := Ψ) (es := es) (ty := ty)
  have ne : ¬ (⟨Ψ,.list es ty⟩ : Place).IsElement := Decide.not_element_of (by simp)
  have fixed : ∀ l b, (Expr.list es ty).bodyOp? = some (l,b) → ¬ w.Changes ⟨Ψ,l⟩ :=
    fun _ _ h => nomatch h
  have valid : Valid w M [] := by simp [Valid]
  have depth := worldDepth _ _ _ _ reach ne fixed step valid
  have out := MayOut.step (.step step ne fixed depth) valid
  rw [pin _ _ (reached_good reach) list_not_top out]
  simp [immediateLength,lenOf_asList (v := .list _) (ts := _) rfl]

/-- No record can be given to the search, hence it visits at most the root.
The charge includes the five witness cells even at this depth. -/
theorem immediate_step_le {Dx Ck : Place → Nat} (w : World) (rule : Immediate π.expr) :
    drAS w (foldCr (listCr (immediateCr Cr))) (foldCost (listCost w (immediateCost Cost)))
      Dx Ck π ≤ 16 + 4 * immediateLength π.expr + shapeCost π + 5 := by
  have empty := immediate_demands w rule
  have dem : asDem w π = 0 := by simp [asDem,empty]
  have nodes := asT_le_asTree (modeOf π.expr) (w := w) (π := π) (by rw [empty]; exact Set.finite_empty)
  rw [asTree,dem,treeSize] at nodes
  have eq : drAS w (foldCr (listCr (immediateCr Cr))) (foldCost (listCost w (immediateCost Cost)))
      Dx Ck π = searchDr w π (modeOf π.expr) (immediateCr Cr π) (immediateCost Cost π) := by
    obtain ⟨Φ,x⟩ := π
    cases x <;> simp only [Immediate,Lemma.Link.Fam.leaf] at rule
    all_goals simp [drAS,foldCr,foldCost,Folded,listCr,listCost]
  rw [eq,searchDr,dem,immediateCr,immediateCost,ite_eq_left rule,ite_eq_left rule,
    Nat.add_zero,Nat.add_zero]
  exact (Nat.mul_le_mul_right _ nodes).trans_eq (Nat.one_mul _)

/-- The application shape is paid by s0, separately from the normalized
prefixes. Even after reserving every prefix the fixed term retains 15 cells. -/
theorem immediate_site {Dx Ck : Place → Nat} {N families : Nat} {o : Occ} {M : Memo} {Φ : Ir.Frame}
    (reach : Reached w A π) (pin : PinAt w A M π.frame Φ)
    (count : families ≤ 2) (form : π.expr = o.e) (depth : π.frame.bound.length = o.W.ops.length)
    (rule : Immediate π.expr) :
    families * drAS w (foldCr (listCr (immediateCr Cr))) (foldCost (listCost w (immediateCost Cost)))
      Dx Ck π ≤ Cm * siteCells w.ctx.prog A N M o π.frame Φ -
        families * helperAllowance w.ctx.prog A N M o π.frame Φ := by
  apply Nat.le_sub_of_add_le
  rw [← Nat.mul_add]
  apply LE.le.trans (Nat.mul_le_mul count (Nat.add_le_add_right
    (immediate_step_le (Cr := Cr) (Cost := Cost) (Dx := Dx) (Ck := Ck) w rule) _))
  apply LE.le.trans _ (Nat.mul_le_mul_left Cm (Nat.le_add_right (frameCells w.ctx.prog A N M o Φ) _))
  have fixed := step_fixed_le_s0 o.W π (by simp [Frame.positions,depth])
  have len := immediate_length reach pin
  have parts := appParts_le o.e o.W.ops.length
  have helper : helperAllowance w.ctx.prog A N M o π.frame Φ = 6 + 2 * lenOf (M ⟨Φ,o.e⟩) := by
    obtain ⟨Ψ,x⟩ := π
    change x = o.e at form
    cases x <;> simp only [Immediate,Lemma.Link.Fam.leaf] at rule
    all_goals simp [helperAllowance,← form,memberCells,cMember,findCharge,
      QueryWorld.findKind,Expr.IsGiven,cKey]
  have one : Λ w.ctx.prog A N true o.C o.e o.a = 1 := by
    rw [← form]
    obtain ⟨Ψ,x⟩ := π
    cases x <;> first | exact rule.elim | rfl
  rw [helper,frameCells]
  simp only [one,Nat.one_mul,Cm]
  rw [form] at fixed len
  rw [form]
  omega

end Lemma.Link.QueryTop
