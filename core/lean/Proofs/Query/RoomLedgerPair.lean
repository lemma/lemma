module
public import Proofs.Query.RoomLedgerProjectSite

/-! A successful append or top reads only pinned values. The occurrence
therefore pays the result length once, including at a mixed original frame. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.BoundProof Lemma.Ir.AbsStep Lemma.Ir.Demand
  Lemma.Ir.OutcomeReach Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Link.QueryAStep Lemma.Link.QuerySearch Lemma.Link.QueryLists Lemma.Link.RoomCount
  Lemma.Link.QueryWorld Lemma.Link.RoomCount.CntS

variable {w : World} {A : Annotations} {L : Limits} {π : Place} {Cr Cost Dx Ck : Place → Nat}
  {R : Place → ARec} {gs rs : List Place} {fs : List LFrame} {v : Value} {o : Outcome}

noncomputable def pairCr (f : Place → Nat) (p : Place) : Nat :=
  if ListPair p.expr then (foldParts p).dedup.length else f p

noncomputable def pairCost (w : World) (f : Place → Nat) (p : Place) : Nat :=
  if ListPair p.expr then 16 + 4 * max (foldParts p).dedup.length (pinLen w p) else f p

theorem pair_step_reads {M : Memo} {c : Ctx} (rule : ListPair π.expr)
    (step : Step c M π rs o) : rs = foldParts π := by
  obtain ⟨Φ,x⟩ := π
  obtain ⟨a,b,rfl|rfl⟩ := pair_form rule <;> cases step <;> rfl

theorem pair_step_values {M : Memo} {c : Ctx} (rule : ListPair π.expr)
    (step : Step c M π rs (.val v)) : ∀ q ∈ rs, ∃ y, M q = some (.val y) := by
  obtain ⟨Φ,x⟩ := π
  obtain ⟨a,b,rfl|rfl⟩ := pair_form rule
  all_goals
    cases step
    rename_i get strict
    obtain ⟨_,_,rfl,hx,hy⟩ := gets_pair get
    obtain ⟨_,vals,_⟩ := strict_val_of strict
    obtain ⟨_,_,rfl,rfl,_⟩ := mapM_pair vals
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,hx⟩
    cases List.mem_singleton.mp mem
    exact ⟨_,hy⟩

theorem pair_ordinary {M : Memo} (rule : ListPair π.expr) (run : AStep w M π rs o) :
    Step w.ctx M π rs o := by
  obtain ⟨Φ,x⟩ := π
  obtain ⟨a,b,rfl|rfl⟩ := pair_form rule
  all_goals
    cases run with
    | step st => exact st
    | keys hx => rcases hx with ⟨h,-⟩ | ⟨h,-⟩ <;> cases h

/-- At a values-producing node each operand is a real Pass witness. A
list-like witness excludes Top, as does a rigid count outside Cond mode.
Every other valid memo agrees on these reads alone. -/
theorem pair_pinned (F : FamWorld w A L) (reach : Reached w A π) (rule : ListPair π.expr)
    (rep : ∀ q ∈ gs, ARec.Rep w q (R q)) (dem : ∀ q ∈ gs, Demands w π q)
    (hr : Reach (SK w.ctx R gs .pass π) fs)
    (step : Step w.ctx (Memo.ofEntries (nodeEntries [] fs)) π rs (.val v)) :
    ∀ o, MayOut w π o ↔ o = .val v := by
  let M := Memo.ofEntries (nodeEntries [] fs)
  have fixed (q : Place) (mem : q ∈ rs) : ∃ y, M q = some y ∧ MayOut w q y ∧
      ∀ z, MayOut w q z → z = y := by
    obtain ⟨x,get⟩ := pair_step_values rule step q mem
    obtain ⟨wit,dom⟩ := node_wit hr
    have inside := dom q _ get
    obtain ⟨may,list⟩ := node_value rep hr get
    have ok := reached_good (reached_demand reach (dem q inside))
    refine ⟨_,get,may,fun z hz => pinned F ok ?_ hz may⟩
    rcases pair_types F.hyp (reached_good reach) rule (pair_demand rule (dem q inside)) may with rig | ls
    · exact (TS.witness_rigid (rep q inside) w.ctx .pass (wit q inside _ get) rig).2.resolve_right
        (fun h => nomatch h.1)
    exact list ls
  have valid : Valid w M rs := by
    intro q mem o get
    obtain ⟨_,eq,may,_⟩ := fixed q mem
    cases eq.symm.trans get
    exact may
  have ne : ¬ π.IsElement := by
    rintro ⟨k,h,-⟩
    rw [h] at rule
    exact rule.elim
  have body : π.expr.bodyOp? = none := by
    obtain ⟨a,b,h|h⟩ := pair_form rule <;> rw [h] <;> rfl
  have nc := no_bodyOp (w := w) (Φ := π.frame) body
  have depth := worldDepth _ _ _ _ reach ne nc step valid
  have out := MayOut.step (AStep.step step ne nc depth) valid
  have unique (m : Memo) (r : List Place) (y : Outcome) (run : AStep w m π r y)
      (vm : Valid w m r) : y = .val v := by
    have other := pair_ordinary rule run
    have eq : r = rs := (pair_step_reads rule other).trans (pair_step_reads rule step).symm
    subst r
    refine (Step.det (Memo.Agree.refl' M) (Step.congr other ?_) step).2
    intro q mem
    obtain ⟨z,get⟩ := Step.defd other q mem
    obtain ⟨_,eq,_,one⟩ := fixed q mem
    rw [get,eq,one z (vm q mem z get)]
  have closed : ¬ MayBePresent w π := by
    have pick : π.expr.picksFrom? = none := by
      obtain ⟨a,b,h|h⟩ := pair_form rule <;> rw [h] <;> rfl
    refine stepOnly (fun _ h => ?_) (fun _ _ h => ?_) pick (fun _ _ h => ?_) nc ?_
    · rw [h] at rule; exact rule.elim
    · rw [h] at rule; exact rule.elim
    · rw [h] at rule; exact rule.elim
    intro m m' r r' x x' run vm run' vm'
    rw [unique m r x run vm,unique m' r' x' run' vm']
    exact ⟨rfl,by rintro ⟨s,hs,-⟩; cases hs⟩
  exact fun y => ⟨fun h => pinned F (reached_good reach) closed h out,fun h => h.symm ▸ out⟩

theorem pair_search (F : FamWorld w A L) (reach : Reached w A π) (rule : ListPair π.expr)
    (ne : ¬ π.IsElement) (ns : ¬ π.expr.IsSizeOf) :
    SearchStatic w π (foldParts π).dedup.length
      (16 + 4 * max (foldParts π).dedup.length (pinLen w π)) := by
  have good := reached_good reach
  obtain ⟨_,_,_,_,site⟩ := good_placeTyW good
  have shape : shapeCost π = 0 := by
    obtain ⟨a,b,h|h⟩ := pair_form rule <;> simp [shapeCost,h]
  have mode : modeOf π.expr = .pass := by
    obtain ⟨a,b,h|h⟩ := pair_form rule <;> rw [h] <;> rfl
  refine ⟨fun _ h => by rw [h] at rule; exact rule.elim,
    Lemma.Machine.occ_hasExpr site.1,?_,?_,needCost_of (by rw [shape]; omega),?_⟩
  · intro R gs rep dem fs hr rs o step
    rw [mode] at hr
    refine ⟨?_,pass_length F.hyp good ne ns rep hr step⟩
    rw [pair_step_reads rule step]
    exact (pair_reads (π := π) w rule).2.trans (by decide)
  · intro R gs rep dem ng fs rs o hr done
    rw [mode] at hr
    have step := done_memo_step done
    have length : o.listLen ≤ pinLen w π := by
      cases o with
      | violation => exact Nat.zero_le _
      | val v =>
        have pin := pair_pinned F reach rule rep dem hr step
        cases v <;> first | exact Nat.zero_le _ | simpa [Outcome.listLen] using le_pinLen pin rfl
    apply (searchStepCost_le _ _).trans
    rw [shape,pair_step_reads rule step]
    omega
  · intro R gs rep dem fs rs o hr leaf
    obtain ⟨_,_,_,step,_⟩ := leaf_done_sound hr leaf
    rw [pair_step_reads rule step]

theorem pair_static (F : FamWorld w A L)
    (other : ∀ p, Reached w A p → ¬ p.IsElement → ¬ p.expr.IsSizeOf → ¬ KeyRule p.expr →
      ¬ Folded p.expr → ¬ ListRule p.expr → ¬ Immediate p.expr → ¬ Fam.nameBinder p.expr →
      ¬ p.expr.IsGiven → ¬ Fam.project p.expr → ¬ ListPair p.expr →
      StepStatic w A L.rows Cr Cost (keyedCost w) p)
    (p : Place) (reach : Reached w A p) (ne : ¬ p.IsElement)
    (ns : ¬ p.expr.IsSizeOf) (nk : ¬ KeyRule p.expr) (nf : ¬ Folded p.expr)
    (nl : ¬ ListRule p.expr) (ni : ¬ Immediate p.expr) (nb : ¬ Fam.nameBinder p.expr)
    (ng : ¬ p.expr.IsGiven) (np : ¬ Fam.project p.expr) :
    StepStatic w A L.rows (pairCr Cr) (pairCost w Cost) (keyedCost w) p := by
  by_cases rule : ListPair p.expr
  · have st := pair_search F reach rule ne ns
    obtain ⟨a,b,h|h⟩ := pair_form rule <;>
      simpa only [StepStatic,pairCr,pairCost,rule,↓reduceIte,h,ListPair] using st
  simpa only [StepStatic,pairCr,pairCost,rule,↓reduceIte] using other p reach ne ns nk nf nl ni nb ng np rule

theorem pair_site {families N : Nat} {M : Memo} {Φ : Ir.Frame} {site : Occ}
    (reach : Reached w A π) (pin : PinAt w A M π.frame Φ)
    (count : families ≤ 2) (form : π.expr = site.e) (rule : ListPair π.expr) :
    families * drAS w
      (foldCr (listCr (immediateCr (nameBinderCr (givenCr w (projectCr (pairCr Cr)))))))
      (foldCost (listCost w (immediateCost (nameBinderCost (givenCost (projectCost (pairCost w Cost)))))))
      Dx Ck π ≤ Cm * siteCells w.ctx.prog A N M site π.frame Φ -
        families * helperAllowance w.ctx.prog A N M site π.frame Φ := by
  obtain ⟨_,_,env,_⟩ := QueryAStep.reached_hyp reach
  have nodes := pair_nodes reach rule (demands_finite env (reached_good reach))
  have reads : asDem w π ≤ (foldParts π).dedup.length ∧ (foldParts π).dedup.length ≤ 2 :=
    pair_reads w rule
  apply Nat.le_sub_of_add_le
  rw [← Nat.mul_add]
  apply LE.le.trans (Nat.mul_le_mul_right _ count)
  refine LE.le.trans ?_ (Nat.mul_le_mul_left Cm (Nat.le_add_right (frameCells w.ctx.prog A N M site Φ) _))
  obtain ⟨Ψ,x⟩ := π
  obtain ⟨a,b,rfl|rfl⟩ := pair_form rule
  all_goals
    have length := pin_at_length (reached_good reach) pin
    simp only [modeOf] at nodes
    simp [drAS,pairDr,unaryPaid,modeOf,foldCr,foldCost,Folded,listCost,listCr,
      immediateCr,immediateCost,Immediate,Fam.leaf,nameBinderCr,nameBinderCost,Fam.nameBinder,
      givenCr,givenCost,projectCr,projectCost,Fam.project,pairCr,pairCost,ListPair,
      helperAllowance,frameCells,← form,memberCells,cMember,findCharge,findKind,Expr.IsGiven,
      appParts,Λ,rd0,rd1,rd,rc,s0,shape,cKey,Cm]
    omega

end Lemma.Link.QueryTop
