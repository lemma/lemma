module
public import Proofs.Query.RustSearchTotalEw
public import Proofs.Query.RustAStepSpec
public import Proofs.Steps.ListsBStep
public import Proofs.Machine.Env

/-! A node of the values search with the operand fixed. The list is a real
outcome even when the operand is absent from the table of supplied records. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.QueryDepthW.QueryTwo Lemma.Ir.RecordJoin Lemma.Link.QuerySearch

variable {w : World} {A : Annotations} {LL : Limits} {Φ : Ir.Frame} {x l e : Expr}
  {v : Value} {ts : List Ir.Thunk} {R : Place → ARec} {gs : List Place} {fs : List LFrame}

theorem ew_closed {ρ : Place} (pin : ∀ o, MayOut w ρ o ↔ o = .val v) :
    ¬ MayBePresent w ρ := by
  rintro ⟨o,h,p⟩
  exact val_notPresent v ((pin o).mp h ▸ p)

theorem ew_entry {ρ : Place} (pin : ∀ o, MayOut w ρ o ↔ o = .val v) :
    EntryOk w.ctx ρ (.val v) := by
  have may := (pin _).mpr rfl
  obtain ⟨Ψ,y⟩ := ρ
  constructor
  · intro f n args eq
    change y = _ at eq
    subst y
    rw [TS.apply_mayOut may]
    exact ⟨fun _ => none, [], Step.apply⟩
  · intro j fb us eq _
    change y = _ at eq
    subst y
    have closed := ew_closed pin
    rcases classify may with h | ⟨M,rs,step,-⟩
    · exact (closed h).elim
    generalize hv : Outcome.val v = o at step
    cases step with
    | step hs _ _ _ => exact ⟨_,_,hs⟩
    | supplied hb hd hm hu _ =>
      exact (closed (present_of fun _ h => MayOut.opened hb hd hm hu h)).elim
    | openReads => exact absurd hv (Ne.symm (raise_not_val _ _ _ _))
    | keys hx => rcases hx with ⟨h,_⟩ | ⟨h,_⟩ <;> cases h

theorem ew_memo (pin : ∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v)
    (exactR : ∀ r ∈ gs, ARec.Rep w r (R r))
    (reach : Reach (SKF w.ctx R gs .values ⟨Φ,x⟩ (ewF ⟨Φ,l⟩ v)) fs)
    (nd : ((nodeEntries (ewF ⟨Φ,l⟩ v) fs).map (·.place)).Nodup) :
    MemoOk w.ctx (nodeEntries (ewF ⟨Φ,l⟩ v) fs) := by
  obtain ⟨wit,dom⟩ := ew_witnesses reach
  refine ⟨nd,?_⟩
  change (⟨Φ,l⟩ :: (fs.filterMap chosenE).map (·.place)).Nodup at nd
  have rest := TS.memoOk_witnesses (List.nodup_cons.mp nd).2 wit dom exactR
  intro a ha
  rcases List.mem_cons.mp ha with rfl | h
  · exact ew_entry pin
  exact rest.2 a h

/-- At these operators the step proof uses only the typed bodies of sort
and the two folds. The scan's actual input length controls its arithmetic. -/
theorem ew_body (H : TS.Hyp w A LL) (hx : EwX x l e) (good : GoodP w A ⟨Φ,x⟩)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {es : List Entry} {p : eval.outcome.Place}
    (env : StepEnv ctx heap w.ctx LL memo es)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p ⟨Φ,x⟩)
    (typed : TS.MemoTyW w.ctx.prog A (Memo.ofEntries es)) :
    Lists.StepBody ctx.program.exprs.nodes.val w.ctx es ⟨Φ,x⟩
      (eval.steps.step ctx heap memo p 0#usize) heap := by
  obtain ⟨d,Γ,ns,a,site⟩ := good_placeTyW good
  rcases hx with rfl | ⟨dir,rfl⟩ | ⟨ty,rfl⟩ | rfl
  · exact Lists.filter_body env hp trivial
  · apply Lists.sort_body env hp trivial
    rintro u b k eq
    cases eq
    exact TS.side_sort H typed site
  · apply Lists.sumProduct_body env hp trivial
    · rintro u b k eq
      cases eq
      exact TS.side_sum H typed site
    · intros u b eq; cases eq
  · apply Lists.sumProduct_body env hp trivial
    · intros u b k eq; cases eq
    · intros u b eq
      cases eq
      exact TS.side_product H typed site

theorem ew_result (H : TS.Hyp w A LL) (hx : EwX x l e) (good : GoodP w A ⟨Φ,x⟩)
    (u : Value) (out : StepOut w ⟨Φ,x⟩ (.val u)) : u.Rigid ∨ u.IsListLike := by
  by_cases rigid : u.Rigid
  · exact .inl rigid
  obtain ⟨d,Γ,ns,a,site⟩ := good_placeTyW good
  obtain ⟨T,ty⟩ := TS.typedP_of H site (by
    rcases hx with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl <;> simp [Expr.IsSizeOf])
  obtain ⟨M,rs,step,valid⟩ := out
  have val := TS.mayOut_ok H (.step step valid) u rfl rigid d Γ ns a site
  rcases hx with rfl | ⟨dir,rfl⟩ | ⟨ty',rfl⟩ | rfl
  · cases ty with
    | filter hl hb =>
      cases val _ (.filter hl hb) <;> exact .inr ⟨_,rfl⟩
  · cases ty with
    | sort hl hb hk =>
      cases val _ (.sort hl hb hk) <;> exact .inr ⟨_,rfl⟩
  · cases ty with
    | sum hl hb ht hw =>
      exact .inl (TS.GivenP.rigid_of_scalar (val _ (.sum hl hb ht hw))
        (by rcases ht with rfl | ⟨_,rfl⟩ <;> rfl))
  · cases ty with
    | product hl hb ht =>
      exact .inl (TS.GivenP.rigid_of_scalar (val _ (.product hl hb ht))
        (by rcases ht with rfl | rfl <;> rfl))

theorem ew_done_cost (H : TS.Hyp w A LL) (hx : EwX x l e) (good : GoodP w A ⟨Φ,x⟩)
    (hv : v.asList? = some ts) {M : Memo} (typed : TS.MemoTyW w.ctx.prog A M)
    (fixed : M ⟨Φ,l⟩ = some (.val v)) {rs : List Place} {o : Outcome}
    (step : Step w.ctx M ⟨Φ,x⟩ rs o) :
    rs.dedup.length = ts.length + 1 ∧ o.listLen ≤ ts.length := by
  obtain ⟨rfl,os,gets,op⟩ := (ew_step hx hv fixed _ _).mp step
  refine ⟨Lists.lb_reads_dedup_length ..,?_⟩
  cases o with
  | violation => exact Nat.zero_le _
  | val u =>
    rcases Family.strict_cases op with ⟨vs,vals,res⟩ | hn
    · obtain ⟨d,Γ,ns,a,site⟩ := good_placeTyW good
      have scalar : u.Rigid → (Outcome.val u).listLen ≤ ts.length := by
        intro hr
        have := hr.asList_none
        cases u <;> first | exact Nat.zero_le _ | cases this
      rcases hx with rfl | ⟨dir,rfl⟩ | ⟨ty,rfl⟩ | rfl
      · cases res
        exact FIter.keep_length _ _
      · cases res
        exact FIter.sortThunks_length _ _ _
      · exact scalar (QuerySimStepList.sumOut_scalar res)
      · rcases QuerySimStepList.productOut_single res with hr | rfl
        · exact scalar hr
        obtain ⟨T,_,_,all⟩ := TS.side_product H typed site _ _ _ _ fixed hv gets vals
        exact scalar (TS.ofElem_rigid u T (all u List.mem_cons_self))
    · exact (hn u rfl).elim

end Lemma.Link.QueryAStep
