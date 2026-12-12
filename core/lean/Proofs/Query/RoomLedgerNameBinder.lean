module
public import Proofs.Query.RoomLedgerImmediate
public import Proofs.Query.RoomLedgerRetry

/-! A name reads its member in the instance frame. A positive binder
forces a ready value or reads the place in the pending thunk's own frame.
At position zero the abstract step bypasses the search. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir.BoundProof Lemma.Ir Lemma.Ir.Room Lemma.Ir.AbsStep Lemma.Ir.OutcomeReach
  Lemma.Ir.Demand Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Link.QueryAStep Lemma.Link.QuerySearch Lemma.Link.RoomCount
  Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit

variable {w : World} {A : Annotations} {L : Limits} {π q : Place} {Cr Cost : Place → Nat}

noncomputable def nameBinderCr (f : Place → Nat) (p : Place) : Nat :=
  if Fam.nameBinder p.expr then 1 else f p

noncomputable def nameBinderCost (f : Place → Nat) (p : Place) : Nat :=
  if Fam.nameBinder p.expr then 7 else f p

theorem nameBinder_reads {c : Ctx} {M : Memo} {rs : List Place} {o : Outcome}
    (rule : Fam.nameBinder π.expr) (step : Step c M π rs o) : rs.length ≤ 1 := by
  obtain ⟨Φ,x⟩ := π
  cases x <;> simp only [Fam.nameBinder] at rule
  · cases step; exact le_rfl
  · cases step with
    | binder _ force => exact gvr_forces_len force

theorem nameBinder_search (H : TS.Hyp w A L) (reach : Reached w A π)
    (ne : ¬ π.IsElement) (ns : ¬ π.expr.IsSizeOf) (rule : Fam.nameBinder π.expr) :
    SearchStatic w π 1 7 := by
  obtain ⟨expr,fits⟩ := reached_search_expr reach
  have flat (k : Nat) : searchStepCost π k ≤ 7 := by
    obtain ⟨Φ,x⟩ := π
    cases x <;> simp only [Fam.nameBinder] at rule
    · exact (Nat.min_le_left 1 k).trans (by decide)
    · exact Nat.zero_le _
  refine ⟨fits,expr,?_,fun _ _ _ _ _ _ _ _ _ _ => flat _,⟨fun _ => flat _,le_rfl⟩,?_⟩
  · intro R gs rep dem fs hr rs o step
    have mode : modeOf π.expr = .pass := by
      obtain ⟨Φ,x⟩ := π
      cases x <;> first | rfl | exact rule.elim
    rw [mode] at hr
    exact ⟨rs.dedup_sublist.length_le.trans ((nameBinder_reads rule step).trans (by decide)),
      pass_length H (reached_good reach) ne ns rep hr step⟩
  · intro R gs rep dem fs rs o hr leaf
    obtain ⟨_,_,_,step,_⟩ := leaf_done_sound hr leaf
    exact rs.dedup_sublist.length_le.trans (nameBinder_reads rule step)

theorem nameBinder_static (H : TS.Hyp w A L)
    (other : ∀ p, Reached w A p → ¬ p.IsElement → ¬ p.expr.IsSizeOf → ¬ KeyRule p.expr →
      ¬ Folded p.expr → ¬ ListRule p.expr → ¬ Immediate p.expr → ¬ Fam.nameBinder p.expr →
      StepStatic w A L.rows Cr Cost (keyedCost w) p)
    (p : Place) (reach : Reached w A p) (ne : ¬ p.IsElement)
    (ns : ¬ p.expr.IsSizeOf) (nk : ¬ KeyRule p.expr) (nf : ¬ Folded p.expr)
    (nl : ¬ ListRule p.expr) (ni : ¬ Immediate p.expr) :
    StepStatic w A L.rows (nameBinderCr Cr) (nameBinderCost Cost) (keyedCost w) p := by
  by_cases rule : Fam.nameBinder p.expr
  · have search := nameBinder_search H reach ne ns rule
    simp only [StepStatic,nameBinderCr,nameBinderCost,rule,↓reduceIte]
    obtain ⟨Φ,x⟩ := p
    cases x <;> first | exact rule.elim | exact search
  simpa only [StepStatic,nameBinderCr,nameBinderCost,rule,↓reduceIte] using
    other p reach ne ns nk nf nl ni rule

/-- A demand determines the entire ordinary step, even if the record is
currently missing. No other place can be read after this one. -/
theorem nameBinder_forward (ne : ¬ π.IsElement) (rule : Fam.nameBinder π.expr)
    (dem : Demands w π q) (y : Outcome) : Step w.ctx (fun _ => some y) π [q] y := by
  obtain ⟨Φ,x⟩ := π
  change Fam.nameBinder x at rule
  have ng : ∀ l fb, x ≠ .given l fb := by rintro l fb rfl; exact rule.elim
  have parts : readParts x = [] := by cases x <;> first | exact rule.elim | rfl
  have body : x.bodyOp? = none := by cases x <;> first | exact rule.elim | rfl
  cases read_class ng (own_of_nonGiven_demand ng dem) with
  | «name» he hd hm => subst x; exact .name hd hm rfl
  | @binder k t σ he ht mem =>
    subst x
    cases t with
    | ready => cases mem
    | pending =>
      cases List.mem_singleton.mp mem
      exact .binder ht (.pending rfl)
  | elem0 he slot =>
    subst x
    exact (ne ⟨_,rfl,by simp [Frame.positions,List.getElem?_map,slot]⟩).elim
  | part hx => simp [parts] at hx
  | pick hx => simpa [parts] using (pick_part hx).2
  | key hx => rcases hx with rfl | rfl <;> exact rule.elim
  | cond hb | body0 hb => rw [body] at hb; cases hb
  | size he | member he | usize he => subst x; exact rule.elim

/-- Transfer an outcome from the one read, in its own frame. -/
theorem forward_out (reach : Reached w A π) (ne : ¬ π.IsElement)
    (fixed : π.expr.bodyOp? = none) {y : Outcome} (may : MayOut w q y)
    (step : Step w.ctx (fun _ => some y) π [q] y) : MayOut w π y := by
  have stable : ∀ l b, π.expr.bodyOp? = some (l,b) → ¬ w.Changes ⟨π.frame,l⟩ := by
    intro l b h
    rw [fixed] at h
    cases h
  have valid : Valid w (fun _ => some y) [q] := by
    intro p mem o eq
    obtain rfl := List.mem_singleton.mp mem
    cases eq
    exact may
  exact .step (.step step ne stable (worldDepth _ _ _ _ reach ne stable step valid)) valid

theorem nameBinder_out (reach : Reached w A π) (ne : ¬ π.IsElement)
    (rule : Fam.nameBinder π.expr) (dem : Demands w π q) {y : Outcome} (may : MayOut w q y) :
    MayOut w π y := by
  apply forward_out reach ne _ may (nameBinder_forward ne rule dem y)
  obtain ⟨Φ,x⟩ := π
  cases x <;> first | exact rule.elim | rfl

/-- On a typed element all nonrigid values are instances. On a list or
table only a pinned list can be in the explicit parts of a record. -/
theorem parts_wit (F : FamWorld w A L) (producer : GoodP w A π)
    (ns : ¬ π.expr.IsSizeOf) (good : GoodP w A q)
    (out : ∀ v, v ∈ AsPartV w q → MayOut w π (.val v))
    {k : Cnt} (cnt : CntOK w π k) : asWit w q ≤ 3 + k.v := by
  apply Nat.add_le_add_left
  apply AtMost.ncard
  obtain ⟨d,Γ,nscope,a,T,_,site,ty,-⟩ := good_typed F.hyp producer ns
  have typed := fun v (h : v ∈ AsPartV w q) =>
    TS.mayOut_ok F.hyp (out v h) v rfl h.2.1 d Γ nscope a site T ty
  by_cases elem : ∃ E, T = .elem E
  · obtain ⟨E,rfl⟩ := elem
    obtain ⟨s,sub,bound⟩ := cnt.v
    refine ⟨s.image Value.inst,fun v hv => ?_,Finset.card_image_le.trans bound⟩
    obtain ⟨j,rfl,-⟩ := TS.valTyW_elem_inst (typed v hv) hv.2.1
    exact Finset.mem_image.mpr ⟨j,sub j (out _ hv),rfl⟩
  have list (v : Value) (h : v ∈ AsPartV w q) : v.IsListLike := by
    cases typed v h <;> first | exact (elem ⟨_,rfl⟩).elim | exact ⟨_,rfl⟩
  by_cases existsV : ∃ v, v ∈ AsPartV w q
  · obtain ⟨v,hv⟩ := existsV
    have nt : ¬ MayBePresent w q := fun top => hv.2.2 ⟨top,list v hv⟩
    exact (AtMost.singleton v).mono (fun x hx => Outcome.val.inj (pinned F good nt hx.1 hv.1))
      (cnt.pos v (out v hv) (list v hv))
  exact AtMost.none (fun v h => existsV ⟨v,h⟩) _

theorem forward_wit (F : FamWorld w A L) (reach : Reached w A π)
    (ns : ¬ π.expr.IsSizeOf) (dem : Demands w π q)
    (out : ∀ v, v ∈ AsPartV w q → MayOut w π (.val v))
    {k : Cnt} (cnt : CntOK w π k) : asWit w q ≤ 3 + k.v :=
  parts_wit F (reached_good reach) ns (reached_good (reached_demand reach dem)) out cnt

theorem nameBinder_wit (F : FamWorld w A L) (reach : Reached w A π)
    (ne : ¬ π.IsElement) (rule : Fam.nameBinder π.expr) (dem : Demands w π q)
    {k : Cnt} (cnt : CntOK w π k) : asWit w q ≤ 3 + k.v := by
  have ns : ¬ π.expr.IsSizeOf := by
    obtain ⟨Φ,x⟩ := π
    cases x <;> first | exact rule.elim | simp [Expr.IsSizeOf]
  exact forward_wit F reach ns dem (fun _ h => nameBinder_out reach ne rule dem h.1) cnt

theorem nameBinder_tree (F : FamWorld w A L) (reach : Reached w A π)
    (ne : ¬ π.IsElement) (rule : Fam.nameBinder π.expr) {k : Cnt} (cnt : CntOK w π k) :
    asDem w π ≤ 1 ∧ asT w π .pass ≤ 4 + k.v := by
  have one : AtMost {q | Demands w π q} 1 := by
    apply AtMost.sub_one
    intro p hp q hq
    have step := fun r (h : Demands w π r) =>
      nameBinder_forward ne rule h (.val (.inst π.frame.instance))
    exact (List.cons.inj (Step.det (Memo.Agree.refl' _) (step p hp) (step q hq)).1).1
  have dem := one.ncard
  obtain ⟨s,sub,-⟩ := one
  have fin : {q | Demands w π q}.Finite := s.finite_toSet.subset sub
  have width : asWitMax w π ≤ 3 + k.v := by
    refine csSup_le' ?_
    rintro n ⟨q,hq,rfl⟩
    exact nameBinder_wit F reach ne rule hq cnt
  refine ⟨dem,(asT_le_asTree .pass fin).trans ((treeSize_mono_D _ dem).trans ?_)⟩
  simp only [treeSize,Nat.mul_one]
  omega


/-- The receiving occurrence can be foreign to the pending thunk. Use
the selected bindings of the original frame before the accepting lift. -/
theorem nameBinder_must_counts {c : Ctx} {es : List Entry} {fs : Finset Ir.Frame} {o : Occ}
    (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es)
    (pos : ∀ mode, ReceiverSite c A L es mode fs o)
    (frame : liftFM (c.accepting A L) π.frame ∈ fs) (form : π.expr = o.e)
    (good : GoodP (c.accepting A L) A π) (held : ForceFrame c A L es π.frame) :
    (o.W.d = π.frame.instance.definition ∧ (Concrete π.frame → o.C.d = π.frame.instance.definition)) ∧
    CntOK (c.accepting A L) π (cnt c.prog A L.rows o.W o.e o.a) ∧
      (Concrete π.frame → CntOK (c.accepting A L) π (cntB c.prog A L.rows true o.C o.e o.a)) := by
  have bound (mode : Bool) (hc : mode = true → Concrete π.frame) :
      (if mode then o.C else o.W).d = π.frame.instance.definition ∧
      CntOK (c.accepting A L) ⟨π.frame,o.e⟩
        (cntB c.prog A L.rows mode (if mode then o.C else o.W) o.e o.a) := by
    obtain ⟨_,_,_,site,_,_,env,-⟩ := entry_mixed_kids_ok setup total (pos mode) frame good.inv.2 held hc
    exact ⟨(env o.a).d,(mixed_structB setup total _ mode (Nat.lt_succ_self _) site held.made
      (notAbove_refl _) (env _) (Or.inl trivial) hc).accepting⟩
  rw [← form] at bound ⊢
  obtain ⟨wide,wcnt⟩ := bound false (by simp)
  have concrete (hc : Concrete π.frame) := bound true (fun _ => hc)
  exact ⟨⟨wide,fun hc => (concrete hc).1⟩,wcnt,fun hc => (concrete hc).2⟩

theorem nameBinder_step_le {Dx Ck : Place → Nat}
    (F : FamWorld w A L) (reach : Reached w A π) (rule : Fam.nameBinder π.expr)
    {k : Cnt} (cnt : CntOK w π k) :
    drAS w (foldCr (listCr (immediateCr (nameBinderCr Cr))))
      (foldCost (listCost w (immediateCost (nameBinderCost Cost)))) Dx Ck π ≤ 50 + 12 * k.v := by
  by_cases el : π.IsElement
  · obtain ⟨Φ,x⟩ := π
    obtain ⟨j,rfl,-⟩ := (show ∃ j, x = .binder j ∧ Φ.positions[j]? = some 0 from el)
    simp [drAS,el]
  obtain ⟨dem,nodes⟩ := nameBinder_tree F reach el rule cnt
  have eq : drAS w (foldCr (listCr (immediateCr (nameBinderCr Cr))))
      (foldCost (listCost w (immediateCost (nameBinderCost Cost)))) Dx Ck π =
      searchDr w π .pass 1 7 := by
    obtain ⟨Φ,x⟩ := π
    cases x <;> simp only [Fam.nameBinder] at rule
    all_goals simp [drAS,foldCr,foldCost,Folded,listCr,listCost,immediateCr,immediateCost,
      Immediate,Fam.leaf,nameBinderCr,nameBinderCost,Fam.nameBinder,modeOf,el]
  rw [eq,searchDr]
  omega

/-- The same per-frame payment for selectors and projections. A mixed frame
adds the wide leaf allowance while the concrete frame still pays for the
lifted result, one read and the fixed cells. -/
theorem selector_cells {P : Program} {N families step : Nat} {o : Occ} {M : Memo} {Ψ Φ : Ir.Frame}
    (count : families ≤ 2) (reads : 1 ≤ rd0 P A N true o.C o.e o.a)
    (reserved : appParts o.e o.W.ops.length = 0)
    (positive : 0 < Λ P A N true o.C o.e o.a)
    (pay : ∀ b : Bool, (b = true ↔ Concrete Ψ) →
      step + helperAllowance P A N M o Ψ Φ ≤
        45 + 2 * lenOf (M ⟨Φ,o.e⟩) + 27 * Λ P A N b (if b then o.C else o.W) o.e o.a) :
    families * step ≤ Cm * siteCells P A N M o Ψ Φ - families * helperAllowance P A N M o Ψ Φ := by
  have fixed := s0_ge o.W o.e
  have concrete : 28 * Λ P A N true o.C o.e o.a + 4 * (lenOf (M ⟨Φ,o.e⟩) + 1) + 31 ≤
      frameCells P A N M o Φ := by
    unfold frameCells
    rw [reserved,Nat.mul_comm 28]
    have base := Nat.mul_le_mul_left (Λ P A N true o.C o.e o.a) fixed
    have length := Nat.le_mul_of_pos_left (4 * (lenOf (M ⟨Φ,o.e⟩) + 1)) positive
    have read := Nat.le_mul_of_pos_right (3 * (5 + o.W.ops.length)) reads
    simp only [Nat.mul_add,Nat.sub_zero] at length read ⊢
    omega
  have wide : 28 * Λ P A N false o.W o.e o.a ≤ abstractCells P A N o := by
    unfold abstractCells
    rw [Nat.mul_comm 28]
    exact (Nat.mul_le_mul_left _ (fixed.trans (Nat.le_add_right _ _ |>.trans
      (Nat.le_add_right _ _)))).trans (Nat.le_add_right _ _)
  apply Nat.le_sub_of_add_le
  rw [← Nat.mul_add]
  apply LE.le.trans (Nat.mul_le_mul_right _ count)
  simp only [siteCells,Cm]
  split
  · rename_i hc
    have cost := pay true (by simp [hc])
    simp only [↓reduceIte] at cost
    omega
  · rename_i hc
    have cost := pay false (by simp [hc])
    simp only [Bool.false_eq_true,↓reduceIte] at cost
    omega

theorem nameBinder_site {Dx Ck : Place → Nat} {families : Nat} {o : Occ} {M : Memo} {Φ : Ir.Frame}
    (F : FamWorld w A L) (reach : Reached w A π) (count : families ≤ 2)
    (form : π.expr = o.e) (rule : Fam.nameBinder π.expr)
    (counts : CntOK w π (cnt w.ctx.prog A L.rows o.W o.e o.a) ∧
      (Concrete π.frame → CntOK w π (cntB w.ctx.prog A L.rows true o.C o.e o.a))) :
    families * drAS w (foldCr (listCr (immediateCr (nameBinderCr Cr))))
      (foldCost (listCost w (immediateCost (nameBinderCost Cost)))) Dx Ck π ≤
      Cm * siteCells w.ctx.prog A L.rows M o π.frame Φ -
        families * helperAllowance w.ctx.prog A L.rows M o π.frame Φ := by
  let P := w.ctx.prog
  let N := L.rows
  have helper : helperAllowance P A N M o π.frame Φ = 6 + 2 * lenOf (M ⟨Φ,o.e⟩) := by
    obtain ⟨Ψ,x⟩ := π
    change x = o.e at form
    cases x <;> simp only [Fam.nameBinder] at rule
    all_goals simp [helperAllowance,← form,memberCells,cMember,findCharge,QueryWorld.findKind,
      Expr.IsGiven,cKey]
  have leaves (b : Bool) (E : Room.Env) :
      Λ P A N b E o.e o.a = 1 + (cntB P A N b E o.e o.a).v := by
    rw [← form]
    obtain ⟨Ψ,x⟩ := π
    cases x <;> first | exact rule.elim | rfl
  have reads : rd0 P A N true o.C o.e o.a = 1 ∧ appParts o.e o.W.ops.length = 0 := by
    rw [← form]
    obtain ⟨Ψ,x⟩ := π
    cases x <;> first | exact rule.elim | exact ⟨rfl,rfl⟩
  refine selector_cells count (by rw [reads.1]) reads.2 (by rw [leaves]; omega) ?_
  intro b mode
  rw [helper,leaves]
  have pay {k : Cnt} (h : CntOK w π k) :=
    nameBinder_step_le (Cr := Cr) (Cost := Cost) (Dx := Dx) (Ck := Ck) F reach rule h
  cases b with
  | true =>
    have step := pay (counts.2 (mode.mp rfl))
    simp only [↓reduceIte,P,N]
    omega
  | false =>
    have step := pay counts.1
    unfold cnt at step
    simp only [Bool.false_eq_true,↓reduceIte,P,N]
    omega

end Lemma.Link.QueryTop
