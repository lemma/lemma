module
public import Proofs.Query.RoomLedgerStepSearch
public import Proofs.Query.RoomCountCntReads
public import Proofs.Query.QueryAStepOther

/-! The search of a synthetic size can branch only on the expression
declared in its unit row. In values mode that branch has at most one child. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.AbsStep Lemma.Ir.Demand Lemma.Ir.OutcomeReach
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS
  Lemma.Link.QueryAStep Lemma.Link.QuerySearch Lemma.Link.QueryLists

variable {w : World} {A : Annotations} {L : Limits} {Φ : Ir.Frame} {m u : Nat} {ρ : Place}

/-- The size producer, including the empty binder stack and the exact declared row. -/
theorem size_producer (E : Demand.Env w A L) (good : GoodP w A ⟨Φ,.sizeOf m u⟩) :
    Φ = Φ.instance.sizeFrame ∧ ∃ D t r, w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧
      t ∈ D.tables ∧ r ∈ t.rows ∧ t.measure = m ∧ r.name = u := by
  obtain ⟨⟨_,_,d,Γ,ns,ops,a,hd,occ,ty,_⟩,_⟩ := good.inv
  obtain ⟨owner,rfl,D,t,r,defn,tab,row,measure,unitName⟩ := occR_sizeOf E.hyp.setup occ
  refine ⟨?_,D,t,r,hd ▸ defn,tab,row,measure,unitName⟩
  have empty : Φ.bound = [] := List.eq_nil_of_length_eq_zero (TS.frameW_inv ty).2.2.2.1
  cases Φ
  simp only [Frame.bound,Frame.owner] at empty owner
  subst_vars
  rfl

theorem size_step_cost {c : Ctx} {M : Memo} {rs : List Place} {o : Outcome}
    (step : Step c M ⟨Φ,.sizeOf m u⟩ rs o) : rs.dedup.length ≤ 1 ∧ o.listLen = 0 := by
  constructor
  · cases step
    simp
  cases o with
  | violation => rfl
  | val v =>
    obtain ⟨q,num,_⟩ := step_sizeOf_val step v rfl
    cases v <;> first | rfl | cases num

theorem size_fold_static (E : Demand.Env w A L) (good : GoodP w A ⟨Φ,.sizeOf m u⟩) :
    ∃ ps, FoldStatic w ⟨Φ,.sizeOf m u⟩ ps 1 20 := by
  obtain ⟨frame,D,t,r,defn,tab,row,rfl,rfl⟩ := size_producer E good
  have found := Definition.size_of_mem (E.hyp.setup.planned.haccepted.htyped.2.2 _ D defn).1 tab row
  refine ⟨[⟨Φ,r.size⟩],by simp [foldOperands,defn,found],by simp,
    fun _ _ _ => frame,(fun _ h => nomatch h),.inr ⟨_,_,rfl⟩,?_,?_,by change 16 + 0 ≤ 20; decide⟩
  · intro R gs rep dem fs reach rs o step
    obtain ⟨len,out⟩ := size_step_cost step
    exact ⟨len.trans (by decide),out.le.trans (Nat.zero_le _)⟩
  · intro R gs rep dem fs rs o reach done
    obtain ⟨_,_,step,_⟩ := stepRes_done done
    obtain ⟨len,out⟩ := size_step_cost step
    simp only [shapeCost,out]
    omega

theorem size_demand_row (dem : Demands w ⟨Φ,.sizeOf m u⟩ ρ) :
    SizeRow w ⟨Φ,.sizeOf m u⟩ ρ :=
  sizeOf_reads (own_of_nonGiven_demand (by simp) dem)

/-- Non-rigid values in an exact operand record would have to be typed
at the size expression. Every value of that type is numeric. -/
theorem size_row_parts (E : Demand.Env w A L) (good : GoodP w A ⟨Φ,.sizeOf m u⟩)
    (dem : Demands w ⟨Φ,.sizeOf m u⟩ ρ) : AsPartV w ρ = ∅ := by
  obtain ⟨Ψ,m',u',D,x,eq,defn,found,rfl⟩ := size_demand_row dem
  cases eq
  have frame := (size_producer E good).1
  have inst := goodP_instTyW good
  obtain ⟨t,tab,r,row,rfl,rfl,rfl⟩ := Definition.size_mem found
  apply Set.eq_empty_of_forall_notMem
  rintro v ⟨may,nr,_⟩
  have typed := (E.hyp.setup.planned.haccepted.htyped.2.2 _ D defn).2.2 t tab r row
  have val := TS.outAll_of_not_rigid E.hyp may nr
  have ft : FrameTyW w.ctx.prog A Φ ⟨Φ.instance.definition,[]⟩ [] := by
    exact frame.symm ▸ TS.frameW_size inst
  obtain ⟨q,num⟩ := TS.numOf_of_sizeTyW (val _ _ _ _ ⟨Occ.size defn tab row,ft⟩ _ typed.1)
  exact nr (QuerySimStepStrict.numOf_rigid (by rw [num]; rfl))

theorem size_search_bounds (E : Demand.Env w A L) (good : GoodP w A ⟨Φ,.sizeOf m u⟩) :
    asDem w ⟨Φ,.sizeOf m u⟩ ≤ 1 ∧ asT w ⟨Φ,.sizeOf m u⟩ .values ≤ 2 := by
  have one : asDem w ⟨Φ,.sizeOf m u⟩ ≤ 1 := by
    apply (Set.ncard_le_one (demands_finite E good)).mpr
    intro x hx y hy
    exact sizeRow_unique (size_demand_row hx) (size_demand_row hy)
  refine ⟨one,csSup_le' ?_⟩
  rintro n ⟨R,gs,⟨nd,rep,dem,parts⟩,rfl⟩
  have len := (gs_le_asDem (demands_finite E good) nd dem).trans one
  refine LE.le.trans (tsize_le_treeSize (B := 1) gs.length [] ?_) ?_
  · intro fs q ws reach branch
    obtain ⟨_,mem,rfl,_⟩ := kindOf_branch (by simpa using branch)
    have empty := size_row_parts E good (dem q mem)
    have nodup := parts q mem
    cases eq : (R q).rep with
    | single => simp [witnesses]
    | top p =>
      rw [eq] at nodup
      rw [witnesses,partOuts_length,partVals_length (rep q mem) (.inl eq) nodup,empty,Set.ncard_empty]
      decide
    | plain f p =>
      rw [eq] at nodup
      rw [witnesses,partOuts_length,partVals_length (rep q mem) (.inr ⟨f,eq⟩) nodup,empty,Set.ncard_empty]
      decide
  · rw [treeSize_one]
    omega

end Lemma.Link.QueryTop
