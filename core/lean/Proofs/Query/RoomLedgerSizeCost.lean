module
public import Proofs.Query.RoomLedgerSizeStep
public import Proofs.Query.RoomLedgerCompute

/-! Specialize the actual step at sizes and the helpers at sizes and junctions. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.OutcomeReach
  Lemma.Ir.QueryDepthW Lemma.Ir.RecordJoin Lemma.Ir.Record Lemma.Link.QueryAStep
  Lemma.Link.QuerySearch Lemma.Link.QueryWorld

variable {w : World} {A : Annotations} {L : Limits} {Φ : Ir.Frame} {m u N : Nat}
  {Cr Cost Ck Db Kg Kel Dk Dm De Df : Place → Nat} {π : Place}

theorem junction_rigid {x : Expr} (scan : Junction x) (v : Value)
    (h : MayOut w ⟨Φ,x⟩ (.val v)) : v.Rigid := by
  obtain ⟨xs,rfl | rfl⟩ := scan
  all_goals
    generalize hq : Outcome.val v = q at h
    cases h with
    | step ha _ =>
      subst hq
      cases ha with
      | step st _ _ _ =>
        cases st with
        | _ =>
          rename_i ho
          obtain ⟨b,rfl⟩ := AbsStep.junction_val ho
          exact Decide.rigid_bool b
      | keys hx => rcases hx with ⟨h,-⟩ | ⟨h,-⟩ <;> cases h
    | free _ _ hv | split _ _ _ hv | unknown _ hv => exact hv v hq.symm
    | pick hx | pickFree hx => simp [Expr.picksFrom?] at hx
    | changing hb => simp [Expr.bodyOp?] at hb

/-- Body, pick, element and given joins all pass through a size or junction result.
Rigid values and violations contribute no list. -/
theorem scalar_elems_empty {CB : ARep} {x : Expr} (form : x.IsSizeOf ∨ Junction x)
    (scalar : ∀ v, MayOut w ⟨Φ,x⟩ (.val v) → v.Rigid) (h : ElemsRep w ⟨Φ,x⟩ CB) :
    listsOf CB = [] := by
  obtain ⟨C,rds,CG,CE,CP,R3,R4,R5,st,given,elem,pick,body,_⟩ := h
  have casesX : (∃ m u, x = .sizeOf m u) ∨ ∃ xs, x = .and xs ∨ x = .or xs :=
    form.imp_left Rank.RKA.sizeOf_of
  have g : ARep.Same CG C := by
    rcases casesX with ⟨_,_,rfl⟩ | ⟨_,rfl | rfl⟩ <;> simpa [givenRep,OpenedAt] using given
  have el : ARep.Same CE CG := by
    rcases casesX with ⟨_,_,rfl⟩ | ⟨_,rfl | rfl⟩ <;> simpa [elementRep,elemList?,Place.IsElement] using elem
  have pk : ARep.Same CP CE := by
    rcases casesX with ⟨_,_,rfl⟩ | ⟨_,rfl | rfl⟩ <;> exact pick
  have bd : ARep.Same CB CP := by
    rcases casesX with ⟨_,_,rfl⟩ | ⟨_,rfl | rfl⟩ <;> exact body
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v mem
  rw [listsOf_same bd,listsOf_same pk,listsOf_same el,listsOf_same g] at mem
  rcases st with ⟨S,exactS,may,_⟩ | ⟨_,⟨⟨first,eq⟩,_⟩,_⟩ | ⟨_,⟨⟨_,eq⟩,_⟩,_⟩ | ⟨_,⟨eq,_⟩,_⟩
  · obtain ⟨out,list,_⟩ := (listsOf_exact exactS).mp mem
    rcases out with real | ⟨_,rigid⟩
    · exact rigid_not_listLike (scalar v (may _ real)) list
    · exact rigid_not_listLike (rigid v rfl) list
  · rcases casesX with ⟨_,_,rfl⟩ | ⟨_,rfl | rfl⟩ <;> cases first <;> cases eq
  · rcases casesX with ⟨_,_,rfl⟩ | ⟨_,rfl | rfl⟩ <;> cases eq
  · rcases casesX with ⟨_,_,rfl⟩ | ⟨_,rfl | rfl⟩ <;> rcases eq with eq | eq <;> cases eq

theorem size_elems_empty {CB : ARep} (h : ElemsRep w ⟨Φ,.sizeOf m u⟩ CB) :
    listsOf CB = [] :=
  scalar_elems_empty (x := .sizeOf m u) (.inl trivial) (fun _ => sizeOf_val_rigid) h

/-- Only the size arm installs a new bound. -/
noncomputable def atSize (n : Nat) (f : Place → Nat) (p : Place) : Nat :=
  if p.expr.IsSizeOf then n else f p

theorem size_helpers (w : World) (Φ : Ir.Frame) (m u : Nat) :
    RunCost w (atSize 0 Kg) (atSize 0 Kel) (atSize 0 Dk) (atSize 0 Dm) (atSize 0 De) (atSize 0 Df)
      ⟨Φ,.sizeOf m u⟩ := by
  refine ⟨fun _ _ _ _ => Nat.zero_le _,?_,(fun _ _ h => nomatch h),
    (fun _ _ _ h => nomatch h),(fun _ _ _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
  intro CB h nd
  rw [size_elems_empty h]
  exact Nat.zero_le _

/-- Only sizes and junctions have all six helper charges discharged here. -/
noncomputable def helperCost (f : Place → Nat) (p : Place) : Nat :=
  if Junction p.expr then 0 else atSize 0 f p

theorem junction_helpers (scan : Junction π.expr) :
    RunCost w (helperCost Kg) (helperCost Kel) (helperCost Dk)
      (helperCost Dm) (helperCost De) (helperCost Df) π := by
  obtain ⟨Ψ,x⟩ := π
  have empty := fun CB (h : ElemsRep w ⟨Ψ,x⟩ CB) =>
    scalar_elems_empty (.inr scan) (junction_rigid scan) h
  change Junction x at scan
  obtain ⟨xs,rfl | rfl⟩ := scan
  all_goals
    refine ⟨fun _ _ _ _ => Nat.zero_le _,?_,(fun _ _ h => nomatch h),
      (fun _ _ _ h => nomatch h),(fun _ _ _ h => nomatch h),(fun _ _ _ h => nomatch h)⟩
    intro CB h nd
    rw [empty CB h]
    exact Nat.zero_le _

theorem entry_helpers (ordinary : ¬ π.expr.IsSizeOf → ¬ Junction π.expr →
    RunCost w Kg Kel Dk Dm De Df π) :
    RunCost w (helperCost Kg) (helperCost Kel) (helperCost Dk)
      (helperCost Dm) (helperCost De) (helperCost Df) π := by
  by_cases scan : Junction π.expr
  · exact junction_helpers scan
  by_cases size : π.expr.IsSizeOf
  · obtain ⟨Ψ,x⟩ := π
    obtain ⟨a,b,rfl⟩ := Rank.RKA.sizeOf_of size
    have zero := size_helpers (Kg := Kg) (Kel := Kel) (Dk := Dk) (Dm := Dm) (De := De) (Df := Df) w Ψ a b
    obtain ⟨g,el,k,mem,last,find⟩ := zero
    constructor <;> simp only [helperCost,scan,↓reduceIte] <;> assumption
  obtain ⟨g,el,k,mem,last,find⟩ := ordinary size scan
  constructor <;> simp only [helperCost,scan,atSize,size,↓reduceIte] <;> assumption

/-- The table annotation bounds the temporary row scan independently of
the search charge, including a lookup of a computed index. -/
theorem lookup_static (E : Demand.Env w A L) {t : Expr} {ks : List Expr}
    (good : GoodP w A ⟨Φ,.lookup t ks⟩) :
    StepStatic w A L.rows Cr Cost Ck ⟨Φ,.lookup t ks⟩ := by
  intro rows out
  obtain ⟨d,Γ,ns,a,site⟩ := Family.good_placeTyW good
  obtain ⟨T,ty⟩ := infra.occTyped w.ctx A L d Γ ns _ a E.hyp.setup site.1 (by simp [Expr.IsSizeOf])
  obtain ⟨s,ps,table⟩ := Lists.typed_lookup_table ty t ks rfl
  obtain ⟨pa,occ⟩ := TS.occ_part E.hyp site.1 (p := t) rfl (by simp [Expr.IsGiven])
    (by simp [Expr.parts])
  have len := (TS.valTyW_elems (TS.mayOut_ok E.hyp out _ rfl
    (TS.not_rigid_of_asList rfl) d Γ ns pa ⟨occ,site.2⟩ _ table) rfl).1
  rw [List.length_map] at len
  have max := TS.occ_longest E.hyp.setup occ
  have longestBound : longest ≤ 2 ^ 30 := by decide
  have cells : ledgerB w A L.rows ≤ 2 ^ 55 := QueryLists.room_cells E.hyp.setup.planned.hroom
  omega

theorem key_static (E : Demand.Env w A L)
    (ordinary : ∀ p, Reached w A p → ¬ p.IsElement → ¬ p.expr.IsSizeOf → ¬ KeyRule p.expr →
      StepStatic w A L.rows Cr Cost (keyedCost w) p)
    (p : Place) (reach : Reached w A p) (ne : ¬ p.IsElement) (ns : ¬ p.expr.IsSizeOf) :
    StepStatic w A L.rows Cr Cost (keyedCost w) p := by
  by_cases key : KeyRule p.expr
  · obtain ⟨Ψ,x⟩ := p
    cases x <;> simp only [KeyRule] at key
    · exact fun _ _ pin hv => le_pinnedBill pin hv
    · exact fun _ _ pin hv => le_pinnedBill pin hv
    · exact lookup_static E (reached_good reach)
  exact ordinary p reach ne ns key

theorem entry_static (E : Demand.Env w A L)
    (ordinary : ∀ p, Reached w A p → ¬ p.IsElement → ¬ p.expr.IsSizeOf → StepStatic w A N Cr Cost Ck p)
    (p : Place) (reach : Reached w A p) (ne : ¬ p.IsElement) :
    StepStatic w A N (atSize 1 Cr) (atSize 20 Cost) Ck p := by
  by_cases size : p.expr.IsSizeOf
  · obtain ⟨Ψ,x⟩ := p
    obtain ⟨a,b,rfl⟩ := Rank.RKA.sizeOf_of size
    simpa only [StepStatic,atSize,size,↓reduceIte] using size_fold_static E (reached_good reach)
  simpa only [StepStatic,atSize,size,↓reduceIte] using ordinary p reach ne size

/-- No elementwise loop is a size. Its growth function is unchanged. -/
theorem entry_dx (w : World) (Cr Cost Db : Place → Nat) :
    dxOf w (atSize 1 Cr) (atSize 20 Cost) Db = dxOf w Cr Cost Db := by
  funext p
  by_cases size : p.expr.IsSizeOf
  · obtain ⟨a,b,eq⟩ := Rank.RKA.sizeOf_of size
    simp [dxOf,eq]
  simp only [dxOf,atSize,size,↓reduceIte]

/-- The actual component sum, using the proved producer costs at synthetic sizes. -/
noncomputable def entryDr (w : World) (Cr Cost Ck Db Kg Kel Dk Dm De Df : Place → Nat) :
    Place → Nat :=
  computeDr w (drAS w (atSize 1 Cr) (atSize 20 Cost) (dxOf w Cr Cost Db) Ck)
    (helperCost Kg) (helperCost Kel) (helperCost Dk) (helperCost Dm) (helperCost De) (helperCost Df)

/-- Two nodes at 25 cells each, room for one read and one demand, and
the three cells charged unconditionally for the body rules. -/
theorem entryDr_size (E : Demand.Env w A L) (good : GoodP w A π) (size : π.expr.IsSizeOf) :
    entryDr w Cr Cost Ck Db Kg Kel Dk Dm De Df π ≤ 55 := by
  obtain ⟨Ψ,x⟩ := π
  obtain ⟨a,b,rfl⟩ := Rank.RKA.sizeOf_of size
  obtain ⟨dem,tree⟩ := size_search_bounds E good
  simp [entryDr,computeDr,drAS,foldDr,foldNodes,AbsStep.foldViolate,helperCost,Junction,atSize,Expr.IsSizeOf,rgCost,RgPush]
  omega

end Lemma.Link.QueryTop
