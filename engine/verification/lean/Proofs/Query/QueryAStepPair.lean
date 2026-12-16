module
public import Proofs.Query.QueryAStepKeyed
public import Proofs.Query.SearchLaunch

/-! Append and top read two operand positions in Pass mode. Each distinct
place can supply at most one witness, so only the last node can build a list. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Demand Lemma.Link.QuerySearch
  Lemma.Link.QueryLists Lemma.Ir.OutcomeReach

variable {w : World} {A : Annotations} {LL : Limits} {π q : Place} {R : Place → ARec}
  {gs : List Place} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
  {depths : eval.query.table.DepthTable} {limit : Usize} {rr : eval.query.astep.ReadReps}
  {p : eval.outcome.Place} {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost N : Nat}

def ListPair : Expr → Prop
  | .append .. | .top .. => True
  | _ => False

theorem pair_form {x : Expr} (rule : ListPair x) :
    ∃ a b, x = .append a b ∨ x = .top a b := by
  cases x <;> first | exact rule.elim | exact ⟨_,_,.inl rfl⟩ | exact ⟨_,_,.inr rfl⟩

theorem pair_demand (rule : ListPair π.expr) (d : Demands w π q) :
    q ∈ π.expr.parts.map (fun x => (⟨π.frame,x⟩ : Place)) := by
  obtain ⟨Φ,x⟩ := π
  obtain ⟨a,b,rfl|rfl⟩ := pair_form rule
  all_goals
    cases d with
    | unit u => obtain ⟨_,_,_,_,_,_,eq,_⟩ := u; cases eq
    | read h =>
      cases h with
      | step hs _ mem =>
        cases hs with
        | step st => cases st; exact mem
        | keys hx => rcases hx with ⟨h,-⟩ | ⟨h,-⟩ <;> cases h
      | listOf hb | body hb | pick hb => cases hb
      | keyElem hx | keyPlace hx => rcases hx with h | h <;> cases h

theorem pair_types (H : TS.Hyp w A LL) (good : GoodP w A π) (rule : ListPair π.expr)
    (part : q ∈ π.expr.parts.map (fun x => (⟨π.frame,x⟩ : Place)))
    {v : Value} (may : MayOut w q (.val v)) : v.Rigid ∨ v.IsListLike := by
  by_cases rigid : v.Rigid
  · exact .inl rigid
  obtain ⟨d,Γ,ns,ann,site⟩ := good_placeTyW good
  obtain ⟨Φ,x⟩ := π
  obtain ⟨a,b,rfl|rfl⟩ := pair_form rule
  all_goals
    obtain ⟨al,ar,_,left,right⟩ := TS.occ_two H site.1 (show _ = [a,b] from rfl) rfl id
    obtain ⟨_,ty⟩ := TS.typedP_of H site id
    simp only [Expr.parts,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at part
    cases ty
    rename_i hl hr
    rcases part with rfl | rfl
    · cases TS.mayOut_ok H may v rfl rigid d Γ ns al ⟨left,site.2⟩ _ hl <;> exact .inr ⟨_,rfl⟩
    · have val := TS.mayOut_ok H may v rfl rigid d Γ ns ar ⟨right,site.2⟩ _ hr
      first | exact .inl (TS.GivenP.rigid_of_scalar val rfl) | cases val <;> exact .inr ⟨_,rfl⟩

theorem pair_unary (reach : Reached w A π) (rule : ListPair π.expr)
    (run : RunGiven w π R gs) :
    ∀ fs q ws, Reach (SK w.ctx R gs (modeOf π.expr) π) fs →
      SK w.ctx R gs (modeOf π.expr) π fs = .branch q ws → ws.length ≤ 1 := by
  intro fs q ws hr branch
  obtain ⟨_,mem,rfl,_⟩ := kindOf_branch branch
  obtain ⟨_,H,_,hw⟩ := reached_hyp reach
  obtain ⟨_,rep,dem,parts⟩ := run
  have good := reached_good (reached_demand reach (dem q mem))
  have mode : modeOf π.expr = .pass := by obtain ⟨a,b,h|h⟩ := pair_form rule <;> rw [h] <;> rfl
  rw [mode]
  exact pass_wit_le_one (rep q mem) (partOuts_nodup_of_rec (rep q mem) (parts q mem))
    (fun nt _ _ => qWorld_pinned hw good nt)
    (fun _ _ => pair_types H (reached_good reach) rule (pair_demand rule (dem q mem)))

theorem pair_nodes (reach : Reached w A π) (rule : ListPair π.expr)
    (fin : {q | Demands w π q}.Finite) :
    asT w π (modeOf π.expr) ≤ asDem w π + 1 := by
  refine csSup_le' ?_
  rintro _ ⟨R,gs,run,rfl⟩
  refine (tsize_le_treeSize (B := 1) gs.length [] ?_).trans ?_
  · exact fun fs q ws hr k => pair_unary reach rule run fs q ws hr k
  rw [treeSize_one]
  exact Nat.succ_le_succ (gs_le_asDem fin run.1 run.2.2.1)

noncomputable def pairDr (w : World) (π : Place) (Cr Cost : Nat) :=
  unaryPaid (asT w π (modeOf π.expr)) (Cost - 16) (asT w π (modeOf π.expr)) + Cr + asDem w π

/-- Use the same search as the ordinary AStep proof, with cumulative heap
growth. The room for temporary arithmetic still uses the full node cost. -/
theorem pair_growth (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π)
    (reach : Reached w A π) (rule : ListPair π.expr) (ne : ¬ π.IsElement)
    (dem : ∀ q ∈ gs, Demands w π q) (fin : {q | Demands w π q}.Finite)
    {Lim budget : Nat} (cells : heap.cells.val.length + pairDr w π Cr Cost ≤ budget)
    (B : SearchRest w ctx heap rr gs R π more Cr Cost Lim []) :
    eval.query.astep.abstract_step ctx heap depths limit rr p more ⦃ r =>
      Launch ctx heap depths limit rr p gs.length budget ∧ AStepGrow heap more (pairDr w π Cr Cost) r ⦄ := by
  have hk : Searched π.expr := by obtain ⟨a,b,h|h⟩ := pair_form rule <;> rw [h] <;> trivial
  have np : ∀ e l ds ty, π.expr ≠ .project e l ds ty := by
    obtain ⟨a,b,h|h⟩ := pair_form rule <;> simp [h]
  have ao : ∀ es, π.expr ≠ .and es ∧ π.expr ≠ .or es := by
    obtain ⟨a,b,h|h⟩ := pair_form rule <;> simp [h]
  have zero : suppliedCost w.ctx π + shapeCost π = 0 := by
    obtain ⟨a,b,h|h⟩ := pair_form rule <;> simp [suppliedCost,shapeCost,h]
  have base : 16 ≤ Cost := by
    obtain ⟨a,b,h|h⟩ := pair_form rule
    all_goals
      have le := B.hCostN.1 (by simp [h])
      simpa [searchStepCost,shapeCost,h] using le
  obtain ⟨b,hb,hbe⟩ := s1_spec_exists (QueryWorld.is_element_spec rfl E.hw E.hroomC hp)
  obtain rfl : b = false := by cases b <;> first | rfl | exact (ne (hbe.1 rfl)).elim
  obtain ⟨n,mode,hnode,hs,hmode⟩ := searchNode_of_expr hp.2 hk np ao
  rw [abstract_step_search hb hnode hs]
  unfold searchRule
  simp only [lift,bind_ok]
  let L := searchEnv ctx heap w R gs π Cr Cost
  have good := reached_good reach
  have total := searchTotal_searched E.H (qWorld_rowsFixed E.hW) E.hA E.hg good ne hk
  have step := searchStep_searched (π := π) hk
  have H : LoopHyp L Lim ctx.program ctx.annotations ctx.tables ctx.request p mode rr limit :=
    searchHyp E hmode B.hCr B.hroom (nodeOk_searchG (LL := LL) stepAtAll StepRefinesGrow.given_proof stepGrow_project
        stepGrow_nameBinder E.H E.hann (L := L) (ctx := ctx) rfl rfl rfl rfl hp trivial
        B.hfits B.hx total E.hC E.hWf (.of_representable E.hR) E.hδ (.of_wide B.hLim) E.hA E.hg good step B.hcost B.hCost
        B.hCostN B.hOb)
  have env := node_env E.H E.hann (L := L) (ctx := ctx) rfl rfl rfl E.hC E.hWf (.of_representable E.hR) E.hδ
    (.of_wide B.hLim) E.hA E.hg good step B.hcost
  have paid : SearchCharge L ctx p (unaryPaid L.T (Cost - 16)) := by
    refine unary_charge (L := L) (π := π) (scan := 0)
      (show Cost = 16 + (Cost - 16) by omega) rfl
      (pair_unary reach rule (runGiven_of E.hw E.hrr E.hA dem))
      (by rw [Nat.add_zero]; exact (Nat.le_add_right _ _).trans B.hroom.lim)
      H.node zero ?_ heap (heapExtends_refl _) le_rfl
    intro fs heap' memo hr ext hw hcs hlen hm nd
    obtain ⟨ready,side⟩ := env fs heap' memo hr ext hw hcs hlen hm nd
    exact stepAtAll ctx heap' w.ctx LL memo _ p _ ready (Lists.placeMono ext hp) trivial
      B.hfits B.hx side
  have start : Launch ctx heap depths limit rr p gs.length budget := by
    refine ⟨n,mode,L,Lim,_,hb,hnode,directMode_of_search hs,H,paid,.inr ⟨_,rfl⟩,rfl,rfl,rfl,rfl,
      E.hw,E.hcs,E.hD,doneDom_stepRes rfl,rawLeaves (StepInput.of_representable E.hR) B.hx (.inl hk),
      visitOther (visitDimensions E) (rawSite (StepInput.of_representable E.hR) B.hx hp.2) hp.2 (by cases hx : π.expr <;> rw [hx] at rule <;> trivial),?_⟩
    have visits : L.T ≤ asT w π (modeOf π.expr) := searchEnv_T_le_asT Cr Cost E.hw E.hrr E.hA fin dem
    change heap.cells.val.length + unaryPaid L.T (Cost - 16) L.T + unheld L.nodes heap [] ≤ budget
    simp only [unheld_nil,pairDr,unaryPaid,le_refl,↓reduceIte] at cells ⊢
    omega
  refine spec_mono (P₀ := fun r => AStepGrow heap more (pairDr w π Cr Cost) r) ?_ (fun _ h => ⟨start,h⟩)
  refine spec_bind (search_spec_charged (L := L) (look := {ctx,reps := rr,limit}) H paid depths _ more (by simp [Array.to_slice,Std.Array.empty]; rfl)
    E.hw E.hcs E.hD .nil List.nodup_nil B.hmore) ?_
  rintro ⟨res,heap1,depths1,more1⟩ ⟨_,_,_,_,growth,post⟩
  have visits : L.T ≤ asT w π (modeOf π.expr) := searchEnv_T_le_asT Cr Cost E.hw E.hrr E.hA fin dem
  change Grow L.nodes [] (unaryPaid L.T (Cost - 16) L.T) heap heap1 at growth
  rw [grow_nil] at growth
  simp only [pairDr,unaryPaid,le_refl,↓reduceIte] at growth ⊢
  cases res with
  | Err q =>
    simp only [Std.uncurry_apply_pair]
    rw [QueryWorld.branch_err',bind_ok]
    dsimp only
    rw [QueryWorld.from_residual_err',bind_ok,spec_ok]
    obtain ⟨_,_,tl,_,_,_,hm,_,len⟩ := post
    change tl.length < L.T at len
    simp only [AStepGrow,hm,List.length_append]
    omega
  | Ok g =>
    simp only [Std.uncurry_apply_pair]
    rw [QueryWorld.branch_ok',bind_ok]
    dsimp only
    refine spec_bind (gathered_into_result_spec g) ?_
    intro r result
    rw [spec_ok]
    simp only [AStepGrow,post.1]
    omega

theorem demand_distinct {ps : List Place} (sub : ∀ q, Demands w π q → q ∈ ps) :
    asDem w π ≤ ps.dedup.length := by
  have bound := Set.ncard_le_ncard (s := {q | Demands w π q})
    (fun q h => List.mem_toFinset.mpr (sub q h)) ps.toFinset.finite_toSet
  rwa [Set.ncard_coe_finset,List.card_toFinset] at bound

theorem pair_reads (w : World) (rule : ListPair π.expr) :
    let ps := π.expr.parts.map fun x => (⟨π.frame,x⟩ : Place)
    asDem w π ≤ ps.dedup.length ∧ ps.dedup.length ≤ 2 := by
  intro ps
  refine ⟨demand_distinct (fun _ => pair_demand rule),ps.dedup_sublist.length_le.trans ?_⟩
  obtain ⟨a,b,h|h⟩ := pair_form rule <;> simp [ps,h,Expr.parts]

theorem pair_abstract (E : AStepEnv w A LL ctx heap depths limit rr gs R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π)
    (reach : Reached w A π) (rule : ListPair π.expr) (ne : ¬ π.IsElement)
    (dem : ∀ q ∈ gs, Demands w π q) (fin : {q | Demands w π q}.Finite)
    (stat : SearchStatic w π Cr Cost)
    (plan : w.ctx.prog.queryRoom A N ≤ Room.roomCap) (width : Usize.max = 2 ^ 64 - 1)
    (cells : heap.cells.val.length + pairDr w π Cr Cost ≤ ledgerB w A N)
    (space : ledgerB w A N + more.val.length + pairDr w π Cr Cost + 2 ≤ Usize.max) :
    eval.query.astep.abstract_step ctx heap depths limit rr p more ⦃ r =>
      Launch ctx heap depths limit rr p gs.length (ledgerB w A N) ∧
      AStepFull ctx.program.exprs.nodes.val w gs π heap more r ∧
      AStepGrow heap more (pairDr w π Cr Cost) r ∧ AStepDet (AErr w gs R π) r ⦄ := by
  have nodes := pair_nodes reach rule fin
  have reads := pair_reads (π := π) w rule
  have total : ledgerB w A N ≤ 2 ^ 55 := room_cells plan
  have tmp := Nat.mul_le_mul_right (Cost + 5)
    (show asT w π (modeOf π.expr) ≤ 3 by omega)
  have bill := cells
  simp only [pairDr,unaryPaid,le_refl,↓reduceIte] at cells space
  have noObj : givenOg w π = [] := by
    obtain ⟨Φ,x⟩ := π
    obtain ⟨a,b,rfl|rfl⟩ := pair_form rule <;> rfl
  obtain ⟨B,uniform⟩ := searchRest_of_machine (Ob := []) (more := more) E fin dem stat reach ne
    (fun x hx => noObj ▸ hx) width
    (by rw [unheld_nil]; unfold searchDr; omega) (by omega)
  refine spec_mono (spec_and (abstract_step_grow_spec (S := []) (D := searchDr w π (modeOf π.expr) Cr Cost)
    E hp (reached_good reach) ?_) (pair_growth E hp reach rule ne dem fin bill B))
    (fun _ h => ⟨h.2.1,h.1.1,h.2.2,h.1.2.2⟩)
  intro hel
  obtain ⟨Φ,x⟩ := π
  obtain ⟨a,b,rfl|rfl⟩ := pair_form rule <;> exact ⟨Cr,Cost,_,B,uniform⟩

end Lemma.Link.QueryAStep
