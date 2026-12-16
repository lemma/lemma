module
public import Proofs.Query.RoomLedgerRegionPlaces
public import Proofs.Query.RoomLedgerRegionReady
public import Proofs.Query.RoomCountRenRoute

/-! Distinct regional objects, independent of allocation and cache state. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren
  Lemma.Ir.FrameHold Lemma.Ir.BoundProof Lemma.Ir.OutcomeChain
  Lemma.Link.RoomCount Lemma.Link.QueryWorld Lemma.Link.RoomLedger
  Lemma.Link.RoomCount.CntS Lemma.Ir.QueryDepthW.Family

variable {w : World} {A : Annotations} {L : Limits} {B : Key} {dd : Nat}
  {r : Key → Option ReqVal} {π : Place} {i : Instance}

structure RegionData (w : World) (A : Annotations) (L : Limits)
    (r : Key → Option ReqVal) (B : Key) (dd : Nat) : Prop where
  env : Demand.Env w A L
  world : ChWorld w A L
  pin : OutcomeChain.PinW w A
  hz : ∀ k, r k ≠ none → Segment.position 0 ∉ k
  req : ∀ k v, w.ctx.req k = some v → r k = some v
  root : IsRoot w B dd

theorem RegionData.noZero (D : RegionData w A L r B dd) :
    ∀ k, w.ctx.req k ≠ none → Segment.position 0 ∉ k := by
  intro k hk
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp hk
  exact D.hz k (by rw [D.req _ _ hv]; simp)

theorem RegionData.producers (D : RegionData w A L r B dd) :
    AtMost {π | RegionalProducer w A r B π} (regionalWeight w.ctx.prog A L.rows dd) := by
  let S := {π | RegionalProducer w A r B π}
  have count := regional_place_count D.env D.world D.pin D.hz D.req D.root.shape
    (isRoot_site D.env D.root)
  have fin : S.Finite := by
    by_contra inf
    obtain ⟨s,sub,sz⟩ := Set.Infinite.exists_subset_card_eq inf (regionalWeight w.ctx.prog A L.rows dd + 1)
    have := count s (fun _ h => sub h)
    omega
  exact ⟨fin.toFinset,fun _ h => fin.mem_toFinset.mpr h,
    count _ (fun _ h => fin.mem_toFinset.mp h)⟩

theorem RegionData.instances (D : RegionData w A L r B dd) :
    AtMost {i | RegionalInstance w A r B i}
      (1 + regB w.ctx.prog A L.rows dd + regionalWeight w.ctx.prog A L.rows dd) := by
  let paths := B :: (regionEnds w.ctx.prog A L.rows dd).map (B ++ ·)
  let rows : Set Instance := {j | j.path ∈ paths ∧ IsRoot w j.path j.definition ∧
    j = .mk j.definition j.path []}
  let made (π : Place) : Set Instance :=
    {j | ∃ f n args, π.expr = .apply f n args ∧ j = appInstW π.frame f n args}
  have app : AtMost {j | ∃ π ∈ {π | RegionalProducer w A r B π}, j ∈ made π}
      (regionalWeight w.ctx.prog A L.rows dd * 1) := by
    refine AtMost.biUnion D.producers fun π _ => AtMost.sub_one ?_
    rintro j ⟨f,n,args,eq,rfl⟩ k ⟨g,m,bs,eq',rfl⟩
    rw [eq] at eq'
    cases eq'
    rfl
  have row : AtMost rows (1 + regB w.ctx.prog A L.rows dd) := by
    let atPath (k : Key) : Set Instance := {j | j ∈ rows ∧ j.path = k}
    have one : ∀ k ∈ paths, AtMost (atPath k) 1 := by
      intro k _
      apply AtMost.sub_one
      rintro x ⟨⟨_,rx,ex⟩,px⟩ y ⟨⟨_,ry,ey⟩,py⟩
      have sx := isRoot_site D.env rx
      have sy := isRoot_site D.env ry
      rw [px] at sx
      rw [py] at sy
      exact ex.trans ((congrArg₂ (fun d p => Instance.mk d p []) (Option.some.inj (sx.symm.trans sy))
        (px.trans py.symm)).trans ey.symm)
    have n : AtMost {k | k ∈ paths} (1 + regB w.ctx.prog A L.rows dd) := by
      refine ⟨paths.toFinset,fun _ h => List.mem_toFinset.mpr h,(List.toFinset_card_le _).trans ?_⟩
      simp only [paths,List.length_cons,List.length_map]
      have := regionEnds_length w.ctx.prog A L.rows dd
      omega
    exact (AtMost.biUnion (f := atPath) n one).mono (fun j h => ⟨j.path,h.1,h,rfl⟩) (by simp)
  rw [Nat.mul_one] at app
  apply AtMost.of_or row app
  intro j hj
  change RegionalInstance w A r B j at hj
  obtain ⟨own,pre,ok,rowsLe,g,root⟩ := hj.endFacts D.root.shape
  rcases own_cases D.noZero root.shape hj.held.holds.1 own with ⟨eq,hroot⟩ | ⟨_,h,parent⟩
  · have shape := root.shape
    rw [← eq] at pre ok rowsLe hroot shape
    obtain ⟨q,l,shape⟩ := shape
    refine .inl ⟨?_,hroot,madeL_at_row hj.held.holds.1 shape⟩
    by_cases same : j.path = B
    · exact List.mem_cons.mpr (.inl same)
    have lt : B.length < j.path.length := lt_of_le_of_ne pre.length_le
      (fun he => same (pre.eq_of_length he).symm)
    have endp := regionEnds_mem D.env D.hz ok (isRoot_site D.env hroot) ⟨q,l,shape⟩
      (rowsLe.trans_eq D.env.hyp.rows) (RoomCount.rootAt_of_prefix D.root.shape pre)
      (by rw [← List.prefix_iff_eq_take.mp pre]; exact isRoot_site D.env D.root) lt
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,endp,by
      conv => lhs; lhs; rw [List.prefix_iff_eq_take.mp pre]
      exact List.take_append_drop ..⟩))
  · obtain ⟨f,n,args,eq,good,frame,_⟩ := Classical.choose_spec h
    refine .inr ⟨⟨h.choose,.apply f n args⟩,⟨good,frame,j,hj,?_,parent⟩,f,n,args,rfl,eq⟩
    rw [ancL_cons h]
    exact List.mem_cons_of_mem _ (self_mem_ancL _)

theorem regional_weight_cells (P : Program) [ReadPolicy P] (A : Annotations) (N d : Nat) :
    17 * regionalWeight P A N d ≤ regC P A N d ∧ regB P A N d ≤ 2 * regionalWeight P A N d := by
  let F := regionFrames P A N d
  let os := occW P A N true F
  have per [perPolicy : ReadPolicy P] (reg : Bool) (o : Occ) : 16 * o.F ≤ o.cells P A N reg := by
    unfold Occ.cells
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right 16 _)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have sum : 16 * (os.map (·.F)).sum ≤ (os.map (Occ.cells P A N true)).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum (fun o _ => per true o)
  have size : 16 ≤ cellsSize P A N := per (perPolicy := .prepared P) false
    ⟨P.root,rootEnv P A N P.root,rootEnv P A N P.root,.sizeOf 0 0,default,1,[],false⟩
  have hs := Nat.mul_le_mul_left (sized P F) size
  unfold regC regB regionalWeight
  dsimp only [os,F] at *
  omega

end Lemma.Link.QueryTop
