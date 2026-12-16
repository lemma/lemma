module
public import Proofs.Query.RoomLedgerEntryMustElements

/-! Charge the original operands shared by all positive and zero binder slots. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir.OutcomeChain Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.BoundProof Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit
  Lemma.Link.QueryWorld

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {ch : Key → Key} {rec : Place → ARec → Prop}

open Lemma.Link.RoomCount.ThunkProv

def EntryBinderSource (w : World) (π τ : Place) : Prop :=
  ∃ k t j op, π.expr = .binder k ∧ π.frame.bound[k]? = some ((t,j),op) ∧
    ((j ≠ 0 ∧ t = .pending τ.expr τ.frame) ∨ ∃ l Ψ, j = 0 ∧ t = .pending l Ψ ∧
      ElemFrom w ⟨Ψ,l⟩ (.pending τ.expr τ.frame))

/-- Shifting a must frame preserves the enclosing operator and commutes with
dropping the inside part of that frame. -/
theorem must_lift_slot (w : World) {Φ : Frame} {t : Thunk} {j : Nat} {op : Expr} {k : Nat}
    (slot : Φ.bound[k]? = some ((t,j),op)) :
    ∃ v, (liftFM w Φ).bound[k]? = some v ∧ v.2 = op ∧
      outF (liftFM w Φ) k = liftFM w (outF Φ k) := by
  obtain ⟨i,bs,ow⟩ := Φ
  change bs[k]? = _ at slot
  induction bs generalizing k with
  | nil => simp at slot
  | cons b bs ih =>
    obtain ⟨⟨t',j'⟩,op'⟩ := b
    rw [liftFM_cons]
    cases k with
    | zero =>
      cases slot
      refine ⟨_,rfl,rfl,?_⟩
      cases eq : liftFM w (.mk i bs ow) with
      | mk i' bs' ow' => simp [outF,outside,Frame.extend,Frame.instance,Frame.owner,Frame.bound,← eq]
    | succ k =>
      obtain ⟨v,hv,opEq,tail⟩ := ih slot
      exact ⟨v,hv,opEq,tail⟩

theorem must_binder_pair [policy : ReadPolicy c.prog] [ReadCoverage (c.accepting A L) policy]
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (choice : ClassChoice (c.accepting A L) ch)
    (rep : ∀ τ a, rec τ a → ARec.Rep (c.accepting A L) τ a) (omitClass : Option Bool) :
    let w := c.accepting A L
    let u := c.widening A L
    FinLe (directOutputs .must w ch e.place rec {π | entryRowClass w u A π.frame.instance ≠ omitClass}
      (EntryBinderSource w))
      (((occs c.prog A L.rows).map (positiveReserve c.prog A L.rows)).sum) := by
  intro w u
  let K := KCanon .must w ch e.place rec
  let eligible (π : Place) := entryRowClass w u A π.frame.instance ≠ omitClass
  obtain ⟨cover,covers,-⟩ := canon_accepting_exact hS hT he choice rep
  let s := cover.filter fun π => π ∈ K ∧ eligible π
  have inside (π : Place) (h : π ∈ s) : π ∈ K := (Finset.mem_filter.mp h).2.1
  have held := fun π h => ids_cwm_accepting hS hT he choice rep (inside π h).1
  let I := entryPairInst w u A s omitClass
  have defn : ∀ d i, i ∈ I d → i.definition = d := fun d i hi =>
    instSM_defn s d i (Finset.mem_filter.mp hi).1
  have typed := fun d i (hi : i ∈ I d) =>
    instSM_instTyW (w' := u) (fun π hπ => (held π hπ).1) d i (Finset.mem_filter.mp hi).1
  let nodes := entryNodes c.prog A L.rows (MfM c A L) I
  let safe (τ : Place) := Ids .must w ch e.place rec τ ∧ ¬ Canon w ch 0 τ τ
  let outs (x : EntNode × Occ) := {σ | ∃ π ∈ s, liftFM w π.frame ∈ x.1.2.2.2.2 ∧ π.expr = x.1.1 ∧
    ∃ τ, EntryBinderSource w π τ ∧ safe τ ∧ σ ∈ sourceOutputs w τ}
  have nodeBound (x : EntNode × Occ) (hx : x ∈ nodes) : AtMost (outs x) (positiveReserve c.prog A L.rows x.2) := by
    obtain ⟨⟨D,d⟩,hd,root⟩ := List.mem_flatMap.mp hx
    obtain ⟨ro,hr,node⟩ := List.mem_flatMap.mp root
    have dd := List.mem_zipIdx_iff_getElem?.mp hd
    have fits := entryPair_nodes hS choice held inside omitClass d D dd ro hr
    have pos := receiverSites hS hT false dd hr (defn d) (typed d) _ x node
    let fs := x.1.2.2.2.2
    have budget : ParentBudget fs x.2.W x.2.abs := by
      apply forall₂_mem_zip (R := fun (n : Node) (o : Occ) => ParentBudget n.2.2.2.2 o.W o.abs) _ x node
      apply slot_occ_with _ _ _ _ ParentBudget
        (fun op l kid a parent card _ => parentBudget_body parent card (Nat.succ_pos _))
      · intro k; simp [rootEnv,Cnt.zero]
      · exact fits
    by_cases binder : ∃ k, x.2.e = .binder k
    · obtain ⟨k,form⟩ := binder
      let group (p : Place) := {τ : Place | ∃ π ∈ s, liftFM w π.frame ∈ fs ∧ π.expr = x.2.e ∧
        ∃ t j op, π.frame.bound[k]? = some ((t,j),op) ∧
        ((j ≠ 0 ∧ t = .pending τ.expr τ.frame) ∨ ∃ l Ψ, j = 0 ∧ t = .pending l Ψ ∧
          ElemFrom w ⟨Ψ,l⟩ (.pending τ.expr τ.frame)) ∧ safe τ ∧ (⟨liftFM w (outF π.frame k),op⟩ : Place) = p}
      have selection {π τ : Place} (h : π ∈ s) (hf : liftFM w π.frame ∈ fs) {t j op}
          (slot : π.frame.bound[k]? = some ((t,j),op)) (selected) (ok : safe τ) :=
        must_binder_operand hS hT pos.2 hf (held π h).1.inv.2
          ⟨entry_selected_binds hS hT he choice rep (inside π h).1,(held π h).2⟩ form ok.2 slot selected
      have zero (π : Place) (h : π ∈ s) : ZeroCh w (outF π.frame k) := by
        obtain ⟨⟨i,bs,ow⟩,y⟩ := π
        exact SrcM.zeroCh hS ⟨OutcomeSib.holdF_outside (lpm_of_cwm (held _ h).2) k,
          OutcomeSib.goodF_outside (held _ h).1.inv.2 k⟩
      have cap (p : Place) : AtMost (group p) (x.2.W.ops.getD k Cnt.zero).el := by
        by_cases present : ∃ τ, τ ∈ group p
        · obtain ⟨τ,π,h,hf,-,t,j,op,slot,sel,ok,rfl⟩ := present
          obtain ⟨l,b,body,-,cnt,-⟩ := selection h hf slot sel ok
          apply cnt.mono _ le_rfl
          rintro ρ ⟨π',h',hf',-,t',j',op',slot',sel',ok',eq⟩
          obtain ⟨fl,rfl⟩ := Place.mk.inj eq
          obtain ⟨l',b',body',elem,-⟩ := selection h' hf' slot' sel' ok'
          cases body.symm.trans body'
          rw [← liftFM_inj (zero π' h') (zero π h) fl]
          exact elem
        · exact AtMost.none (fun τ h => present ⟨τ,h⟩) _
      let parents := slotParents fs k
      let seeds := {τ : Place | ∃ p ∈ parents, τ ∈ group p}
      have counted : AtMost seeds (x.2.absT k) :=
        ((show AtMost (↑parents : Set Place) parents.card from ⟨parents,fun _ h => h,le_rfl⟩).biUnion
          (f := group) (fun p _ => cap p)).mono (fun _ h => h) (budget k)
      have per (τ : Place) (h : τ ∈ seeds) : AtMost (sourceOutputs w τ) (1 + rrfaE c.prog A L.rows) := by
        obtain ⟨p,hp,π,h,hf,-,t,j,op,slot,sel,ok,-⟩ := h
        obtain ⟨l,b,-,-,-,prod⟩ := selection h hf slot sel ok
        exact must_marked_outputs hS hT he choice rep ok.1 ok.2 prod
      apply (counted.biUnion per).mono
      · rintro σ ⟨π,h,hf,ex,τ,⟨k',t,j,op,eq,slot,sel⟩,ok,out⟩
        have atOcc := ex.trans pos.1
        have same := Expr.binder.inj (eq.symm.trans (atOcc.trans form))
        subst k'
        obtain ⟨v,hv,hop,fl⟩ := must_lift_slot w slot
        refine ⟨τ,⟨⟨liftFM w (outF π.frame k),op⟩,mem_slotParents.mpr ⟨_,hf,v,hv,?_⟩,
          π,h,hf,atOcc,t,j,op,slot,sel,ok,rfl⟩,out⟩
        rw [fl,hop]
      · simp [positiveReserve,form,cElem0]
    · apply AtMost.none
      rintro σ ⟨π,h,hf,ex,τ,⟨k,t,j,op,eq,-⟩,-⟩
      exact binder ⟨k,(ex.trans pos.1).symm.trans eq⟩
  have all := AtMost.list nodes outs (fun x => positiveReserve c.prog A L.rows x.2) nodeBound
  have budgets := congrArg (fun os => (os.map (positiveReserve c.prog A L.rows)).sum)
    (entryNodes_occs c.prog A L.rows (MfM c A L) I)
  apply all.mono _ (by simpa only [List.map_map,Function.comp_def,nodes] using budgets.le)
  rintro σ ⟨τ,⟨π,⟨inK,tag⟩,src⟩,ok,out⟩
  have hs : π ∈ s := Finset.mem_filter.mpr ⟨covers _ inK,inK,tag⟩
  have hi : π.frame.instance ∈ I π.frame.instance.definition := Finset.mem_filter.mpr ⟨instSM_self hs,tag⟩
  obtain root | sz := cover_must hS L.rows I (held π hs).1 (lpm_of_cwm (held π hs).2) hi
  · obtain ⟨d,D,ro,n,hd,hr,hn,Φ,hΦ,eq⟩ := mem_rootPlaces.mp root
    have align := occS_occWF c.prog A L.rows (MfM c A L) (SizeOf.sizeOf ro.2.1 + 1)
      (rootFrames (I d) ro.1) (c.prog.framesOf A L.rows d) false ro.2.2 ro.2.1 d
      (rootEnv c.prog A L.rows d) (rootEnv c.prog A L.rows d) [] false
    have fst : ((rootNodes (MfM c A L) (I d) (c.prog.framesOf A L.rows d) ro).zip
      (rootOccs c.prog A L.rows d ro)).map Prod.fst = _ := List.map_fst_zip align.length_eq.le
    obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp (fst.symm ▸ hn)
    refine ⟨pair,List.mem_flatMap.mpr ⟨(D,d),List.mem_zipIdx_iff_getElem?.mpr hd,
      List.mem_flatMap.mpr ⟨ro,hr,mem⟩⟩,π,hs,?_,congrArg Place.expr eq,τ,src,ok,out⟩
    rw [show liftFM w π.frame = Φ from congrArg Place.frame eq]; exact hΦ
  · obtain ⟨m,v,eq⟩ := sizeOfPlaces_expr sz
    obtain ⟨k,t,j,op,form,-⟩ := src
    cases form.symm.trans eq

def EntryPickSource (w : World) (π τ : Place) : Prop :=
  ∃ l, (π.expr.picksFrom? = some l ∨ π.expr = .unique l ∨ π.expr = .index l) ∧
    ElemFrom w ⟨π.frame,l⟩ (.pending τ.expr τ.frame)

theorem must_pick_outputs [policy : ReadPolicy c.prog] [ReadCoverage (c.accepting A L) policy]
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (choice : ClassChoice (c.accepting A L) ch)
    (rep : ∀ τ a, rec τ a → ARec.Rep (c.accepting A L) τ a) :
    let w := c.accepting A L
    FinLe (directOutputs .must w ch e.place rec Set.univ (EntryPickSource w))
      (3 * ((occs c.prog A L.rows).map (pickReserve c.prog A L.rows)).sum) := by
  intro w
  let safe (τ : Place) := Ids .must w ch e.place rec τ ∧ ¬ Canon w ch 0 τ τ
  have pending (π τ : Place) (src : EntryPickSource w π τ) : PendingSource w π τ := by
    obtain ⟨l,form,elem⟩ := src
    exact .pick form elem
  apply entry_pair_site_outputs hS hT he choice rep _ (fun π τ h m u eq => (pending π τ h).not_size (by simp [eq,Expr.IsSizeOf]))
    (fun o _ => cPick (o.kidW c.prog A L.rows) o.e * (1 + rrfaE c.prog A L.rows)) _
    (fun o => (min_le_left ..).trans (by simp [pickReserve]; omega))
  intro o mode S Φ pos frame good held con
  obtain ⟨Γ,ns,os,site,-,-,-,kids⟩ := entry_mixed_kids hS hT (pos false) frame good held (fun h => by cases h)
  let seeds := {τ : Place | EntryPickSource w ⟨Φ,o.e⟩ τ ∧ safe τ}
  have bound : AtMost seeds (cPick (o.kidW c.prog A L.rows) o.e) := by
    apply (pick_atMost kids).mono _ le_rfl
    rintro τ ⟨⟨l,form,item⟩,-⟩
    exact ⟨l,_,form,item,by cases τ; simp [Thunk.reads]⟩
  have per (τ : Place) (h : τ ∈ seeds) := must_marked_outputs hS hT he choice rep h.2.1 h.2.2
    ((pending _ _ h.1).producer (env_accepting hS).ranked (site.good (pending _ _ h.1).not_size))
  exact (bound.biUnion per).mono (fun σ ⟨τ,src,ok,out⟩ => ⟨τ,⟨src,ok⟩,out⟩) le_rfl

theorem must_paid_outputs [policy : ReadPolicy c.prog] [ReadCoverage (c.accepting A L) policy]
    (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (choice : ClassChoice (c.accepting A L) ch)
    (rep : ∀ τ a, rec τ a → ARec.Rep (c.accepting A L) τ a) :
    let w := c.accepting A L
    FinLe (directOutputs .must w ch e.place rec Set.univ (paidSource .must w))
      (((occs c.prog A L.rows).map (entryReserve .must c.prog A L.rows)).sum) := by
  intro w
  let u := c.widening A L
  let rel := EntryBinderSource w
  have binders : FinLe (directOutputs .must w ch e.place rec Set.univ rel)
      (2 * ((occs c.prog A L.rows).map (positiveReserve c.prog A L.rows)).sum) := by
    rw [two_mul]
    apply ((must_binder_pair hS hT he choice rep none).union
      (must_binder_pair hS hT he choice rep (some true))).mono
    rintro σ ⟨τ,⟨π,⟨k,-⟩,src⟩,ok,out⟩
    by_cases h : entryRowClass w u A π.frame.instance = none
    · exact Or.inr ⟨τ,⟨π,⟨k,fun bad => by cases h.symm.trans bad⟩,src⟩,ok,out⟩
    · exact Or.inl ⟨τ,⟨π,⟨k,h⟩,src⟩,ok,out⟩
  unfold entryReserve
  rw [List.sum_map_add,List.sum_map_add]
  have picks := must_pick_outputs hS hT he choice rep
  rw [← List.sum_map_mul_left] at picks binders
  apply ((must_member_unit_outputs hS hT he choice rep).union (picks.union binders)).mono
  rintro σ ⟨τ,⟨π,k,src | src | src | src⟩,ok,out⟩
  · exact Or.inl ⟨τ,⟨π,k,Or.inl src⟩,ok,out⟩
  · exact Or.inl ⟨τ,⟨π,k,Or.inr src⟩,ok,out⟩
  · cases src with
    | pick form elem => exact Or.inr (Or.inl ⟨τ,⟨_,k,_,form,elem⟩,ok,out⟩)
    | binder slot elem => exact Or.inr (Or.inr ⟨τ,⟨_,k,_,_,_,_,rfl,slot,Or.inr ⟨_,_,rfl,rfl,elem⟩⟩,ok,out⟩)
  · obtain ⟨j,n,op,form,slot⟩ := src
    exact Or.inr (Or.inr ⟨τ,⟨π,k,j,_,_,op,form,slot,Or.inl ⟨Nat.succ_ne_zero _,rfl⟩⟩,ok,out⟩)

end Lemma.Link.QueryTop
