module
public import Proofs.Query.RoomLedgerEntryBinders
public import Proofs.Room.Q39Occs

/-! Joint catalogue of the positive binder selections at each planner position. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW
  Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Ir.BoundProof
  Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.ThunkProv Lemma.Link.QueryWorld

theorem liftF_outF (Φ : Frame) (k : Nat) : liftF (outF Φ k) = outF (liftF Φ) k := by
  cases Φ
  simp [liftF,outF,outside,Frame.instance,Frame.owner,Frame.bound,List.map_drop]

/-- At a positive binder the operand of the enclosing operator selects the thunk.
Its distinct places are bounded once in the original outside frame. -/
theorem positive_operand {w : World} {A : Annotations} {L : Limits} {o : Occ} {Φ : Frame}
    {k j : Nat} {op : Expr} {τ : Place} (F : FamWorld w A L) (pos : PosOK w A o Φ)
    (form : o.e = .binder k) (held : HoldF (CW w A) Φ)
    (slot : Φ.bound[k]? = some ((.pending τ.expr τ.frame,j+1),op)) :
    ∃ l b, op.bodyOp? = some (l,b) ∧ τ ∈ ElemPl w ⟨outF Φ k,l⟩ ∧
      AtMost (ElemPl w ⟨outF Φ k,l⟩) (o.W.ops.getD k Cnt.zero).el := by
  obtain ⟨d,Γ,ns,os,occ,-,wide,-⟩ := pos
  obtain ⟨l,b,body,⟨bad,-⟩ | ⟨q,-,-,v,ts,value,list,index⟩⟩ := (legitA_of_cw held).binds k _ slot
  · exact (Nat.succ_ne_zero _ bad).elim
  · have rank := occ.ranked F.hyp.setup.planned.haccepted.hranked
    rw [form] at rank
    refine ⟨l,b,body,.list value list (List.mem_of_getElem? index),
      ((wide o.a).ops k _ _ op l b slot body ?_).el⟩
    intro r hr
    have := Ranked.binder_inv rank hr
    unfold NotAboveP
    omega

/-- All positive siblings of a positional binder share a catalogue indexed by
their lifted outside frame and operator. Each index has one original operand. -/
theorem positive_node_sources {c : Ctx} {A : Annotations} {L : Limits} {o : Occ} {fs : Finset Frame}
    {K : Set Place} {k : Nat} (setup : Setup c A L) (form : o.e = .binder k)
    (budget : ParentBudget fs o.W o.abs) (pos : PosInv (c.widening A L) A liftF fs o)
    (held : ∀ π ∈ K, GoodP (c.widening A L) A π ∧ HoldF (CW (c.widening A L) A) π.frame) :
    AtMost {τ : Place | ∃ Φ, liftF Φ ∈ fs ∧ (⟨Φ,o.e⟩ : Place) ∈ K ∧
      ∃ j op, Φ.bound[k]? = some ((.pending τ.expr τ.frame,j+1),op)} (o.absT k) := by
  let w := c.widening A L
  let group (p : Place) := {τ : Place | ∃ Φ, liftF Φ ∈ fs ∧ (⟨Φ,o.e⟩ : Place) ∈ K ∧
    ∃ j op, Φ.bound[k]? = some ((.pending τ.expr τ.frame,j+1),op) ∧
      (⟨liftF (outF Φ k),op⟩ : Place) = p}
  have src (Φ : Frame) (h : (⟨Φ,o.e⟩ : Place) ∈ K) : LiftSrc w (outF Φ k) := by
    obtain ⟨i,bs,ow⟩ := Φ
    obtain ⟨g,f⟩ := held _ h
    have lg := OutcomeSib.holdF_outside (legit_of_lp (lp_of_cw f)) k
    exact ⟨lg,zeroCh_of_legit (changes_widening setup) (OutcomeSib.goodF_outside g.inv.2 k) lg⟩
  have operands (Φ : Frame) {τ : Place} {j op} (hf : liftF Φ ∈ fs) (hg : (⟨Φ,o.e⟩ : Place) ∈ K)
      (slot : Φ.bound[k]? = some ((.pending τ.expr τ.frame,j+1),op)) :=
    let g := held _ hg
    positive_operand (famW_widening setup) (pos _ hf Φ rfl g.1.inv.2 (legitA_of_cw g.2) (goodP_instTyW g.1))
      form g.2 slot
  have per (p : Place) : AtMost (group p) (o.W.ops.getD k Cnt.zero).el := by
    by_cases nonempty : ∃ τ, τ ∈ group p
    · obtain ⟨τ,Φ,hf,hg,j,op,slot,rfl⟩ := nonempty
      obtain ⟨l,b,body,-,cap⟩ := operands Φ hf hg slot
      apply cap.mono _ le_rfl
      rintro ρ ⟨Ψ,hf',hg',n,op',slot',eq⟩
      obtain ⟨fl,rfl⟩ := Place.mk.inj eq
      obtain ⟨l',b',body',elem,-⟩ := operands Ψ hf' hg' slot'
      cases body.symm.trans body'
      rw [← liftF_inj (src Ψ hg').1 (src Φ hg).1 (src Ψ hg').2 (src Φ hg).2 fl]
      exact elem
    · exact AtMost.none (fun τ h => nonempty ⟨τ,h⟩) _
  let parents := slotParents fs k
  have cover : AtMost (↑parents : Set Place) parents.card := ⟨parents,fun _ h => h,le_rfl⟩
  apply (cover.biUnion (f := group) (fun p _ => per p)).mono _ (budget k)
  rintro τ ⟨Φ,hf,hg,j,op,slot⟩
  refine ⟨⟨liftF (outF Φ k),op⟩,mem_slotParents.mpr
    ⟨liftF Φ,hf,liftB ((.pending τ.expr τ.frame,j+1),op),?_,?_⟩,Φ,hf,hg,j,op,slot,rfl⟩
  · cases Φ
    exact (List.getElem?_map ..).trans (congrArg (Option.map liftB) slot)
  · rw [liftF_outF]; rfl

/-- The nodes and occurrence budgets stay paired by position, even when two
members have equal occurrence values. -/
noncomputable def entryNodes (P : Program) (A : Annotations) (N : Nat) (M : Memo)
    (I : Nat → Finset Instance) : List (EntNode × Occ) :=
  P.definitions.zipIdx.flatMap fun q => (q.1.rootsOf A q.2).flatMap fun ro =>
    (rootNodes M (I q.2) (P.framesOf A N q.2) ro).zip (rootOccs P A N q.2 ro)

theorem entryNodes_occs (P : Program) (A : Annotations) (N : Nat) (M : Memo) (I : Nat → Finset Instance) :
    (entryNodes P A N M I).map Prod.snd = occs P A N := by
  unfold entryNodes occs occW
  rw [RoomQ.zipIdx_flatMap_range P.definitions (fun D d => (D.rootsOf A d).flatMap fun ro =>
    (rootNodes M (I d) (P.framesOf A N d) ro).zip (rootOccs P A N d ro))]
  simp only [List.map_flatMap]
  apply flatMap_congr'
  intro d hd
  cases eq : P.definitions[d]? with
  | none => simp [occD,eq]
  | some D =>
    simp only [Option.elim_some,occD,eq,Definition.roots,List.flatMap_map,List.map_flatMap]
    apply flatMap_congr'
    intro ro hr
    exact List.map_snd_zip (occS_occWF P A N M _ _ _ _ _ _ _ _ _ _ _).length_eq.ge

/-- Deduplicate positive selections in each enclosing operand before charging
the outputs of its original marked children. -/
theorem widening_positive_outputs {c : Ctx} {A : Annotations} {L : Limits} [policy : ReadPolicy c.prog] [ReadCoverage (c.widening A L) policy]
    {es : List Entry}
    {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}
    (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (choice : ClassChoice (c.widening A L) ch) (rep : ∀ τ a, rec τ a → ARec.Rep (c.widening A L) τ a) :
    FinLe (directOutputs .query (c.widening A L) ch e.place rec Set.univ PositiveSource)
      (((occs c.prog A L.rows).map (positiveReserve c.prog A L.rows)).sum) := by
  let w := c.widening A L
  let K := KCanon .query w ch e.place rec
  obtain ⟨cover,covers,-⟩ := canon_widening_exact setup total entry choice rep
  let s := cover.filter (fun π => π ∈ K)
  have ins : ∀ π ∈ s, π ∈ K := fun _ h => (Finset.mem_filter.mp h).2
  let I := instS w A s
  let nodes := entryNodes c.prog A L.rows (gMemo w A) I
  let outs (n : EntNode × Occ) := {σ : Place | ∃ π ∈ K, liftF π.frame ∈ n.1.2.2.2.2 ∧ π.expr = n.1.1 ∧
    ∃ τ, PositiveSource π τ ∧ Ids .query w ch e.place rec τ ∧ σ ∈ sourceOutputs w τ}
  have holds := fun π (h : π ∈ K) => ids_cw_widening setup total entry choice rep h.1
  have nodeBound (n : EntNode × Occ) (hn : n ∈ nodes) : AtMost (outs n) (positiveReserve c.prog A L.rows n.2) := by
    obtain ⟨⟨D,d⟩,hd,root⟩ := List.mem_flatMap.mp hn
    obtain ⟨ro,hr,hnode⟩ := List.mem_flatMap.mp root
    have dd := List.mem_zipIdx_iff_getElem?.mp hd
    have parents := (close_frame_budgets_joint setup total entry choice rep ins dd hr hnode).2.2.2
    have pos := forall₂_mem_zip (CntS.rootNodes_pos (famW_widening setup) L.rows
      (hN_of_reqRowsIn setup.intake.2.2) le_rfl false (gMemo w A) liftOK_liftF dd hr
      (instS_defn (w := w) (A := A) s d) (c.prog.framesOf A L.rows d) (c.prog.framesOf A L.rows d)) n hnode
    by_cases binder : ∃ k, n.2.e = .binder k
    · obtain ⟨k,form⟩ := binder
      let seeds := {τ : Place | ∃ Φ, liftF Φ ∈ n.1.2.2.2.2 ∧ (⟨Φ,n.2.e⟩ : Place) ∈ K ∧
        ∃ j op, Φ.bound[k]? = some ((.pending τ.expr τ.frame,j+1),op)}
      have raw : AtMost seeds (n.2.absT k) := positive_node_sources setup form parents pos.2.2 holds
      let goodSeed := {τ : Place | τ ∈ seeds ∧ Ids .query w ch e.place rec τ}
      have bound : AtMost goodSeed (n.2.absT k) := raw.mono (fun _ h => h.1) le_rfl
      have per (τ : Place) (h : τ ∈ goodSeed) : AtMost (sourceOutputs w τ) (1 + rrfaE c.prog A L.rows) := by
        obtain ⟨⟨Φ,-,inK,j,op,slot⟩,id⟩ := h
        have origin := (kind_of_cw (env_widening setup).ranked (holds _ inK).2).binds k _ slot
          (Nat.succ_ne_zero _) _ _ rfl
        obtain ⟨hg,hf⟩ := ids_cw_widening setup total entry choice rep id
        obtain ⟨p,hp,mark,same,os,site,env⟩ := widening_marked_element setup hg hf origin
        cases τ with | mk Θ y =>
          change p.e = y at same
          subst y
          exact sourceOutputs_marked (w := w) (policy := policy) (famW_widening setup) (env_widening setup) rfl setup.intake.2.2 hp mark site env
      apply (bound.biUnion per).mono
      · rintro σ ⟨⟨Φ,y⟩,inK,hf,ex,τ,⟨k',j,op,eq,slot⟩,id,out⟩
        have atOcc : y = n.2.e := ex.trans pos.1
        obtain rfl := Expr.binder.inj (eq.symm.trans (atOcc.trans form))
        exact ⟨τ,⟨⟨Φ,hf,atOcc ▸ inK,j,op,slot⟩,id⟩,out⟩
      · simp [positiveReserve,form,cElem0]
    · apply AtMost.none
      rintro σ ⟨π,-,-,ex,τ,⟨k,-,-,form,-⟩,-⟩
      exact binder ⟨k,(ex.trans pos.1).symm.trans form⟩
  have all := AtMost.list nodes outs (fun n => positiveReserve c.prog A L.rows n.2) nodeBound
  have budgets := congrArg (fun os => (os.map (positiveReserve c.prog A L.rows)).sum)
    (entryNodes_occs c.prog A L.rows (gMemo w A) I)
  apply all.mono _ (by simpa only [List.map_map,Function.comp_def,nodes] using budgets.le)
  rintro σ ⟨τ,⟨π,⟨inK,-⟩,src⟩,id,out⟩
  have hs : π ∈ s := Finset.mem_filter.mpr ⟨covers _ inK,inK⟩
  obtain root | sz := (lift_widening setup total entry choice rep s ins).2.2.2 π hs
  · obtain ⟨d,D,ro,n,hd,hr,hn,Φ,hΦ,eq⟩ := mem_rootPlaces.mp root
    have align := occS_occWF c.prog A L.rows (gMemo w A) (SizeOf.sizeOf ro.2.1 + 1)
      (rootFrames (I d) ro.1) (c.prog.framesOf A L.rows d) false ro.2.2 ro.2.1 d
      (rootEnv c.prog A L.rows d) (rootEnv c.prog A L.rows d) [] false
    have fst : ((rootNodes (gMemo w A) (I d) (c.prog.framesOf A L.rows d) ro).zip
      (rootOccs c.prog A L.rows d ro)).map Prod.fst = _ := List.map_fst_zip align.length_eq.le
    obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp (fst.symm ▸ hn)
    refine ⟨pair,List.mem_flatMap.mpr ⟨(D,d),List.mem_zipIdx_iff_getElem?.mpr hd,
      List.mem_flatMap.mpr ⟨ro,hr,mem⟩⟩,π,inK,?_,congrArg Place.expr eq,τ,src,id.1,out⟩
    rw [show liftF π.frame = Φ from congrArg Place.frame eq]; exact hΦ
  · obtain ⟨m,u,sz⟩ := sizeOfPlaces_expr sz
    obtain ⟨k,j,op,form,-⟩ := src
    cases form.symm.trans sz

theorem widening_paid_outputs {c : Ctx} {A : Annotations} {L : Limits} [policy : ReadPolicy c.prog] [ReadCoverage (c.widening A L) policy]
    {es : List Entry}
    {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}
    (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (choice : ClassChoice (c.widening A L) ch) (rep : ∀ τ a, rec τ a → ARec.Rep (c.widening A L) τ a) :
    FinLe (directOutputs .query (c.widening A L) ch e.place rec Set.univ (paidSource .query (c.widening A L)))
      (((occs c.prog A L.rows).map (entryReserve .query c.prog A L.rows)).sum) := by
  unfold entryReserve
  rw [List.sum_map_add, List.sum_map_add, List.sum_map_add]
  apply ((widening_direct_outputs setup total entry choice rep).union
    (((widening_key_outputs setup total entry choice rep).union
      (widening_pending_outputs setup total entry choice rep)).union
        (widening_positive_outputs setup total entry choice rep))).mono
  rintro σ ⟨τ,⟨π,k,src | src | src | src⟩,ok,out⟩
  · exact Or.inl ⟨τ,⟨π,k,src⟩,ok,out⟩
  · exact Or.inr (Or.inl (Or.inl ⟨τ,⟨π,k,src⟩,ok,out⟩))
  · exact Or.inr (Or.inl (Or.inr ⟨τ,⟨π,k,src⟩,ok,out⟩))
  · exact Or.inr (Or.inr ⟨τ,⟨π,k,src⟩,ok,out⟩)

/-- Every original raw source of this run belongs to a proved occurrence
catalogue. Each endpoint can still use any individual finished table. -/
theorem widening_source_paid {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    {e : Entry} {T : List Key} {records : Place → ARec → Prop}
    (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (run : QRun c A L e T) (rep : ∀ τ a, records τ a → ARec.Rep (c.widening A L) τ a) :
    let w := c.widening A L
    let ch := firstMet w T
    ∀ τ, (Ens .query w ch e.place τ ∨ ∃ ρ, Ens .query w ch e.place ρ ∧ Canon w ch 0 ρ τ) →
      ¬ Canon w ch 0 τ τ → ¬ SupWalk w τ →
      τ ∈ directSources .query w ch e.place records Set.univ (paidSource .query w) := by
  intro w ch τ raw nc ns
  by_contra outside
  apply outside
  have residual : τ ∉ directSources .query w (firstMet w T) e.place records Set.univ
      (fun π τ => DirectSource w π τ ∨ KeySource w π τ ∨ PendingSource w π τ) := by
    rintro ⟨π,k,h | h | h⟩
    · exact outside ⟨π,k,.inl h⟩
    · exact outside ⟨π,k,.inr (.inl h)⟩
    · exact outside ⟨π,k,.inr (.inr (.inl h))⟩
  obtain ⟨π,k,src,-⟩ := widening_residual_binder setup total entry run rep raw nc ns residual
  exact ⟨π,⟨k,trivial⟩,.inr (.inr (.inr src))⟩

theorem widening_source_budget {c : Ctx} {A : Annotations} {L : Limits} [policy : ReadPolicy c.prog]
    {es : List Entry}
    {e : Entry} {T : List Key} {records : Place → ARec → Prop}
    (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (run : QRun c A L e T) (rep : ∀ τ a, records τ a → ARec.Rep (c.widening A L) τ a) :
    let w := c.widening A L
    letI : ReadPolicy w.ctx.prog := policy
    EntrySourceBudget .query w A L.rows (firstMet w T) e.place records Set.univ :=
  EntrySourceBudget.of_paid (policy := policy) (widening_source_paid setup total entry run rep)

end Lemma.Link.QueryTop
