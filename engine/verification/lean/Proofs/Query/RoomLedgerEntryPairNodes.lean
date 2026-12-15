module
public import Proofs.Query.RoomLedgerEntryRowPairs

/-! Positional frame counts for any two classes of original makers. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir.OutcomeChain Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.BoundProof Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.MustSplit
  Lemma.Link.QueryWorld


noncomputable def entryPairInst (w u : World) (A : Annotations) (s : Finset Place)
    (omitClass : Option Bool) (d : Nat) :=
  (instSM w u A s d).filter fun j => entryRowClass w u A j ≠ omitClass

theorem entryPair_nodes {c : Ctx} {A : Annotations} {L : Limits} {ch : Key → Key}
    {π₀ : Place} {rec : Place → ARec → Prop} {s : Finset Place}
    (hS : Setup c A L) (choice : ClassChoice (c.accepting A L) ch)
    (hs : ∀ π ∈ s, GoodP (c.accepting A L) A π ∧ HoldF (CWM (c.accepting A L) (c.widening A L) A) π.frame)
    (inside : ∀ π ∈ s, π ∈ KCanon .must (c.accepting A L) ch π₀ rec)
    (omitClass : Option Bool) :
    let I := entryPairInst (c.accepting A L) (c.widening A L) A s omitClass
    ∀ d D, c.prog.definitions[d]? = some D → ∀ ro ∈ D.rootsOf A d,
      ∀ n ∈ rootNodes (MfM c A L) (I d) (c.prog.framesOf A L.rows d) ro, NodeFits (MfM c A L) n := by
  intro I
  let w := c.accepting A L
  let u := c.widening A L
  let R (d : Nat) := (rowsSM w u A s d).filter fun j => entryRowClass w u A j ≠ omitClass
  have sub {d i} (h : i ∈ I d) : i ∈ instSM w u A s d := (Finset.mem_filter.mp h).1
  have defn : ∀ d i, i ∈ I d → i.definition = d := fun d i hi => instSM_defn s d i (sub hi)
  have held := fun π h => (hs π h).2
  have maker {d j} (hj : j ∈ I d) (hm : ∃ Φ, AppMadeLM w u A j Φ) :
      ∃ Φ n args, j = appInstW Φ d n args ∧ SrcM c A L Φ ∧
        (⟨liftFM w Φ,.apply d n args⟩ : Place) ∈ rootPlaces c.prog A L.rows (MfM c A L) I := by
    have inPair : hm.choose.instance ∈ I hm.choose.instance.definition :=
      Finset.mem_filter.mpr ⟨instSM_maker (sub hj) hm,entryRowClass_maker hm ▸ (Finset.mem_filter.mp hj).2⟩
    obtain ⟨f,n,args,eq,src,mem⟩ := maker_rootPlacesM hS L.rows I hm.choose_spec inPair
    have atDef := defn d j hj
    rw [eq] at atDef
    change f = d at atDef
    exact atDef ▸ ⟨_,n,args,eq,src,mem⟩
  have args (d l : Nat) : ∑ i ∈ I d, aLenM c A L i l ≤
      appSumG c.prog A L.rows (MfM c A L) (MtM c A L) I d l := by
    apply args_leG hS.planned.haccepted.hshaped (g := gMkM c A L d)
    intro i hi hne
    obtain root | ⟨_,_,_,_,row,-⟩ | hm := madeLM_cases (instSM_cwm held (sub hi)).1
    · exact (hne (root ▸ rfl)).elim
    · exact (hne (row ▸ rfl)).elim
    obtain ⟨Φ,n,args,eq,src,place⟩ := maker hi hm
    obtain ⟨p,D,ro,ν,hd,hr,hn,Ψ,hΨ,same⟩ := mem_rootPlaces.mp place
    obtain ⟨frame,expr⟩ := Place.mk.inj same
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨k',hk'⟩ := List.mem_iff_getElem?.mp hn
    refine ⟨p,k,k',_,D,ro,ν,n,args,hd,hk,hk',expr.symm,frame ▸ hΨ,?_,?_⟩
    · rw [eq]
      simp only [aLenM,aLenG,Instance.argument,appInstW,Instance.arguments,List.find?_map,argT]
      cases ha : args.find? (fun x => decide (x.1 = l)) with
      | none => simp [ha]
      | some v => simp [ha,lenThunkG,w]
    · rw [gMkM_lift hS src]; exact eq
  have typed := fun d i (h : i ∈ I d) => instSM_instTyW (w' := u) (fun π hπ => (hs π hπ).1) d i (sub h)
  have within := within_must hS I defn typed
  have totals := totG_must hS I defn
    (fun _ _ hD _ _ hT => instSM_supp hS held hD hT _ fun _ hi => sub hi) args within
  have hn := totals_hnG totals
  have hacc := hS.planned.haccepted
  have key : ∀ m d D, c.prog.definitions[d]? = some D →
      c.prog.definitions.length ≤ c.prog.dnum A d + m →
      (I d).card ≤ c.prog.framesOf A L.rows d := by
    intro m
    induction m with
    | zero =>
      intro d D hD hlen
      have := (List.getElem?_eq_some_iff.mp hD).1
      have := c.prog.dnum_lt_length hacc.hscope this
      omega
    | succ m ih =>
      intro d D hD hlen
      have hc : ∀ (q : Nat) (D' : Definition), c.prog.definitions[q]? = some D' →
          c.prog.dnum A d + 1 ≤ c.prog.dnum A q →
          (I q).card ≤ c.prog.framesOf A L.rows q :=
        fun q D' hD' hq => ih q D' hD' (by omega)
      apply card_instances_le_gen hacc.hscope (.mk c.prog.root [] []) d (R d) (gMkM c A L d)
        (entryRowPair_card hS choice held inside omitClass d)
      · intro j hj
        by_cases hm : ∃ Φ, AppMadeLM w u A j Φ
        · obtain ⟨Φ,n,args,eq,src,place⟩ := maker hj hm
          exact Or.inr (Or.inl ⟨_,n,args,place,(gMkM_lift hS src ..) ▸ eq⟩)
        by_cases root : j = .mk c.prog.root [] []
        · exact Or.inl ⟨root,(defn d j hj).symm.trans (congrArg Instance.definition root)⟩
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨sub hj,hm,root⟩,(Finset.mem_filter.mp hj).2⟩))
      intro p D' hD' ro hro ν hν hap
      have hpd : c.prog.dnum A d + 1 ≤ c.prog.dnum A p := by
        obtain ⟨o, ho, h1⟩ := rootNodes_occ (MfM c A L) (I p)
          (c.prog.framesOf A L.rows p) ro ν hν
        have hr : ro.2 ∈ D'.roots A p := List.mem_map_of_mem hro
        cases hf : ν.1 with
        | apply f n args =>
          have hfd : f = d := by simpa [isApplyOf, projN, hf] using hap
          have := apply_lt hacc.hscope hD' hr 0 ho (f := f) (n := n) (args := args) (h1.trans hf)
          subst hfd
          omega
        | _ => simp [isApplyOf, projN, hf] at hap
      exact hn (c.prog.dnum A d + 1) hc p D' hD' hpd ro hro ν hν
  have hI : ∀ (d : Nat) (D : Definition), c.prog.definitions[d]? = some D →
      (I d).card ≤ c.prog.framesOf A L.rows d := fun d D hD =>
    key c.prog.definitions.length d D hD
      (by have := (List.getElem?_eq_some_iff.mp hD).1; omega)
  intro d D hd ro hr n hnode
  refine ⟨hn 0 (fun q D' hq _ => hI q D' hq) d D hd (Nat.zero_le _) ro hr n hnode,fun Φ hΦ => ?_⟩
  rw [← lenOf_listOfO]
  exact (mfM_len hS _).trans ((Nat.add_le_add_right (within d D hd ro hr n hnode Φ hΦ) 1).trans (by simp [len]))

end Lemma.Link.QueryTop
