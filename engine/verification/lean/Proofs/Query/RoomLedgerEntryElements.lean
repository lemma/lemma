module
public import Proofs.Query.RoomLedgerEntryKeys
public import Proofs.Query.RoomCountEntCount

/-! Recover the marked producer of an original pending element in the widening world. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.FrameHold Lemma.Ir.QueryDepthW
  Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Ir.BoundProof
  Lemma.Link.RoomCount Lemma.Link.RoomCount.CntS Lemma.Link.RoomCount.ThunkProv

/-- Both occurrence traversals carry the same expression, evidence, widening
environment and producer flag at every position. Their frame counts may differ. -/
theorem occurrence_producers (P : Program) (A : Annotations) (N : Nat) :
    ∀ k d W C xs ys pr F G e a,
      (occWF P A N true k d W C xs pr F e a).map (fun o => (o.e,o.a,o.W,o.prod)) =
      (occWF P A N false k d W C ys pr G e a).map (fun o => (o.e,o.a,o.W,o.prod)) := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro d W C xs ys pr F G e a
    simp only [occWF, List.map_cons, List.cons.injEq, true_and]
    split
    · simp only [List.map_append]
      rw [ih, ih]
    · simp only [List.map_flatMap]
      exact flatMap_congr' fun p _ => ih ..

theorem exists_of_mem_listUnion {α β : Type} [DecidableEq β] {ls : List α} {f : α → Finset β} {x : β}
    (mem : x ∈ listUnion ls f) : ∃ a ∈ ls, x ∈ f a := by
  induction ls with
  | nil => simp [listUnion] at mem
  | cons a ls ih =>
    rcases Finset.mem_union.mp mem with h | h
    · exact ⟨a,List.mem_cons_self,h⟩
    · obtain ⟨b,hb,hx⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,hx⟩

theorem marked_element_site {w : World} {A : Annotations} {L : Limits} {Φ : Frame} {x : Expr}
    (E : Demand.Env w A L) (V : ChWorld w A L) (F : FamWorld w A L) (rows : w.rowLimit ≤ L.rows)
    (req : ReqRowsIn w.ctx.req L.rows) (good : GoodP w A ⟨Φ,x⟩)
    (lp : HoldF (LP w A) Φ) (zero : ZeroCh w Φ) (legit : HoldF (LegitA w A) Φ) (elem : ElemSite w A x Φ) :
    ∃ p ∈ occs w.ctx.prog A L.rows, p.prod = true ∧ p.e = x ∧
      ∃ os, Site w A Φ os x p.a ∧ EnvOK w A p.W Φ os p.a True := by
  let sample : Finset Place := {⟨Φ,x⟩}
  let I := instS w A sample
  have defI := instS_defn (w := w) (A := A) sample
  have goodF := good.inv.2
  have marked := elemSite_mem_prodEntrySet (Fr := w.ctx.prog.framesOf A L.rows) E
    V (I := I) (instS_self (Finset.mem_singleton_self (⟨Φ,x⟩ : Place))) lp
    zero elem
  obtain ⟨⟨D,d⟩,hd,root⟩ := exists_of_mem_listUnion marked
  obtain ⟨ro,hr,node⟩ := exists_of_mem_listUnion root
  obtain ⟨⟨n,o⟩,node,hit⟩ := exists_of_mem_listUnion node
  change liftP ⟨Φ,x⟩ ∈ (if o.prod then n.2.2.2.2.image (fun Ψ => ⟨Ψ,n.1⟩) else ∅) at hit
  split at hit
  next prod =>
    obtain ⟨Ψ,hΨ,equal⟩ := Finset.mem_image.mp hit
    obtain ⟨fl,ex⟩ := Place.mk.inj equal
    change Ψ = liftF Φ at fl
    change n.1 = x at ex
    subst Ψ
    change (n,o) ∈ (rootNodes (gMemo w A) (I d) (w.ctx.prog.framesOf A L.rows d) ro).zip
      (rootOccsR w.ctx.prog A L.rows true (w.ctx.prog.framesOf A L.rows) d ro) at node
    have dd : w.ctx.prog.definitions[d]? = some D := List.mem_zipIdx_iff_getElem?.mp hd
    have hn := hN_of_reqRowsIn req
    have paired : List.Forall₂ (NodePos w A liftF)
        (rootNodes (gMemo w A) (I d) (w.ctx.prog.framesOf A L.rows d) ro)
        (rootOccsR w.ctx.prog A L.rows true (w.ctx.prog.framesOf A L.rows) d ro) :=
      CntS.rootNodes_pos F L.rows hn rows true (gMemo w A)
        liftOK_liftF (d := d) (D := D) dd (ro := ro) hr (I := I d) (defI d) _ _
    have pos : NodePos w A liftF n o := forall₂_mem_zip paired (n,o) node
    obtain ⟨defn,Γ,ns,os,occ,ty,wide,-⟩ := pos.2.2 _ hΨ Φ rfl goodF legit (goodP_instTyW good)
    let sig := fun p : Occ => (p.e,p.a,p.W,p.prod)
    have mem := List.mem_map_of_mem (f := sig) (List.of_mem_zip node).2
    rw [show (rootOccsR w.ctx.prog A L.rows true (w.ctx.prog.framesOf A L.rows) d ro).map sig =
        (rootOccs w.ctx.prog A L.rows d ro).map sig from occurrence_producers ..] at mem
    obtain ⟨p,hp,equal⟩ := List.mem_map.mp mem
    obtain ⟨ep,ap,wp,pp⟩ := (show p.e = o.e ∧ p.a = o.a ∧ p.W = o.W ∧ p.prod = o.prod by
      simpa only [sig,Prod.mk.injEq] using equal)
    have ox : o.e = x := pos.1.symm.trans ex
    refine ⟨p, mem_occW dd (List.mem_map_of_mem hr) hp, pp.trans prod, ep.trans ox, os, ?_, ?_⟩
    · rw [ap, ← ox]
      exact ⟨⟨Γ,ns,defn ▸ occ,ty⟩,goodF,legit⟩
    · rw [wp,ap]; exact wide _
  next => simp at hit

theorem widening_marked_element {c : Ctx} {A : Annotations} {L : Limits} {Φ : Frame} {x : Expr}
    (setup : Setup c A L) (good : GoodP (c.widening A L) A ⟨Φ,x⟩)
    (held : HoldF (CW (c.widening A L) A) Φ) (elem : ElemSite (c.widening A L) A x Φ) :
    ∃ p ∈ occs c.prog A L.rows, p.prod = true ∧ p.e = x ∧
      ∃ os, Site (c.widening A L) A Φ os x p.a ∧ EnvOK (c.widening A L) A p.W Φ os p.a True := by
  have lp := lp_of_cw held
  exact marked_element_site (env_widening setup) (chWorld_widening setup) (famW_widening setup) le_rfl
    setup.intake.2.2 good lp (zeroCh_of_legit (changes_widening setup) good.inv.2 (legit_of_lp lp))
    (legitA_of_cw held) elem

theorem PendingSource.not_size {w : World} {π τ : Place} (src : PendingSource w π τ) :
    ¬ π.expr.IsSizeOf := by
  cases src with
  | binder => simp [Expr.IsSizeOf]
  | @pick Φ e l τ form _ =>
    rcases form with h | h | h
    · cases e <;> simp_all [Expr.IsSizeOf,Expr.picksFrom?]
    · simp [h,Expr.IsSizeOf]
    · simp [h,Expr.IsSizeOf]

theorem PendingSource.producer {w : World} {A : Annotations} {π τ : Place}
    (rank : RankedWorld w A) (good : GoodP w A π) (src : PendingSource w π τ) :
    ElemSite w A τ.expr τ.frame := by
  cases src with
  | binder hk item => exact elem_site rank (rank.element good hk).1 item
  | pick form item => exact elem_site rank (rank.operand good (Or.inr form)).1 item

noncomputable def pendingWeight (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat) (o : Occ) (Φ : Frame) : Nat :=
  (cElem0 (slotRead o Φ) o.e + cPick (o.kidW P A N) o.e) * (1 + rrfaE P A N)

theorem pending_site_outputs {c : Ctx} {A : Annotations} {L : Limits} [policy : ReadPolicy c.prog] [ReadCoverage (c.widening A L) policy]
    {o : Occ} {Φ : Frame}
    {safe : Place → Prop} (setup : Setup c A L) (pos : PosOK (c.widening A L) A o Φ)
    (good : GoodF (c.widening A L) A Φ) (legit : HoldF (LegitA (c.widening A L) A) Φ)
    (frames : ∀ τ, safe τ → GoodP (c.widening A L) A τ ∧ HoldF (CW (c.widening A L) A) τ.frame) :
    AtMost (directAt (c.widening A L) safe ⟨Φ,o.e⟩ (PendingSource (c.widening A L)))
      (pendingWeight c.prog A L.rows o (liftF Φ)) := by
  let w := c.widening A L
  let F := famW_widening setup
  let E := env_widening setup
  by_cases present : ∃ τ, PendingSource w ⟨Φ,o.e⟩ τ
  · obtain ⟨τ,exampleSrc⟩ := present
    obtain ⟨d,Γ,ns,os,atOcc,typed,wide,-⟩ := pos
    have site : Site w A Φ os o.e o.a := ⟨⟨Γ,ns,d ▸ atOcc,typed⟩,good,legit⟩
    have ng (l fb) : o.e ≠ .given l fb := by
      intro form
      rw [form] at exampleSrc
      cases exampleSrc with | pick f _ => simp [Expr.picksFrom?] at f
    have kids := routeKids F L.rows (hN_of_reqRowsIn setup.intake.2.2)
      site ng (wide _) (conc := false) (fun h => by cases h)
    let seeds := {τ : Place | PendingSource w ⟨Φ,o.e⟩ τ ∧ safe τ}
    have bound : AtMost seeds (cElem0 (slotRead o (liftF Φ)) o.e + cPick (o.kidW c.prog A L.rows) o.e) := by
      apply ((elem0_atMost (routeBinder F site (wide _))).union (pick_atMost kids)).mono _ le_rfl
      rintro ρ ⟨src,-⟩
      generalize form : o.e = x at src
      cases src with
      | pick list item => exact Or.inr ⟨_,_,form ▸ list,item, by cases ρ; simp [Thunk.reads]⟩
      | binder hk item => exact Or.inl ⟨_,_,_,_,_,rfl,hk,item,by cases ρ; simp [Thunk.reads]⟩
    apply (bound.biUnion (f := sourceOutputs w) (n := 1 + rrfaE c.prog A L.rows) ?_).mono
    · exact fun σ ⟨τ,src,h,out⟩ => ⟨τ,⟨src,h⟩,out⟩
    · exact le_rfl
    · rintro ⟨Θ,y⟩ ⟨src,h⟩
      obtain ⟨hg,held⟩ := frames _ h
      obtain ⟨p,hp,mark,eq,ops,prodSite,env⟩ := widening_marked_element setup hg held
        (src.producer E.ranked (site.good exampleSrc.not_size))
      subst y
      exact sourceOutputs_marked (w := w) (policy := policy) F E rfl setup.intake.2.2 hp mark prodSite env
  · apply AtMost.none
    rintro σ ⟨τ,h,-⟩
    exact present ⟨τ,h⟩

theorem widening_pending_outputs {c : Ctx} {A : Annotations} {L : Limits} [policy : ReadPolicy c.prog] [ReadCoverage (c.widening A L) policy]
    {es : List Entry}
    {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}
    (setup : Setup c A L) (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (choice : ClassChoice (c.widening A L) ch) (rep : ∀ τ a, rec τ a → ARec.Rep (c.widening A L) τ a) :
    FinLe (directOutputs .query (c.widening A L) ch e.place rec Set.univ (PendingSource (c.widening A L)))
      (((occs c.prog A L.rows).map (pendingReserve c.prog A L.rows)).sum) := by
  refine widening_occurrence_outputs setup total entry choice rep _ ?_
    (pendingWeight c.prog A L.rows) _ ?_ ?_
  · intro π τ src m u eq
    exact src.not_size (by rw [eq]; trivial)
  · intro o fs card marked slots
    rw [← List.sum_toFinset _ fs.nodup_toList, Finset.toList_toFinset]
    change (∑ Φ ∈ fs, (cElem0 (slotRead o Φ) o.e + cPick (o.kidW c.prog A L.rows) o.e) * _) ≤ _
    simp only [pendingReserve, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_const, smul_eq_mul]
    apply Nat.mul_le_mul_right
    apply Nat.add_le_add _ (Nat.mul_le_mul_right _ card)
    cases hx : o.e <;> simp [cElem0,slotRead,← Finset.sum_filter]
    exact slots _
  · intro o Ψ pos good legit
    exact pending_site_outputs setup pos good legit (fun τ h => ids_cw_widening setup total entry choice rep h.1)

end Lemma.Link.QueryTop
