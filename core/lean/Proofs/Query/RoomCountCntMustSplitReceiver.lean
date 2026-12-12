module
public import Proofs.Query.RoomCountCntMustSplitMc

/-! The mixed expression bound at the lexical occurrence charged by a must run. -/

@[expose] public section

namespace Lemma.Link.RoomCount.MustSplit

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
  Lemma.Link.QueryTop Lemma.Link.QueryWorld Lemma.Link.RoomQ CntS

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

/-- Both the name and row tables at a root have the full member budget. Arguments
start at their application site with those same tables. -/
theorem root_budget (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    {i : Instance} {ow : Option Nat} (good : GoodF (c.accepting A L) A (.mk i [] ow))
    (ty : InstTyW c.prog A i) (frame : ForceFrame c A L es (.mk i [] ow)) (X : Ann) :
    BudgetEnv c A L es (rootEnv c.prog A L.rows i.definition) (.mk i [] ow) [] X True := by
  have full (j l D m) := fun gi jt hs hm hd field =>
    mixed_mc (j := j) (l := l) (D := D) (m := m) hS hT gi jt hs hm hd field (Nat.sub_le (L.rows+1) _)
  refine ⟨rfl, fun k t pos op l b hk => by simp [Frame.bound] at hk, ?_, ?_, ?_, ?_⟩
  · intro l D m hd hm _
    exact full i l D m (goodF_instance good) ty frame.selected.instance' frame.made.instance' hd hm
  · intro j l D m gi jt hs made hd hm _
    exact full j l D m gi jt hs made hd hm
  · intro j l D m _ gi jt hs made hd hm _
    exact full j l D m gi jt hs made hd hm
  · intro _ l x Ψ bound le
    exact mixed_argument hS hT (R := X.rank) (fun j p D m gi jt hs made hd hm _ =>
      full j p D m gi jt hs made hd hm) frame.selected.instance' frame.made.instance' bound le

/-- At one syntactic occurrence every original preimage has the same scope.
Its binders use the budgets pushed on the path from this root. -/
def ReceiverSite (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) (mode : Bool)
    (S : Finset Frame) (o : Occ) : Prop :=
  ∃ Γ ns os ops ow, OccR c.prog A o.d Γ ns os ops ow o.e o.a ∧ FramesTyWM c A L S Γ ns ∧
    ∀ Φ, liftFM (c.accepting A L) Φ ∈ S → GoodF (c.accepting A L) A Φ →
      ForceFrame c A L es Φ → Φ.instance.definition = o.d ∧ Φ.operators = ops ∧ Φ.owner = ow ∧
      ((mode = true → Concrete Φ) → ∀ X, BudgetEnv c A L es (if mode then o.C else o.W) Φ os X True)

/-- Pair the planner and run traversals. At each body, peel the lifted frame
and push the operand count of that very occurrence on its original parent. -/
theorem receiverSites (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (mode : Bool) {d : Nat} {D : Definition} (hd : c.prog.definitions[d]? = some D)
    {ro : Option Nat × Expr × Ann} (hro : ro ∈ D.rootsOf A d) {I : Finset Instance}
    (defn : ∀ i ∈ I, i.definition = d) (typed : ∀ i ∈ I, InstTyW c.prog A i) (fs : Nat) :
    ∀ x ∈ (rootNodes (MfM c A L) I fs ro).zip (rootOccs c.prog A L.rows d ro),
      x.1.1 = x.2.e ∧ ReceiverSite c A L es mode x.1.2.2.2.2 x.2 := by
  classical
  let w := c.accepting A L
  let J := ReceiverSite c A L es mode
  have lift := liftOK_liftFM w
  have hroot : J (rootFrames I ro.1)
      ⟨d,rootEnv c.prog A L.rows d,rootEnv c.prog A L.rows d,ro.2.1,ro.2.2,
        c.prog.framesOf A L.rows d,[],false⟩ := by
    refine ⟨⟨d,[]⟩,[],[],[],ro.1,?_,?_,?_⟩
    · rcases mem_rootsOf.mp hro with ⟨m,hm,rfl⟩ | ⟨t,ht,r,hr,rfl⟩
      · exact OccR.member hd hm
      · exact OccR.size hd ht hr
    · intro Φ hf Ψ _ eq
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
      cases lift.nil eq
      have base := TS.frameW_of (typed i hi) ro.1
      rw [defn i hi] at base
      exact base
    · intro Φ hf gf held
      obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hf
      cases lift.nil eq.symm
      exact ⟨defn i hi,rfl,rfl,fun _ X => by
        simpa only [ite_self, ← defn i hi] using root_budget hS hT gf (typed i hi) held X⟩
  have all := occS_invariant (P := c.prog) (A := A) (N := L.rows) (M := MfM c A L) false J
    (fun {S d W C e a f xs pr p pa f' xs' pr'} h pair ordinary => by
      obtain ⟨Γ,ns,os,ops,ow,occ,ty,frames⟩ := h
      refine ⟨Γ,ns,os,ops,ow,?_,ty,frames⟩
      by_cases given : e.IsGiven
      · cases e <;> simp only [Expr.IsGiven] at given
        case given => exact OccR.fallback occ pair
      · apply OccR.part occ pair _ given
        rcases ordinary with h | h
        · exact h
        · cases body : e.bodyOp? with
          | none => rfl
          | some lb =>
            have len := (occ.ranked hS.planned.haccepted.hranked).length_eq
            rw [Expr.parts_of_bodyOp body] at len
            obtain ⟨al,ab,parts⟩ := two_parts len
            exact (h ⟨al,ab,parts⟩).elim)
    (fun h hb ha => by
      obtain ⟨Γ,ns,os,ops,ow,occ,ty,frames⟩ := h
      exact ⟨Γ,ns,os,ops,ow,OccR.operand occ hb ha,ty,frames⟩)
    (fun {S d W C e a f xs pr l b al ab f' xs' pr'} h hb ha => by
      obtain ⟨Γ,ns,os,ops,ow,occ,ty,frames⟩ := h
      obtain ⟨_,_,el,T,ht,bt,ranked⟩ := (occ.ranked hS.planned.haccepted.hranked).body_inv hb ha
      refine ⟨Γ.push (.elem el),0::ns,(al.rank,al.layer)::os,e::ops,ow,
        OccR.body occ hb ha ht bt ranked,body_framesTyWM hS occ.toOcc hb ha ht ty,?_⟩
      intro Φ hf good held
      obtain ⟨parent,hp,j,t,eq⟩ := mem_bodyFrames hf
      obtain ⟨i,bs,owner,pos,rfl,orig⟩ := lift.cons eq
      let Ψ := Frame.mk i bs owner
      have gf := goodF_cons good
      have tail : ForceFrame c A L es Ψ := ⟨CntS.holdF_tail held.selected,CntS.holdF_tail held.made⟩
      obtain ⟨atDef,atOps,atOwner,budget⟩ := frames Ψ (orig ▸ hp) gf tail
      refine ⟨atDef,congrArg (e :: ·) atOps,atOwner,?_⟩
      intro con X
      have cc : mode = true → Concrete Ψ := fun cm => (concrete_tail (con cm)).2
      have site : Site w A Ψ os l al (SelectedBind w es) :=
        ⟨⟨Γ,ns,by rw [atDef,atOps,atOwner]; exact OccR.operand occ hb ha,
          ty parent hp Ψ ⟨lpm_of_cwm tail.made,gf⟩ orig⟩,gf,tail.selected⟩
      have child := mixed_structB hS hT _ mode (Nat.lt_succ_self _) site tail.made
        (notAbove_refl _) (budget cc al) (Or.inl trivial) cc
      have push := (budget cc X).push hb (r₀ := (al.rank,al.layer)) (fun _ => child) t pos
      cases mode <;> exact push)
    (sizeOf ro.2.1 + 1) (rootFrames I ro.1) fs false ro.2.2 ro.2.1 d
    (rootEnv c.prog A L.rows d) (rootEnv c.prog A L.rows d) [] false (c.prog.framesOf A L.rows d) hroot
  intro x hx
  have atPos := forall₂_mem_zip all x hx
  exact ⟨atPos.1,atPos.2.2⟩

/-- The projections of one must table fit their charged occurrences. The original
frame selects the concrete or abstract operand count before lifting. -/
theorem projectionCounts_of_run {e : Entry} {Tf : List Key} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) (run : MRun c A L e Tf) :
    MustProjectionCounts c A L (MDcT hS hT he Tf) := by
  classical
  unfold MustProjectionCounts
  intro w u family d D hd ro hro x hx p l ds ty hp sb S
  let s := MDcT hS hT he Tf
  have reached := mdc_frames hS hT he run
  have typed := instSM_instTyW (w' := u) fun π (mem : π ∈ s) => (reached π mem).1
  have fit (mode : Bool) (π : Place) (atπ : π ∈ S) (con : mode = true → Concrete π.frame) :
      QueryMust.nd w π ≤ (kidCnt c.prog A L.rows mode (if mode then x.2.C else x.2.W)
        x.2.e x.2.a 0).v := by
    obtain ⟨eq,Γ,ns,os,ops,ow,occ,scope,frames⟩ :=
      receiverSites hS hT mode hd hro (instSMb_defn (w := w) (w' := u) (A := A) family s d)
        (fun i hi => typed d i (instSMb_sub hi)) _ x hx
    obtain ⟨familyMem,expr,frameMem⟩ := Finset.mem_filter.mp atπ
    have mem := (Finset.mem_filter.mp familyMem).1
    obtain ⟨good,made⟩ := reached π mem
    have held : ForceFrame c A L es π.frame := ⟨mdc_selected_binds hS hT he run mem,made⟩
    obtain ⟨atDef,atOps,atOwner,budget⟩ := frames π.frame frameMem good.inv.2 held
    rw [hp] at occ
    have pr := expr.trans (eq.trans hp)
    obtain ⟨a,pa⟩ := one_part (occ.ranked hS.planned.haccepted.hranked).length_eq
    have part : (p,a) ∈ (Expr.project p l ds ty).parts.zip x.2.a.parts := by simp [Expr.parts,pa]
    have site : Site w A π.frame os p a (SelectedBind w es) :=
      ⟨⟨Γ,ns,by rw [atDef,atOps,atOwner]; exact OccR.part occ part rfl id,
        scope _ frameMem π.frame ⟨lpm_of_cwm made,good.inv.2⟩ rfl⟩,good.inv.2,held.selected⟩
    have receiver := mixed_structB hS hT _ mode (Nat.lt_succ_self _) site made
      (notAbove_refl _) (budget con a) (Or.inl trivial) con
    apply nd_of_operand pr
    simpa [kidCnt,hp,Expr.parts,pa] using receiver.accepting.v
  exact ⟨mdc_nonconcrete hS hT he run family hd hro x hx,
    fun π hπ hc => fit true π hπ (fun _ => hc),fun π hπ _ => fit false π hπ (fun h => by cases h)⟩

end Lemma.Link.RoomCount.MustSplit
