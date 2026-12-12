module
public import Proofs.Query.RoomLedgerRegionObjects

/-! Follow object edges starting at the frame or at the materialized record.
Each argument or binder has its own producer, including on an intern hit. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Classical Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren
  Lemma.Ir.FrameHold Lemma.Ir.BoundProof Lemma.Ir.OutcomeChain
  Lemma.Link.RoomCount Lemma.Link.QueryWorld Lemma.Link.RoomLedger
  Lemma.Link.RoomCount.CntS Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
  Lemma.Ir.QueryDepthW.Family

variable {w : World} {A : Annotations} {L : Limits} {B : Key} {dd : Nat}
  {r : Key → Option ReqVal} {π : Place} {i : Instance} {x y : SObj}

inductive FramePart (w : World) (A : Annotations) (r : Key → Option ReqVal) (B : Key) :
    SObj → Prop where
  | frame {π : Place} : RegionalPlace w A r B π → FramePart w A r B (.frame π.frame)
  | pend {π : Place} : RegionalPlace w A r B π → FramePart w A r B (.thunk (.pending π.expr π.frame))
  | inst {i : Instance} : RegionalInstance w A r B i → FramePart w A r B (.inst i)
  | key {i : Instance} : RegionalInstance w A r B i → FramePart w A r B (.key i.path)
  | val {i : Instance} : RegionalInstance w A r B i → FramePart w A r B (.val (.inst i))
  | ready {i : Instance} : RegionalInstance w A r B i → FramePart w A r B (.thunk (.ready (.inst i)))

theorem RegionalPlace.elem (D : RegionData w A L r B dd) (p : RegionalPlace w A r B π)
    {t} (ht : ElemFrom w π t) : FramePart w A r B (.thunk t) := by
  have E := D.env
  have cw := FrameHold.hold_elem (worldCheck_cw E E.openKey) E.ranked ht p.good p.frame
  have kc := Ren.hold_elem (worldCheck_kc E D.req) E.ranked ht p.good p.path
  have own := (elemFrom_ren (E.wlaws (show OneClass w B B dd from ⟨D.root,D.root,rfl,Iff.rfl⟩))
    ht (p.own D.root)).1
  cases t with
  | pending e Φ =>
    have hg := (E.ranked.elem p.good ht).1
    exact .pend (π := ⟨Φ,e⟩) ⟨hg,FrameHold.pending_frame cw,Ren.pending_frame kc,
        (oI_path _ (oF_instance _ ((oT_pending ..).mp own))).elim id id⟩
  | ready v =>
    obtain ⟨i,rfl,good⟩ := regional_ready E D.world.fam D.noZero D.root p.good (p.own D.root) ht
    cases cw with | ready cf =>
        exact .ready ⟨good,cf.inst_inv,(kc.value_of_eq rfl).inst_inv,
          (oI_path _ ((oV_inst ..).mp ((oT_ready ..).mp own))).elim id id⟩

theorem RegionalInstance.arg (D : RegionData w A L r B dd) {d p args}
    (j : RegionalInstance w A r B (.mk d p args)) {a} (mem : a ∈ args) :
    FramePart w A r B (.thunk a.2) := by
  obtain ⟨good,cw,kc,pre⟩ := j
  have root := RoomCount.rootAt_of_prefix D.root.shape pre
  have own := region_frame (kc_region kc.sizeFrame) root
  change oF (Below (p.take B.length) (p.take B.length)) _ at own
  change B <+: p at pre
  rw [← List.prefix_iff_eq_take.mp pre] at own
  have ot := ((oI_mk ..).mp (oF_instance _ own)).2 a mem
  cases good with | mk rows argsGood =>
    cases cw with | mk held argsHeld =>
      cases kc with | mk check argsCheck =>
        cases argsGood a mem with
        | @mk d l e Φ hg =>
          exact .pend (π := ⟨Φ,e⟩) ⟨hg,FrameHold.pending_frame (argsHeld _ mem),
            Ren.pending_frame (argsCheck _ mem),
            (oI_path _ (oF_instance _ ((oT_pending ..).mp ot))).elim id id⟩

theorem RegionalPlace.unbind (D : RegionData w A L r B dd) {t j op bs ow e}
    (p : RegionalPlace w A r B ⟨.mk i (((t,j),op)::bs) ow,e⟩) :
    FramePart w A r B (.thunk t) ∧ FramePart w A r B (.frame (.mk i bs ow)) := by
  have tail := holdF_tailO p.frame
  have path : FramesSitedProof.HoldF (KC w A r) (.mk i bs ow) :=
    .mk p.path.instance' (fun b hb => p.path.bound b (List.mem_cons_of_mem _ hb))
      (fun b hb => p.path.binds b (List.mem_cons_of_mem _ hb))
  have bind : LPBind w A (.mk i bs ow) op t j := p.frame.binds 0 ((t,j),op) rfl
  obtain ⟨l,b,hb,leg⟩ := bind.2.1
  rcases leg with ⟨rfl,rfl,_⟩ | ⟨k,rfl,_,v,ts,out,ls,get⟩
  · have zero {bs' : List ((Lemma.Ir.Thunk × Nat) × Expr)} {t' : Lemma.Ir.Thunk}
        (h : GoodB w A i bs' ow 0 t' 0 op) : GoodP w A ⟨outside i bs' ow 0,l⟩ := by
      cases h with
      | zero eq hg =>
        rw [hb] at eq
        cases eq
        exact hg
      | pos _ ne => exact (ne rfl).elim
    have hg := p.good.inv.2
    cases hg with | mk hi bound =>
      have site : RegionalPlace w A r B ⟨.mk i bs ow,l⟩ := ⟨zero (bound 0 _ _ _ rfl),tail,path,p.below⟩
      exact ⟨.pend site,.frame site⟩
  · obtain ⟨l',b',eq,good⟩ := bind.2.2.resolve_left (Nat.succ_ne_zero k)
    rw [hb] at eq
    cases eq
    have site : RegionalPlace w A r B ⟨.mk i bs ow,l⟩ := ⟨good,tail,path,p.below⟩
    exact ⟨site.elem D (.list out ls (List.mem_of_getElem? get)),.frame site⟩

theorem FramePart.child (D : RegionData w A L r B dd) (h : FramePart w A r B x)
    (hy : y ∈ SObj.kids x) : FramePart w A r B y := by
  cases h with
  | key => cases hy
  | val h => exact (List.mem_singleton.mp hy).symm ▸ FramePart.inst h
  | ready h => exact (List.mem_singleton.mp hy).symm ▸ FramePart.val h
  | pend h => exact (List.mem_singleton.mp hy).symm ▸ FramePart.frame h
  | @inst i h =>
    cases i with | mk d p args =>
      simp only [SObj.kids,List.mem_cons,List.mem_map] at hy
      rcases hy with rfl | ⟨a,mem,rfl⟩
      · exact .key h
      · exact h.arg D mem
  | @frame π h =>
    obtain ⟨⟨i,bs,ow⟩,e⟩ := π
    cases bs with
    | nil =>
      simp only [SObj.kids,List.mem_singleton] at hy
      subst y
      exact .inst h.inst
    | cons b bs =>
      obtain ⟨⟨t,j⟩,op⟩ := b
      obtain ⟨head,tail⟩ := h.unbind D
      simp only [SObj.kids,List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact .inst h.inst
      · exact head
      · exact tail

theorem FramePart.sub (D : RegionData w A L r B dd) (h : FramePart w A r B x)
    (sub : SubStar x y) : FramePart w A r B y := by
  induction sub with
  | refl => exact h
  | tail _ edge ih => exact ih.child D edge

theorem RegionalPlace.outInst (D : RegionData w A L r B dd) (p : RegionalPlace w A r B π)
    (out : MayOut w π (.val (.inst i))) : RegionalInstance w A r B i := by
  have E := D.env
  have own := (mayOut_ren (E.wlaws (show OneClass w B B dd from ⟨D.root,D.root,rfl,Iff.rfl⟩))
    out (p.own D.root)).1
  exact ⟨RKR.goodI_of (E.ranked.out p.good out _ rfl),
    HoldV.inst_inv (FrameHold.hold_mayOut (worldCheck_cw E E.openKey) E.ranked out p.good p.frame),
    FramesSitedProof.HoldV.inst_inv (Ren.hold_mayOut (worldCheck_kc E D.req) E.ranked out p.good p.path),
    (oI_path _ ((oV_inst ..).mp ((oO_val _).mp own))).elim id id⟩

theorem RegionalPlace.noOther (D : RegionData w A L r B dd) (p : RegionalPlace w A r B π)
    {v : Value} (out : MayOut w π (.val v)) (nr : ¬ v.Rigid) (nl : ¬ v.IsListLike)
    (ni : ∀ j, v ≠ .inst j) : False := by
  have good := p.good
  by_cases size : π.expr.IsSizeOf
  · obtain ⟨m,u,he⟩ := RKA.sizeOf_of size
    obtain ⟨Φ,e⟩ := π
    simp only at he
    subst e
    exact nr (QuerySimGiven.mayOut_sizeOf_scalar out _ rfl)
  obtain ⟨d,Γ,ns,a,T,_,place,ty,_⟩ := good_typed D.env.hyp good size
  have typed := TS.mayOut_ok D.env.hyp out v rfl nr d Γ ns a place T ty
  cases typed with
  | scalar h => exact nr (TS.ofElem_rigid _ _ h)
  | list | keyed | keyedList => exact nl ⟨_,rfl⟩
  | inst | row => exact ni _ rfl

/-- Only plain parts store a list value. A single stores no renamed object,
and a top record stores the family instead. -/
def ListPart (w : World) (A : Annotations) (r : Key → Option ReqVal) (B : Key) (x : SObj) : Prop :=
  ∃ π v, RegionalPlace w A r B π ∧ ¬ MayBePresent w π ∧ MayOut w π (.val v) ∧
    v.IsListLike ∧ x = .val v

/-- The stored reads are own reads. For a stored family use the
production chain from the finished slot to put it under the same root.
Both keep the frame and request checks along their own reads. -/
theorem regional_record_frame (D : RegionData w A L r B dd) (p : RegionalPlace w A r B π)
    {a : ARec} (rep : ARec.Rep w π a) (source : InverseSource w π a)
    {ρ} (mem : ρ ∈ a.families ∨ ρ ∈ a.reads) : RegionalPlace w A r B ρ := by
  have E := D.env
  have laws := E.wlaws (show OneClass w B B dd from ⟨D.root,D.root,rfl,Iff.rfl⟩)
  have own : oP (Below B B) ρ := by
    rcases mem with hf | hr
    · exact (famReach_ren laws (source.reach E.hyp p.good ρ hf) (p.own D.root)).1
    · exact (mayReadOwn_ren laws (rep.readsOwn ρ hr) (p.own D.root)).1
  obtain ⟨good,frame⟩ := rep_hold (worldCheck_cw E E.openKey) E.ranked p.good p.frame rep ρ
    (List.mem_append.mpr mem.symm)
  refine ⟨good,frame,?_,(oI_path _ (oF_instance _ own)).elim id id⟩
  have checks : ∀ {σ}, Relation.ReflTransGen (MayReadOwn w) π σ →
      GoodP w A σ ∧ FramesSitedProof.HoldF (KC w A r) σ.frame := by
    intro σ chain
    induction chain with
    | refl => exact ⟨p.good,p.path⟩
    | tail _ step ih =>
      have read := Record.mayReadOwn_mayRead step
      exact ⟨(E.ranked.read ih.1 read).1,demands_hold E (worldCheck_kc E D.req) ih.1 ih.2 (.read read)⟩
  apply And.right (checks (σ := ρ) ?_)
  exact mem.elim (rep.familiesRead ρ) (fun h => .single (rep.readsOwn ρ h))

theorem regional_record (D : RegionData w A L r B dd) (p : RegionalPlace w A r B π)
    {a : ARec} (rep : ARec.Rep w π a) (source : InverseSource w π a)
    (mem : x ∈ recObjs a) : FramePart w A r B x ∨ ListPart w A r B x := by
  unfold recObjs at mem
  simp only [List.mem_append,List.mem_map] at mem
  rcases mem with (part | ⟨t,ht,rfl⟩) | ⟨ρ,hρ,rfl⟩
  · have parts (q : AParts) (hq : x ∈ QueryWorld.AParts.objs q) (eq : a.rep.parts = q)
        (lists : ∀ v ∈ q.lists, ¬ MayBePresent w π ∧ MayOut w π (.val v)) :
        FramePart w A r B x ∨ ListPart w A r B x := by
      unfold QueryWorld.AParts.objs at hq
      simp only [List.mem_append,List.mem_map] at hq
      rcases hq with (⟨v,hv,rfl⟩ | ⟨j,hj,rfl⟩) | ⟨v,hv,rfl⟩
      · exact .inr ⟨π,v,p,(lists v hv).1,(lists v hv).2,rep.listsLike v (eq ▸ hv),rfl⟩
      · exact .inl (.val (p.outInst D ((rep.insts j).mpr (eq ▸ hj))))
      · obtain ⟨nr,nl,ni⟩ := rep.otherKind v (eq ▸ hv)
        exact (p.noOther D ((rep.other v nr nl ni).mpr (eq ▸ hv)) nr nl ni).elim
    cases h : a.rep with
    | single => rw [h] at part; cases part
    | top q =>
      rw [h] at part
      refine parts q part (by rw [h]; rfl) ?_
      intro v hv
      rw [rep.topLists q h] at hv
      cases hv
    | plain f q =>
      rw [h] at part
      refine parts q part (by rw [h]; rfl) ?_
      intro v hv
      have like := rep.listsLike v (by rw [h]; exact hv)
      refine ⟨?_,(rep.lists v like).mpr (by rw [h]; exact hv)⟩
      intro present
      obtain ⟨q',eq⟩ := rep.top.mpr present
      rw [h] at eq
      cases eq
  · exact .inl (p.elem D ((rep.elems t).mpr (.inl ht)))
  · exact .inl (.frame (regional_record_frame D p rep source hρ))

end Lemma.Link.QueryTop
