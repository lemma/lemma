module

public import Proofs.QueryOutcomeFrameHold
public import Proofs.QueryFamilyRows
public import Proofs.QueryCutWorld

/-! **What a check of frames needs of a world with late reads to be kept** (`Late.Hold.WorldCheck`):
`FrameHold.hold_mayOut`, `hold_elem` and `hold_mayRead`, for the relations of `Late.World`, where the
table of the round before must satisfy the check. A world with no late read (`Ir.World.whole`) is such
a world with an empty table. -/

@[expose] public section

namespace Lemma.Ir.Late.Hold

open Classical
open QueryDepthW QueryDepthW.QueryTwo QueryDepthW.Family FrameHold ListKeysProof

variable {w : World} {A : Annotations}

/-! ## The reads of an element taken from a list -/

theorem head_read {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some (.pending e Ψ :: ts))
    (ho : MayOut w ⟨Ψ, e⟩ o) (hn : ¬ w.CutAt Φ l) : MayRead' w ⟨Φ, .first l⟩ ⟨Ψ, e⟩ :=
  .step (.head hl hv (.pending (single_eq _ _)) hn) (fun r _ x h => single_valid ho r x h)
    (by simp)

theorem tail_read {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
    (hlt : ts.getLast? = some (.pending e Ψ)) (ho : MayOut w ⟨Ψ, e⟩ o) (hn : ¬ w.CutAt Φ l) :
    MayRead' w ⟨Φ, .last l⟩ ⟨Ψ, e⟩ :=
  .step (.tail hl hv hlt (.pending (single_eq _ _)) hn)
    (fun r _ x h => single_valid ho r x h) (by simp)

theorem found_read {Φ : Frame} {l cond e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {k : Nat}
    {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
    (hk : ts[k]? = some (.pending e Ψ))
    (hf : ∀ k' t', k' < k → ts[k']? = some t' →
      MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
    (hc : MayOut w ⟨Φ.extend (.find l cond) (.pending e Ψ) (k + 1), cond⟩ (.val (.bool true)))
    (hch : ¬ w.Changes ⟨Φ, l⟩) (ho : MayOut w ⟨Ψ, e⟩ o) : MayRead' w ⟨Φ, .find l cond⟩ ⟨Ψ, e⟩ :=
  .step (.found hl hv hk hf hc (.pending (single_eq _ _)) hch)
    (fun r _ x h => single_valid ho r x h) (by simp)

theorem fallback_read {Φ : Frame} {l : Nat} {e : Expr} {o : Outcome}
    (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none) (ho : MayOut w ⟨Φ, e⟩ o) :
    MayRead' w ⟨Φ, .given l (some e)⟩ ⟨Φ, e⟩ :=
  .step (.step (.givenFallback hb hr (single_eq _ _)) (not_element fun _ h => by cases h)
    (no_body rfl)) (fun r _ x h => single_valid ho r x h) (by simp)

/-! ## The check -/

/-- What a check `C` needs of the world for every outcome, element and read of a good place to keep
it: `C.inst` holds at the root, at the instance that an application at a good place makes, at the rows
that the request gives and at those that a request may yet give; `C.bind` holds of the elements of a
list that may not change, at a good operator, and of the list itself when it may still change; and the table holds only what
satisfies `C`. -/
structure WorldCheck (w : World) (A : Annotations) (C : Check) : Prop where
  root : C.inst (.mk w.ctx.prog.root [] [])
  app : ∀ {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}, GoodP w A ⟨Φ, .apply f n args⟩ →
    HoldF C Φ → C.inst (.mk f (Φ.instance.path ++ [.application n] ++
      Φ.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 Φ)))
  row : ∀ {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl} {dd n : Nat},
    GoodP w A ⟨Φ, .given l fb⟩ → HoldF C Φ →
    w.ctx.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) → Φ.instance.argument l = none →
    w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows n) →
    ∀ j < n, C.inst (w.ctx.prog.rowInstance Φ.instance l dd (j + 1))
  sup : ∀ {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl} {dd : Nat}, HoldF C Φ →
    Φ.instance.argument l = none →
    w.ctx.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) → w.Unsettled Φ l m.ty →
    C.inst (.mk dd rowPath [])
  list : ∀ {Φ : Frame} {op l b : Expr} {v : Value} {ts : List Thunk} {j : Nat} {t : Thunk},
    GoodP w A ⟨Φ, op⟩ → op.bodyOp? = some (l, b) → HoldF C Φ → ¬ w.Changes ⟨Φ, l⟩ →
    MayOut w ⟨Φ, l⟩ (.val v) → v.asList? = some ts → ts[j]? = some t → C.bind Φ op t (j + 1)
  pend : ∀ {Φ : Frame} {op l b : Expr}, GoodP w A ⟨Φ, op⟩ → op.bodyOp? = some (l, b) →
    MayBePresent w ⟨Φ, l⟩ → HoldF C Φ → C.bind Φ op (.pending l Φ) 0
  out : ∀ {ρ : Place} {o : Outcome}, w.out ρ o → HoldO C o
  elem : ∀ {ρ : Place} {t : Thunk}, w.elem ρ t → HoldT C t

theorem supplied_hold {C : Check} (H : WorldCheck w A C) {Φ : Frame} {l : Nat} {D : Definition}
    {m : MemberDecl} {o : Outcome} (hF : HoldF C Φ) (hb : Φ.instance.argument l = none)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    {e : Expr} (hg : GoodP w A ⟨Φ, e⟩)
    (hs : w.Unsettled Φ l m.ty) (h : Supplied w Φ l m.ty o) : HoldO C o := by
  cases h with
  | shape => exact HoldO.raise _ _ _
  | rows hT =>
    refine HoldV.list fun t ht => ?_
    simp only [List.mem_singleton] at ht
    subst ht
    rw [hg.1.possibleRow]
    exact HoldT.ready (HoldV.inst (HoldI.mk (H.sup hF hb hD hm hT hs) (by simp)))

theorem elem_good (hR : RankedWorld w A) {κ : Place} {t : Thunk} (hκ : GoodP w A κ)
    (ht : ElemFrom w κ t) : ∀ r ∈ t.reads, GoodP w A r := by
  intro r hr
  cases t with
  | ready => simp [Thunk.reads] at hr
  | pending e Ψ =>
    simp only [Thunk.reads, List.mem_singleton] at hr
    subst hr
    exact (hR.elem hκ ht).1

variable {C : Check}

mutual

theorem hold_aStep (H : WorldCheck w A C) (hR : Late.RankedWorld w A) {M : Memo} {π : Place}
    {rs : List Place} {o : Outcome} (h : AStep w M π rs o) :
    GoodP w A π → HoldF C π.frame → (∀ r ∈ rs, GoodP w A r) →
    (∀ l b v ts, π.expr.bodyOp? = some (l, b) → (⟨π.frame, l⟩ : Place) ∈ rs →
      ¬ w.Changes ⟨π.frame, l⟩ → M ⟨π.frame, l⟩ = some (.val v) → v.asList? = some ts →
        ∀ (j : Nat) (t : Thunk), ts[j]? = some t → C.bind π.frame π.expr t (j + 1)) →
    (∀ r ∈ rs, HoldF C r.frame → ∀ o', M r = some o' → HoldO C o') →
    HoldO C o ∧ ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | @AStep.step _ M π rs o hs hel hch _ => fun hg hF _ hB hM =>
    step_hold H.root
      (fun f n args he => by
        obtain ⟨Φ, e⟩ := π
        simp only at he
        subst he
        cases hs
        exact H.app hg hF)
      (fun l fb D m dd n he hD hm hT hb hr j hj => by
        obtain ⟨Φ, e⟩ := π
        simp only at he
        subst he
        exact H.row hg hF hD hm hT hb hr j hj)
      (fun l b v ts hbo hm hv j t ht => by
        simp only [restrict] at hm
        split at hm
        · rename_i hmem
          exact hB l b v ts hbo hmem (hch l b hbo) hm hv j t ht
        · cases hm)
      (sound_restrict hM) hF (hs.congr (eqOn_restrict M rs))
  | .supplied hb hD hm hs ho => fun hg hF _ _ _ => ⟨supplied_hold H hF hb hD hm hg hs ho, by simp⟩
  | .openReads _ _ _ _ _ _ hu _ => fun _ _ hgr _ _ => ⟨HoldO.raise _ _ _, hold_unit H hR hu hgr⟩
  | .member hj _ _ hM' _ => fun _ hF hgr _ hM => by
    have hJ := HoldV.inst_inv (hold_mayOut H hR hj (hgr _ (by simp)) hF)
    refine ⟨hM _ (by simp) (hJ.frame _) _ hM', ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hF
    · exact hJ.frame _
  | @AStep.head _ M Φ l v t ts rt o hl hv hFo _ => fun _ hF hgr _ hM => by
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hgr _ (by simp)) hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (by simp))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hf.2 r hr
  | @AStep.tail _ M Φ l v t ts rt o hl hv ht hFo _ => fun _ hF hgr _ hM => by
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hgr _ (by simp)) hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (List.mem_of_getLast? ht))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hf.2 r hr
  | @AStep.found _ M Φ l cond v ts k t rt o hl hv ht _ _ hFo hchl => fun hg hF hgr _ hM => by
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hgr _ (by simp)) hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_append_right _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (List.mem_of_getElem? ht))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact elementPlaces_hold hF (fun t' ht' => hv' t' (List.mem_of_mem_take ht'))
          (fun j t' ht' => H.list hg rfl hF hchl hl hv (Lemma.Ir.AbsStep.take_get_some ht')) cond r hr
    · exact hf.2 r hr
  | .keys _ hl hv hK ho _ => fun _ hF hgr _ _ => by
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hgr _ (by simp)) hF) hv
    have hk := hold_keys H hR hK hv' (fun r hr => hgr r (List.mem_cons_of_mem _ hr))
    refine ⟨strict_sit ho hk.1 (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hk.2 r hr
termination_by structural h

theorem hold_keys (H : WorldCheck w A C) (hR : Late.RankedWorld w A) {ts : List Thunk}
    {rs : List Place} {os : List Outcome} (h : KeysW w ts rs os) :
    (∀ t ∈ ts, HoldT C t) → (∀ r ∈ rs, GoodP w A r) →
    (∀ o ∈ os, HoldO C o) ∧ ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | .nil => fun _ _ => ⟨by simp, by simp⟩
  | @KeysW.cons _ t rest j ps rr oks os hf hp hl hk hr => fun ht hgr => by
    have hT := ht t (by simp)
    have hJ := HoldV.inst_inv (hold_force H hR hf hT (fun r h => hgr r (by simp [h])))
    have hps := keyPlaces_sit hJ hp
    have hrest := hold_keys H hR hr (fun t' h => ht t' (by simp [h]))
      (fun r h => hgr r (by simp [h]))
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact HoldV.inst hJ
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨n, hn, hxn⟩ := List.getElem_of_mem hx
        have hn' : n < ps.length := by omega
        have hpn : ps[n]? = some ps[n] := List.getElem?_eq_getElem hn'
        have hxn' : oks[n]? = some x := by rw [List.getElem?_eq_getElem hn, hxn]
        exact hold_mayOut H hR (hk n _ x hpn hxn')
          (hgr _ (by simp [List.getElem_mem hn'])) (hps _ (List.getElem_mem hn'))
      · exact hrest.1 x hx
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact reads_at hT r hr
        · exact hps r hr
      · exact hrest.2 r hr
  | @KeysW.none _ t rest o rr os hf hn hr => fun ht hgr => by
    have hT := ht t (by simp)
    have hrest := hold_keys H hR hr (fun t' h => ht t' (by simp [h]))
      (fun r h => hgr r (by simp [h]))
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact HoldO.noValue hn
      · exact hrest.1 x hx
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact reads_at hT r hr
      · exact hrest.2 r hr
termination_by structural h

theorem hold_force (H : WorldCheck w A C) (hR : Late.RankedWorld w A) {t : Thunk} {o : Outcome}
    (h : ForceOut w t o) : HoldT C t → (∀ r ∈ t.reads, GoodP w A r) → HoldO C o :=
  match h with
  | .ready => fun ht _ => by
    cases ht with
    | ready hv => exact hv
  | .pending hm => fun ht hg =>
    hold_mayOut H hR hm (hg _ (by simp [Thunk.reads])) (pending_frame ht)
termination_by structural h

theorem hold_pick (H : WorldCheck w A C) (hR : Late.RankedWorld w A) {t : Thunk} {o : Outcome}
    (h : PickOut w t o) : HoldT C t → (∀ r ∈ t.reads, GoodP w A r) → HoldO C o :=
  match h with
  | .ready => fun ht _ => by
    cases ht with
    | ready hv => exact hv
  | .pending _ hm => fun ht hg =>
    hold_mayOut H hR hm (hg _ (by simp [Thunk.reads])) (pending_frame ht)
  | .late _ h => fun _ _ => H.out h
termination_by structural h

theorem hold_aInst (H : WorldCheck w A C) (hR : Late.RankedWorld w A) {p : Key} {i : Instance}
    {rs : List Place} (h : AInstanceAt w p i rs) :
    (∀ r ∈ rs, GoodP w A r) → HoldI C i ∧ ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | .root => fun _ => ⟨HoldI.mk H.root (by simp), by simp⟩
  | .app hi _ hm _ => fun hgr => by
    have ih := hold_aInst H hR hi (fun r h => hgr r (by simp [h]))
    have hJ := HoldV.inst_inv (hold_mayOut H hR hm (hgr _ (by simp)) (ih.1.frameOf _))
    refine ⟨hJ, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.frameOf _
  | .row hi _ _ _ ht hf _ => fun hgr => by
    have ih := hold_aInst H hR hi (fun r h => hgr r (by simp [h]))
    have hT := hold_elem H hR ht (hgr _ (by simp)) (ih.1.frame _)
    have hJ := HoldV.inst_inv (hold_force H hR hf hT (fun r h => hgr r (by simp [h])))
    refine ⟨hJ, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact ih.2 r hr
      · simp only [List.mem_singleton] at hr
        subst hr
        exact ih.1.frame _
    · exact reads_at hT r hr
termination_by structural h

theorem hold_unit (H : WorldCheck w A C) (hR : Late.RankedWorld w A) {f : Key × Nat × Nat × Int}
    {rs : List Place} (h : UnitReads w f rs) :
    (∀ r ∈ rs, GoodP w A r) → ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | .size _ hi => fun hgr => by
    have ih := hold_aInst H hR hi (fun r h => hgr r (by simp [h]))
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.sizeFrame
  | .list _ _ hi _ _ _ => fun hgr => by
    have ih := hold_aInst H hR hi (fun r h => hgr r (by simp [h]))
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ih.2 r hr
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ih.1.frame _
termination_by structural h

/-- **The outcomes of a good place in a frame that satisfies `C` satisfy `C`.** -/
theorem hold_mayOut (H : WorldCheck w A C) (hR : Late.RankedWorld w A) {π : Place} {o : Outcome}
    (h : MayOut w π o) : GoodP w A π → HoldF C π.frame → HoldO C o :=
  match h with
  | .step hA hr => fun hg hF =>
    have hrs := hR.step hg hA hr
    (hold_aStep H hR hA hg hF (fun r h => (hrs r h).1)
      (fun _ _ _ _ hbo hmem hnc hM hv _ _ ht =>
        H.list hg hbo hF hnc (hr _ hmem _ hM) hv ht)
      (fun r h hFr o' hM => hold_mayOut H hR (hr r h o' hM) (hrs r h).1 hFr)).1
  | .free _ _ hv => fun _ _ => FrameHold.rigid_out hv
  | .split _ _ _ hv => fun _ _ => FrameHold.rigid_out hv
  | .opened _ _ _ _ hv => fun _ _ => FrameHold.rigid_out hv
  | .unknown _ hv => fun _ _ => FrameHold.rigid_out hv
  | .element hk ht ho => fun hg hF =>
    have hl := hR.element hg hk
    have hT := hold_elem H hR ht hl.1 (pending_frame (bound_frame hF hk))
    hold_pick H hR ho hT (elem_good hR hl.1 ht)
  | .pick hx _ _ ht ho => fun hg hF =>
    have hl := hR.operand hg (Or.inr (Or.inl hx))
    have hT := hold_elem H hR ht hl.1 hF
    hold_pick H hR ho hT (elem_good hR hl.1 ht)
  | .pickFree _ _ _ hv => fun _ _ => FrameHold.rigid_out hv
  | .product h₁ hp ho => fun hg hF =>
    hold_mayOut H hR ho (hR.body hg (rfl : (Expr.product _ _).bodyOp? = some (_, _))).1
      (HoldF.extend hF (HoldT.pending hF) (H.pend hg rfl ⟨_, h₁, hp⟩ hF))
  | .changing _ _ hv => fun _ _ => FrameHold.rigid_out hv
  | .lateMember _ _ _ _ _ h => fun _ _ => H.out h
termination_by structural h

/-- **The elements of a good place in a frame that satisfies `C` satisfy `C`.** -/
theorem hold_elem (H : WorldCheck w A C) (hR : Late.RankedWorld w A) {π : Place} {t : Thunk}
    (h : ElemFrom w π t) : GoodP w A π → HoldF C π.frame → HoldT C t :=
  match h with
  | .list hm hv ht _ => fun hg hF => HoldV.asList_inv (hold_mayOut H hR hm hg hF) hv _ ht
  | .map h₁ hp => fun hg hF =>
    HoldT.pending (HoldF.extend hF (HoldT.pending hF) (H.pend hg rfl ⟨_, h₁, hp⟩ hF))
  | .pass hr _ ht => fun hg hF =>
    hold_elem H hR ht (hR.read hg hr).1 (hold_mayRead H hR hr hg hF)
  | .member hj _ _ hr ht => fun hg hF =>
    have hJ := HoldV.inst_inv (hold_mayOut H hR hj (hR.project hg).1 hF)
    hold_elem H hR ht (hR.read hg hr).1 (hJ.frame _)
  | .picked hx h₁ hp hl ht hn => fun hg hF =>
    have hl' := hR.operand hg (Or.inr (Or.inl hx))
    have hΨ := pending_frame (hold_elem H hR hl hl'.1 hF)
    hold_elem H hR ht (hR.read hg (MayRead'.pick hx h₁ hp hl hn)).1 hΨ
  | @ElemFrom.head _ Φ l e Ψ v ts o t hl hv ho ht hn => fun hg hF =>
    have hv' := HoldV.asList_inv
      (hold_mayOut H hR hl (hR.operand hg (Or.inr (Or.inl rfl))).1 hF) hv
    hold_elem H hR ht (hR.read hg (head_read hl hv ho hn)).1
      (pending_frame (hv' (.pending e Ψ) (by simp)))
  | .tail hl hv hlt ho ht hn => fun hg hF =>
    have hv' := HoldV.asList_inv
      (hold_mayOut H hR hl (hR.operand hg (Or.inr (Or.inl rfl))).1 hF) hv
    hold_elem H hR ht (hR.read hg (tail_read hl hv hlt ho hn)).1
      (pending_frame (hv' _ (List.mem_of_getLast? hlt)))
  | .found hl hv hk hf hc hch ho ht => fun hg hF =>
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hR.operand hg (Or.inl rfl)).1 hF) hv
    hold_elem H hR ht (hR.read hg (found_read hl hv hk hf hc hch ho)).1 (pending_frame (hv' _ (List.mem_of_getElem? hk)))
  | .fallback hb hr ho ht => fun hg hF =>
    hold_elem H hR ht (hR.read hg (fallback_read hb hr ho)).1 hF
  | .lateRows _ hb hD hm hs hT => fun hg hF => by
    rw [hg.1.possibleRow]
    exact .ready (.inst (HoldI.mk (H.sup hF hb hD hm hT hs) (by simp)))
  | .lateMember _ _ _ _ _ h => fun _ _ => H.elem h
  | .lateElement _ _ _ h => fun _ _ => H.elem h
  | .latePicked _ _ _ _ _ h => fun _ _ => H.elem h
termination_by structural h

/-- **The places that a good place in a frame that satisfies `C` reads are in frames that satisfy
`C`.** -/
theorem hold_mayRead (H : WorldCheck w A C) (hR : Late.RankedWorld w A) {π ρ : Place}
    (h : MayRead' w π ρ) : GoodP w A π → HoldF C π.frame → HoldF C ρ.frame :=
  match h with
  | .step hA hr hρ => fun hg hF =>
    have hrs := hR.step hg hA hr
    (hold_aStep H hR hA hg hF (fun r h => (hrs r h).1)
      (fun _ _ _ _ hbo hmem hnc hM hv _ _ ht =>
        H.list hg hbo hF hnc (hr _ hmem _ hM) hv ht)
      (fun r h hFr o' hM => hold_mayOut H hR (hr r h o' hM) (hrs r h).1 hFr)).2 _ hρ
  | .listOf _ _ => fun _ hF => hF
  | .body hb h₁ hp => fun hg hF => HoldF.extend hF (HoldT.pending hF) (H.pend hg hb ⟨_, h₁, hp⟩ hF)
  | .element hk ht _ => fun hg hF =>
    pending_frame (hold_elem H hR ht (hR.element hg hk).1 (pending_frame (bound_frame hF hk)))
  | .pick hx _ _ ht _ => fun hg hF =>
    pending_frame (hold_elem H hR ht (hR.operand hg (Or.inr (Or.inl hx))).1 hF)
  | .keyElem hx _ _ ht _ => fun hg hF =>
    pending_frame (hold_elem H hR ht (hR.operand hg (Or.inr (Or.inr hx))).1 hF)
  | .keyPlace hx _ _ ht hj hk hρ _ => fun hg hF =>
    have hl := hR.operand hg (Or.inr (Or.inr hx))
    have hT := hold_elem H hR ht hl.1 hF
    have hJ := HoldV.inst_inv (hold_force H hR hj hT (elem_good hR hl.1 ht))
    keyPlaces_sit hJ hk _ hρ
  | .supplied hb hD hm hr hsh hf hu hρ => fun hg _ =>
    hold_unit H hR hu
      (fun r h => (hR.read hg (ρ := r) (MayRead'.supplied hb hD hm hr hsh hf hu h)).1) _ hρ
termination_by structural h

end

end Lemma.Ir.Late.Hold

namespace Lemma.Ir.Late

open FrameHold

/-- The frame of `π` satisfies every check that the world keeps, whatever the world starts with. -/
def Rooted (w : World) (A : Annotations) (π : Place) : Prop :=
  ∀ C, Hold.WorldCheck w A C → HoldF C π.frame

end Lemma.Ir.Late
