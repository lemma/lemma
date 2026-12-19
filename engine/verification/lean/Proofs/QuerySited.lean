module
public import Proofs.QueryFix
public import Proofs.QuerySiteBase

/-! The instances of the world are at the sites of their paths: every path that the path of an
instance stands for (its positions `0` at any position of at least 1, `Key.Matches`) that is a site
has the definition of the instance (`MS`). This holds of every outcome, element and read of a good
place of a ranked world whose frame holds it (`sit_mayOut`, `sit_elem`, `sit_mayRead`, and the rules
beside them), as `FramesSited.lean` proves it of the places of an answer. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Ren

open FramesSitedProof QueryDepthW.Rank QueryDepthW.Fix

/-! ## Values and outcomes -/

variable {C : Check}

theorem rigid_at {v : Value} (h : v.Rigid) : HoldV C v := by
  induction h with
  | scalar hv =>
    rename_i v
    cases v with
    | bool b => exact .bool b
    | num q => exact .num q
    | radical x d => exact .radical x d
    | amt q m => exact .amt q m
    | text s => exact .text s
    | _ => simp [view] at hv
  | range _ _ iha ihb => exact .range iha ihb

theorem rigid_out {o : Outcome} (hv : ∀ v, o = .val v → v.Rigid) : HoldO C o := by
  cases o with
  | val v => exact rigid_at (hv v rfl)
  | violation => trivial

theorem reads_at {t : Thunk} (ht : HoldT C t) : ∀ r ∈ t.reads, HoldF C r.frame := by
  cases ht with
  | ready => simp [Thunk.reads]
  | pending hf =>
    intro r hr
    simp only [Thunk.reads, List.mem_singleton] at hr
    subst hr
    exact hf

theorem pending_frame {e : Expr} {Ψ : Frame} (ht : HoldT C (.pending e Ψ)) : HoldF C Ψ := by
  cases ht with
  | pending hf => exact hf

theorem bound_frame {Φ : Frame} {k : Nat} {t : Thunk} {j : Nat} {op : Expr} (hF : HoldF C Φ)
    (hk : Φ.bound[k]? = some ((t, j), op)) : HoldT C t :=
  hF.bound _ (List.mem_of_getElem? hk)

/-- A memo restricted to the places read. -/
noncomputable def restrict (M : Memo) (rs : List Place) : Memo :=
  fun r => if r ∈ rs then M r else none

theorem eqOn_restrict (M : Memo) (rs : List Place) : M.EqOn (restrict M rs) rs := by
  intro r hr
  simp [restrict, hr]

theorem eqOn_restrict_sub {M : Memo} {rs rt : List Place} (h : ∀ r ∈ rt, r ∈ rs) :
    M.EqOn (restrict M rs) rt := by
  intro r hr
  simp [restrict, h r hr]

theorem sound_restrict {M : Memo} {rs : List Place}
    (hM : ∀ r ∈ rs, HoldF C r.frame → ∀ o', M r = some o' → HoldO C o') :
    SoundHold C (restrict M rs) := by
  intro r o h hF
  simp only [restrict] at h
  split at h
  · exact hM r (by assumption) hF o h
  · cases h

/-! ## The world keeps the sites -/

section World

variable {w : World} {A : Annotations}

theorem elem_good (hR : RankedWorld w A) {κ : Place} {t : Thunk} (hκ : GoodP w A κ)
    (ht : ElemFrom w κ t) : ∀ r ∈ t.reads, GoodP w A r := by
  intro r hr
  cases t with
  | ready => simp [Thunk.reads] at hr
  | pending e Ψ =>
    simp only [Thunk.reads, List.mem_singleton] at hr
    subst hr
    exact (hR.elem hκ ht).1

theorem supplied_at {Φ : Frame} {l : Nat} {T : Ty} {o : Outcome} (h : Supplied w Φ l T o) :
    AtO (GW w) o := by
  cases h with
  | shape => exact HoldO.raise _ _ _
  | @rows dd hT =>
    refine AtV.list fun t ht => ?_
    simp only [List.mem_singleton] at ht
    subst ht
    exact AtT.ready (AtV.inst (AtI.mk (ms_rowPath w.ctx dd) (by simp)))

/-- What a check `C` needs of the world for every outcome, element and read of a good place to keep
it: `C.inst` holds at the root, at the instance that an application at a good place in a frame that
satisfies `C` makes, at the rows that the request gives and at the row that stands for the rows that
a request may yet give (`rowPath`) of an unsettled `given`; `C.bind`
holds of the elements of a list that a good place in such a frame may have, and of a thunk pending
in the frame, with the instance of the frame. -/
structure WorldCheck (w : World) (A : Annotations) (C : Check) : Prop where
  root : C.inst (.mk w.ctx.prog.root [] [])
  app : ∀ {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}, GoodP w A ⟨Φ, .apply f n args⟩ →
    HoldF C Φ → MayOut w ⟨Φ, .apply f n args⟩ (.val (.inst (.mk f (Φ.instance.path ++
      [.application n] ++ Φ.positions.map Segment.position)
      (args.map fun a => (a.1, Thunk.pending a.2 Φ))))) →
    C.inst (.mk f (Φ.instance.path ++ [.application n] ++
      Φ.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 Φ)))
  row : ∀ {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl} {dd n : Nat},
    GoodP w A ⟨Φ, .given l fb⟩ → HoldF C Φ →
    w.ctx.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) → Φ.instance.argument l = none →
    w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows n) →
    ∀ j < n, C.inst (.mk dd (Φ.instance.path ++ [.label l, .position (j + 1)]) [])
  sup : ∀ {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl} {dd : Nat}, HoldF C Φ →
    Φ.instance.argument l = none →
    w.ctx.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) → w.Unsettled Φ l m.ty →
    C.inst (.mk dd rowPath [])
  list : ∀ {π : Place} {v : Value} {ts : List Thunk} {t : Thunk}, GoodP w A π → HoldF C π.frame →
    MayOut w π (.val v) → v.asList? = some ts → t ∈ ts → C.bind π.frame.instance t
  pend : ∀ {Φ : Frame} {e : Expr}, HoldF C Φ → C.bind Φ.instance (.pending e Φ)

theorem supplied_hold {C : Check} (H : WorldCheck w A C) {Φ : Frame} {l : Nat} {D : Definition}
    {m : MemberDecl} {o : Outcome} (hF : HoldF C Φ) (hb : Φ.instance.argument l = none)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hs : w.Unsettled Φ l m.ty) (h : Supplied w Φ l m.ty o) : HoldO C o := by
  cases h with
  | shape => exact HoldO.raise _ _ _
  | rows hT =>
    refine HoldV.list fun t ht => ?_
    simp only [List.mem_singleton] at ht
    subst ht
    exact HoldT.ready (HoldV.inst (HoldI.mk (H.sup hF hb hD hm hT hs) (by simp)))

section Hold

variable {C : Check}

mutual

theorem hold_aStep (H : WorldCheck w A C) (hR : RankedWorld w A) {M : Memo} {π : Place}
    {rs : List Place} {o : Outcome} (h : AStep w M π rs o) :
    GoodP w A π → HoldF C π.frame → (∀ r ∈ rs, GoodP w A r) →
    (∀ r ∈ rs, HoldF C r.frame → ∀ v, M r = some (.val v) → ∀ ts, v.asList? = some ts →
      ∀ t ∈ ts, C.bind r.frame.instance t) →
    (∀ r ∈ rs, HoldF C r.frame → ∀ o', M r = some o' → HoldO C o') →
    HoldO C o ∧ ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | @AStep.step _ M π rs o hs hel hch => fun hg hF _ hB hM =>
    step_hold H.root
      (fun f n args he => by
        obtain ⟨Φ, e⟩ := π
        simp only at he
        subst he
        cases hs
        exact H.app hg hF (MayOut.step (M := ‹Memo›) (AStep.step Step.apply hel hch) (by simp)))
      (fun l fb D m dd n he hD hm hT hb hr j hj => by
        obtain ⟨Φ, e⟩ := π
        simp only at he
        subst he
        exact H.row hg hF hD hm hT hb hr j hj)
      (fun l v ts hm hv t ht => by
        simp only [restrict] at hm
        split at hm
        · rename_i hmem
          exact hB _ hmem hF v hm ts hv t ht
        · cases hm)
      (sound_restrict hM) hF (hs.congr (eqOn_restrict M rs))
  | .supplied hb hD hm hs ho => fun _ hF _ _ _ => ⟨supplied_hold H hF hb hD hm hs ho, by simp⟩
  | .openReads _ _ _ _ _ _ hu => fun _ _ hgr _ _ => ⟨HoldO.raise _ _ _, hold_unit H hR hu hgr⟩
  | .member hj _ _ hM' => fun _ hF hgr _ hM => by
    have hJ := HoldV.inst_inv (hold_mayOut H hR hj (hgr _ (by simp)) hF)
    refine ⟨hM _ (by simp) (hJ.frame _) _ hM', ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hF
    · exact hJ.frame _
  | @AStep.head _ M Φ l v t ts rt o hl hv hFo => fun _ hF hgr _ hM => by
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hgr _ (by simp)) hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (by simp))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hf.2 r hr
  | @AStep.tail _ M Φ l v t ts rt o hl hv ht hFo => fun _ hF hgr _ hM => by
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hgr _ (by simp)) hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (eqOn_restrict M rt))
      (hv' t (List.mem_of_getLast? ht))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hf.2 r hr
  | @AStep.found _ M Φ l cond v ts k t rt o hl hv ht _ _ hFo _ => fun _ hF hgr _ hM => by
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
          (fun t' ht' => H.list (π := ⟨Φ, l⟩) (hgr _ (by simp)) hF hl hv (List.mem_of_mem_take ht')) cond r hr
    · exact hf.2 r hr
  | .keys _ hl hv hK ho => fun _ hF hgr _ _ => by
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hgr _ (by simp)) hF) hv
    have hk := hold_keys H hR hK hv' (fun r hr => hgr r (List.mem_cons_of_mem _ hr))
    refine ⟨strict_sit ho hk.1 (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hk.2 r hr
termination_by structural h

theorem hold_keys (H : WorldCheck w A C) (hR : RankedWorld w A) {ts : List Thunk}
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

theorem hold_force (H : WorldCheck w A C) (hR : RankedWorld w A) {t : Thunk} {o : Outcome}
    (h : ForceOut w t o) : HoldT C t → (∀ r ∈ t.reads, GoodP w A r) → HoldO C o :=
  match h with
  | .ready => fun ht _ => by
    cases ht with
    | ready hv => exact hv
  | .pending hm => fun ht hg =>
    hold_mayOut H hR hm (hg _ (by simp [Thunk.reads])) (pending_frame ht)
termination_by structural h

theorem hold_aInst (H : WorldCheck w A C) (hR : RankedWorld w A) {p : Key} {i : Instance}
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

theorem hold_unit (H : WorldCheck w A C) (hR : RankedWorld w A) {f : Key × Nat × Nat × Int}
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
theorem hold_mayOut (H : WorldCheck w A C) (hR : RankedWorld w A) {π : Place} {o : Outcome}
    (h : MayOut w π o) : GoodP w A π → HoldF C π.frame → HoldO C o :=
  match h with
  | .step hA hr => fun hg hF =>
    have hrs := hR.step hg hA hr
    (hold_aStep H hR hA hg hF (fun r h => (hrs r h).1)
      (fun r h hFr _ hM _ hv _ ht => H.list (hrs r h).1 hFr (hr r h _ hM) hv ht)
      (fun r h hFr o' hM => hold_mayOut H hR (hr r h o' hM) (hrs r h).1 hFr)).1
  | .free _ _ hv => fun _ _ => rigid_out hv
  | .split _ _ _ hv => fun _ _ => rigid_out hv
  | .opened _ _ _ _ hv => fun _ _ => rigid_out hv
  | .unknown _ hv => fun _ _ => rigid_out hv
  | .element hk ht ho => fun hg hF =>
    have hl := hR.element hg hk
    have hT := hold_elem H hR ht hl.1 (pending_frame (bound_frame hF hk))
    hold_force H hR ho hT (elem_good hR hl.1 ht)
  | .pick hx _ _ ht ho => fun hg hF =>
    have hl := hR.operand hg (Or.inr (Or.inl hx))
    have hT := hold_elem H hR ht hl.1 hF
    hold_force H hR ho hT (elem_good hR hl.1 ht)
  | .pickFree _ _ _ hv => fun _ _ => rigid_out hv
  | .product _ _ ho => fun hg hF =>
    hold_mayOut H hR ho (hR.body hg (rfl : (Expr.product _ _).bodyOp? = some (_, _))).1
      (HoldF.extend hF (HoldT.pending hF) (H.pend hF) 0)
  | .changing _ _ hv => fun _ _ => rigid_out hv
termination_by structural h

/-- **The elements of a good place in a frame that satisfies `C` satisfy `C`.** -/
theorem hold_elem (H : WorldCheck w A C) (hR : RankedWorld w A) {π : Place} {t : Thunk}
    (h : ElemFrom w π t) : GoodP w A π → HoldF C π.frame → HoldT C t :=
  match h with
  | .list hm hv ht => fun hg hF => HoldV.asList_inv (hold_mayOut H hR hm hg hF) hv _ ht
  | .map _ _ => fun _ hF => HoldT.pending (HoldF.extend hF (HoldT.pending hF) (H.pend hF) 0)
  | .pass hr _ ht => fun hg hF =>
    hold_elem H hR ht (hR.read hg hr).1 (hold_mayRead H hR hr hg hF)
  | .member hj _ _ hr ht => fun hg hF =>
    have hJ := HoldV.inst_inv (hold_mayOut H hR hj (hR.project hg).1 hF)
    hold_elem H hR ht (hR.read hg hr).1 (hJ.frame _)
  | .picked hx h₁ hp hl ht => fun hg hF =>
    have hl' := hR.operand hg (Or.inr (Or.inl hx))
    have hΨ := pending_frame (hold_elem H hR hl hl'.1 hF)
    hold_elem H hR ht (hR.read hg (ElemReads.picked_read hx h₁ hp hl)).1 hΨ
  | @ElemFrom.head _ Φ l e Ψ v ts o t hl hv ho ht => fun hg hF =>
    have hv' := HoldV.asList_inv
      (hold_mayOut H hR hl (hR.operand hg (Or.inr (Or.inl rfl))).1 hF) hv
    hold_elem H hR ht (hR.read hg (ElemReads.head_read hl hv ho).2).1
      (pending_frame (hv' (.pending e Ψ) (by simp)))
  | .tail hl hv hlt ho ht => fun hg hF =>
    have hv' := HoldV.asList_inv
      (hold_mayOut H hR hl (hR.operand hg (Or.inr (Or.inl rfl))).1 hF) hv
    hold_elem H hR ht (hR.read hg (ElemReads.tail_read hl hv hlt ho).2).1
      (pending_frame (hv' _ (List.mem_of_getLast? hlt)))
  | .found hl hv hk hf hc hch ho ht => fun hg hF =>
    have hrs := hR.step hg (ElemReads.found_aStep hl hv hk hf hc hch)
      (ElemReads.single_reads ho _)
    have hv' := HoldV.asList_inv (hold_mayOut H hR hl (hrs _ (by simp)).1 hF) hv
    hold_elem H hR ht (hrs _ (by simp)).1 (pending_frame (hv' _ (List.mem_of_getElem? hk)))
  | .fallback hb hr ho ht => fun hg hF =>
    hold_elem H hR ht (hR.read hg (ElemReads.fallback_read hb hr ho)).1 hF
termination_by structural h

/-- **The places that a good place in a frame that satisfies `C` reads are in frames that satisfy
`C`.** -/
theorem hold_mayRead (H : WorldCheck w A C) (hR : RankedWorld w A) {π ρ : Place}
    (h : MayRead' w π ρ) : GoodP w A π → HoldF C π.frame → HoldF C ρ.frame :=
  match h with
  | .step hA hr hρ => fun hg hF =>
    have hrs := hR.step hg hA hr
    (hold_aStep H hR hA hg hF (fun r h => (hrs r h).1)
      (fun r h hFr _ hM _ hv _ ht => H.list (hrs r h).1 hFr (hr r h _ hM) hv ht)
      (fun r h hFr o' hM => hold_mayOut H hR (hr r h o' hM) (hrs r h).1 hFr)).2 _ hρ
  | .listOf _ _ => fun _ hF => hF
  | .body _ _ _ => fun _ hF => HoldF.extend hF (HoldT.pending hF) (H.pend hF) 0
  | .element hk ht => fun hg hF =>
    pending_frame (hold_elem H hR ht (hR.element hg hk).1 (pending_frame (bound_frame hF hk)))
  | .pick hx _ _ ht => fun hg hF =>
    pending_frame (hold_elem H hR ht (hR.operand hg (Or.inr (Or.inl hx))).1 hF)
  | .keyElem hx _ _ ht => fun hg hF =>
    pending_frame (hold_elem H hR ht (hR.operand hg (Or.inr (Or.inr hx))).1 hF)
  | .keyPlace hx _ _ ht hj hk hρ => fun hg hF =>
    have hl := hR.operand hg (Or.inr (Or.inr hx))
    have hT := hold_elem H hR ht hl.1 hF
    have hJ := HoldV.inst_inv (hold_force H hR hj hT (elem_good hR hl.1 ht))
    keyPlaces_sit hJ hk _ hρ
  | .supplied hb hD hm hr hsh hf hu hρ => fun hg _ =>
    hold_unit H hR hu
      (fun r h => (hR.read hg (ρ := r) (MayRead'.supplied hb hD hm hr hsh hf hu h)).1) _ hρ
termination_by structural h

end

end Hold

/-- The sites of the paths are a check that the world keeps. -/
theorem worldCheck_site (hS : Setup w.ctx A) : WorldCheck w A (Check.site (GW w)) where
  root := ms_root w.ctx
  app hg hF _ := ms_apply hS hg.inv.1 hF.instance'.holds
  row _ hF hD hm hT _ _ j _ := ms_row hF.instance'.holds hD hm hT (j + 1)
  sup {_ _ _ _ dd} _ _ _ _ _ _ := ms_rowPath w.ctx dd
  list _ _ _ _ _ := trivial
  pend _ := trivial

theorem sit_aStep (hS : Setup w.ctx A) (hR : RankedWorld w A) {M : Memo} {π : Place}
    {rs : List Place} {o : Outcome} (h : AStep w M π rs o) :
    GoodP w A π → AtF (GW w) π.frame → (∀ r ∈ rs, GoodP w A r) →
    (∀ r ∈ rs, AtF (GW w) r.frame → ∀ o', M r = some o' → AtO (GW w) o') →
    AtO (GW w) o ∧ ∀ r ∈ rs, AtF (GW w) r.frame :=
  fun hg hF hgr hM => hold_aStep (worldCheck_site hS) hR h hg hF hgr
    (fun _ _ _ _ _ _ _ _ _ => trivial) hM

theorem sit_keys (hS : Setup w.ctx A) (hR : RankedWorld w A) {ts : List Thunk}
    {rs : List Place} {os : List Outcome} (h : KeysW w ts rs os) :
    (∀ t ∈ ts, AtT (GW w) t) → (∀ r ∈ rs, GoodP w A r) →
    (∀ o ∈ os, AtO (GW w) o) ∧ ∀ r ∈ rs, AtF (GW w) r.frame :=
  hold_keys (worldCheck_site hS) hR h

theorem sit_force (hS : Setup w.ctx A) (hR : RankedWorld w A) {t : Thunk} {o : Outcome}
    (h : ForceOut w t o) : AtT (GW w) t → (∀ r ∈ t.reads, GoodP w A r) → AtO (GW w) o :=
  hold_force (worldCheck_site hS) hR h

theorem sit_aInst (hS : Setup w.ctx A) (hR : RankedWorld w A) {p : Key} {i : Instance}
    {rs : List Place} (h : AInstanceAt w p i rs) :
    (∀ r ∈ rs, GoodP w A r) → AtI (GW w) i ∧ ∀ r ∈ rs, AtF (GW w) r.frame :=
  hold_aInst (worldCheck_site hS) hR h

theorem sit_unit (hS : Setup w.ctx A) (hR : RankedWorld w A) {f : Key × Nat × Nat × Int}
    {rs : List Place} (h : UnitReads w f rs) :
    (∀ r ∈ rs, GoodP w A r) → ∀ r ∈ rs, AtF (GW w) r.frame :=
  hold_unit (worldCheck_site hS) hR h

/-- **The outcomes of a good place in a sited frame are sited.** -/
theorem sit_mayOut (hS : Setup w.ctx A) (hR : RankedWorld w A) {π : Place} {o : Outcome}
    (h : MayOut w π o) : GoodP w A π → AtF (GW w) π.frame → AtO (GW w) o :=
  hold_mayOut (worldCheck_site hS) hR h

/-- **The elements of a good place in a sited frame are sited.** -/
theorem sit_elem (hS : Setup w.ctx A) (hR : RankedWorld w A) {π : Place} {t : Thunk}
    (h : ElemFrom w π t) : GoodP w A π → AtF (GW w) π.frame → AtT (GW w) t :=
  hold_elem (worldCheck_site hS) hR h

/-- **The places that a good place in a sited frame reads are in sited frames.** -/
theorem sit_mayRead (hS : Setup w.ctx A) (hR : RankedWorld w A) {π ρ : Place}
    (h : MayRead' w π ρ) : GoodP w A π → AtF (GW w) π.frame → AtF (GW w) ρ.frame :=
  hold_mayRead (worldCheck_site hS) hR h

end World

end Ren

end Lemma.Ir
