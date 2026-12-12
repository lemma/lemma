module
public import Proofs.Query.RustWorldElemProvClose
public import Proofs.QueryOutcomeFrameHold

/-! Part EV of goal 5, run 1: **the frame-hold lemma with a place predicate** (toward `ElemProv`).

`FrameHold.hold_mayOut`, `hold_elem`, `hold_mayRead` (OE) ask `C.bind Φ op (.pending l Φ) 0` of every
frame `Φ` that satisfies `C` (`WorldCheck.pend`). The check of `ElemProv` holds at the position `0`
only where the operator is computed, so here `pend` is asked only at a place with `P` (`PCheck.pend`),
and `P` is carried along every place the recursion visits: the reads of a rule that is not `openReads`
(`PCheck.own`), the reads that are no global read (`PCheck.read`), the list place of the binder of an
unknown element (`PCheck.elemList`) and the list or instance operand of a pick, `unique`, `index` or a
projection (`PCheck.operand`). The places that reading a unit reads (`openReads`, `MayRead'.supplied`)
are taken as they are (`PCheck.unit`), without recursion. `FrameHold.step_hold` is used as it is. -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryWorld

namespace ElemProvP

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.FrameHold
open Lemma.Ir.QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits}

/-- An operand that `PCheck.operand` follows: the list of a pick, `unique` or `index`, the instance
of a projection. -/
def Operand (x l : Expr) : Prop :=
  x.picksFrom? = some l ∨ x = .unique l ∨ x = .index l ∨ ∃ n ds ty, x = .project l n ds ty

/-- What the frame-hold lemma with the place predicate `P` needs. -/
structure PCheck (w : World) (A : Annotations) (C : Check) (P : Place → Prop) : Prop where
  root : C.inst (.mk w.ctx.prog.root [] [])
  app : ∀ {Φ : Frame} {f n : Nat} {args : List (Nat × Expr)}, GoodP w A ⟨Φ, .apply f n args⟩ →
    HoldF C Φ → C.inst (.mk f (Φ.instance.path ++ [.application n] ++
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
    Key.rows (Φ.keyOf l ++ [.position 0]) ≤ w.rowLimit →
    C.inst (.mk dd (Φ.keyOf l ++ [.position 0]) [])
  list : ∀ {π : Place} {v : Value} {ts : List Thunk} {j : Nat} {t : Thunk}, GoodP w A π →
    HoldF C π.frame → ¬ w.Changes π → MayOut w π (.val v) → v.asList? = some ts →
    ts[j]? = some t → ∀ (op b : Expr), op.bodyOp? = some (π.expr, b) →
      C.bind π.frame op t (j + 1)
  pend : ∀ {Φ : Frame} {op l b : Expr}, op.bodyOp? = some (l, b) → HoldF C Φ → P ⟨Φ, op⟩ →
    C.bind Φ op (.pending l Φ) 0
  own : ∀ {x y : Place}, GoodP w A x → HoldF C x.frame → P x → OwnRead w x y → P y
  read : ∀ {x y : Place}, GoodP w A x → HoldF C x.frame → P x → MayRead' w x y →
    ¬ OpenRead w x y → P y
  elemList : ∀ {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr},
    GoodP w A ⟨Φ, .binder k⟩ → HoldF C Φ → P ⟨Φ, .binder k⟩ →
    Φ.bound[k]? = some ((.pending l Ψ, 0), op) → P ⟨Ψ, l⟩
  operand : ∀ {Φ : Frame} {x l : Expr}, GoodP w A ⟨Φ, x⟩ → HoldF C Φ → P ⟨Φ, x⟩ → Operand x l →
    P ⟨Φ, l⟩
  unit : ∀ {f : Key × Nat × Nat × Int} {rs : List Place}, UnitReads w f rs →
    ∀ r ∈ rs, HoldF C r.frame

/-! ## Global reads -/

theorem notOpen_of_expr {π ρ : Place} (h : ∀ l fb, π.expr ≠ .given l fb) : ¬ OpenRead w π ρ := by
  rintro ⟨Φ, l, fb, D, m, rv, f, rs, rfl, -⟩
  exact h l fb rfl

theorem notOpen_flows {π ρ : Place} (hf : Place.Flows π ρ) : ¬ OpenRead w π ρ := by
  rintro ⟨Φ, l, fb, D, m, rv, f, rs, rfl, hb, -⟩
  obtain ⟨e, Ψ, ha, -⟩ := hf
  rw [hb] at ha
  cases ha

theorem notOpen_picks {Φ : Frame} {x l : Expr} (hx : x.picksFrom? = some l) {ρ : Place} :
    ¬ OpenRead w ⟨Φ, x⟩ ρ :=
  notOpen_of_expr fun l' fb he => by simp only at he; subst he; simp [Expr.picksFrom?] at hx

theorem notOpen_key {Φ : Frame} {x l : Expr} (hx : x = .unique l ∨ x = .index l) {ρ : Place} :
    ¬ OpenRead w ⟨Φ, x⟩ ρ :=
  notOpen_of_expr fun l' fb he => by simp only at he; rcases hx with rfl | rfl <;> cases he

section Hold

variable {C : Check} {P : Place → Prop}

theorem suppliedP (H : PCheck w A C P) {Φ : Frame} {l : Nat} {D : Definition}
    {m : MemberDecl} {o : Outcome} (hF : HoldF C Φ) (hb : Φ.instance.argument l = none)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hs : w.Unsettled Φ l m.ty) (h : Supplied w.ctx w.rowLimit Φ l m.ty o) : HoldO C o := by
  cases h with
  | shape => exact HoldO.raise _ _ _
  | rows hT hN =>
    refine HoldV.list fun t ht => ?_
    simp only [List.mem_singleton] at ht
    subst ht
    exact HoldT.ready (HoldV.inst (HoldI.mk (H.sup hF hb hD hm hT hs hN) (by simp)))

mutual

theorem hold_aStepP (H : PCheck w A C P) (hR : RankedWorld w A) {M : Memo} {π : Place}
    {rs : List Place} {o : Outcome} (h : AStep w M π rs o) :
    GoodP w A π → HoldF C π.frame → P π → (∀ r ∈ rs, GoodP w A r) →
    (∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') →
    (∀ r ∈ rs, HoldF C r.frame → ¬ w.Changes r → ∀ v, M r = some (.val v) → ∀ ts,
      v.asList? = some ts → ∀ (j : Nat) (t : Thunk), ts[j]? = some t →
        ∀ (op b : Expr), op.bodyOp? = some (r.expr, b) → C.bind r.frame op t (j + 1)) →
    (AStepOwn w M π rs o → ∀ r ∈ rs, HoldF C r.frame → ∀ o', M r = some o' → HoldO C o') →
    HoldO C o ∧ ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | @AStep.step _ M π rs o hs hel hch hd => fun hg hF _ _ _ hB hM =>
    step_hold H.root
      (fun f n args he => by
        obtain ⟨Φ, e⟩ := π
        simp only at he
        subst he
        exact H.app hg hF)
      (fun l fb D m dd n he hD hm hT hb hr j hj => by
        obtain ⟨Φ, e⟩ := π
        simp only at he
        subst he
        exact H.row hg hF hD hm hT hb hr j hj)
      (fun l b v ts hbo hm hv j t ht => by
        simp only [FrameHold.restrict] at hm
        split at hm
        · rename_i hmem
          exact hB _ hmem hF (hch l b hbo) v hm ts hv j t ht π.expr b hbo
        · cases hm)
      (sound_restrict (hM (.step hs hel hch hd))) hF (hs.congr (FrameHold.eqOn_restrict M rs))
  | .supplied hb hD hm hs ho => fun _ hF _ _ _ _ _ => ⟨suppliedP H hF hb hD hm hs ho, by simp⟩
  | .openReads _ _ _ _ _ _ hu => fun _ _ _ _ _ _ _ => ⟨HoldO.raise _ _ _, H.unit hu⟩
  | @AStep.member _ M Φ e l ds ty j D m o hj hD hm hM' => fun hg hF hP hgr hr _ hM => by
    have hown : AStepOwn w M ⟨Φ, .project e l ds ty⟩ [⟨Φ, e⟩, ⟨j.frame l, m.expr⟩] o :=
      .member hj hD hm hM'
    have hPe : P ⟨Φ, e⟩ := H.own hg hF hP ⟨M, _, o, hown, hr, by simp⟩
    have hJ := HoldV.inst_inv (hold_mayOutP H hR hj (hgr _ (by simp)) hF hPe)
    refine ⟨hM hown _ (by simp) (hJ.frame _) _ hM', ?_⟩
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact hF
    · exact hJ.frame _
  | @AStep.head _ M Φ l v t ts rt o hl hv hFo => fun hg hF hP hgr _ _ hM => by
    have hPl : P ⟨Φ, l⟩ := H.operand hg hF hP (Or.inl rfl)
    have hv' := HoldV.asList_inv (hold_mayOutP H hR hl (hgr _ (by simp)) hF hPl) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM (.head hl hv hFo) r (List.mem_cons_of_mem _ hr))) (hFo.congr (FrameHold.eqOn_restrict M rt))
      (hv' t (by simp))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hf.2 r hr
  | @AStep.tail _ M Φ l v t ts rt o hl hv ht hFo => fun hg hF hP hgr _ _ hM => by
    have hPl : P ⟨Φ, l⟩ := H.operand hg hF hP (Or.inl rfl)
    have hv' := HoldV.asList_inv (hold_mayOutP H hR hl (hgr _ (by simp)) hF hPl) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM (.tail hl hv ht hFo) r (List.mem_cons_of_mem _ hr)))
      (hFo.congr (FrameHold.eqOn_restrict M rt)) (hv' t (List.mem_of_getLast? ht))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hf.2 r hr
  | @AStep.found _ M Φ l cond v ts k t rt o hl hv ht hf0 hc hFo hchl => fun hg hF hP hgr _ _ hM => by
    have hPl : P ⟨Φ, l⟩ := H.operand hg hF hP (Or.inl rfl)
    have hv' := HoldV.asList_inv (hold_mayOutP H hR hl (hgr _ (by simp)) hF hPl) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM (.found hl hv ht hf0 hc hFo hchl) r (List.mem_append_right _ hr)))
      (hFo.congr (FrameHold.eqOn_restrict M rt)) (hv' t (List.mem_of_getElem? ht))
    refine ⟨hf.1, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hF
      · exact elementPlaces_hold hF (fun t' ht' => hv' t' (List.mem_of_mem_take ht'))
          (fun j t' ht' => H.list (π := ⟨Φ, l⟩) (hgr _ (by simp)) hF hchl hl hv
            (getElem?_of_take ht') _ _ rfl) cond r hr
    · exact hf.2 r hr
  | @AStep.keys _ M Φ x l b v ts rk os o hx hl hv hK ho => fun hg hF hP hgr hr _ _ => by
    have hown : AStepOwn w M ⟨Φ, x⟩ (⟨Φ, l⟩ :: rk) o := .keys hx hl hv hK ho
    have hx' : x = .unique l ∨ x = .index l := by
      rcases hx with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
    have hPl : P ⟨Φ, l⟩ := H.operand hg hF hP (Or.inr (hx'.imp_right Or.inl))
    have hv' := HoldV.asList_inv (hold_mayOutP H hR hl (hgr _ (by simp)) hF hPl) hv
    have hk := hold_keysP H hR hK hv' (fun r hr' => hgr r (List.mem_cons_of_mem _ hr'))
      (fun r hr' => H.own hg hF hP ⟨M, _, o, hown, hr, List.mem_cons_of_mem _ hr'⟩)
    refine ⟨strict_sit ho hk.1 (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hF
    · exact hk.2 r hr'
termination_by structural h

theorem hold_keysP (H : PCheck w A C P) (hR : RankedWorld w A) {ts : List Thunk}
    {rs : List Place} {os : List Outcome} (h : KeysW w ts rs os) :
    (∀ t ∈ ts, HoldT C t) → (∀ r ∈ rs, GoodP w A r) → (∀ r ∈ rs, P r) →
    (∀ o ∈ os, HoldO C o) ∧ ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | .nil => fun _ _ _ => ⟨by simp, by simp⟩
  | @KeysW.cons _ t rest j ps rr oks os hf hp hl hk hr => fun ht hgr hPr => by
    have hT := ht t (by simp)
    have hJ := HoldV.inst_inv (hold_forceP H hR hf hT (fun r h => hgr r (by simp [h]))
      (fun r h => hPr r (by simp [h])))
    have hps := keyPlaces_sit hJ hp
    have hrest := hold_keysP H hR hr (fun t' h => ht t' (by simp [h]))
      (fun r h => hgr r (by simp [h])) (fun r h => hPr r (by simp [h]))
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact HoldV.inst hJ
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨n, hn, hxn⟩ := List.getElem_of_mem hx
        have hn' : n < ps.length := by omega
        have hpn : ps[n]? = some ps[n] := List.getElem?_eq_getElem hn'
        have hxn' : oks[n]? = some x := by rw [List.getElem?_eq_getElem hn, hxn]
        exact hold_mayOutP H hR (hk n _ x hpn hxn')
          (hgr _ (by simp [List.getElem_mem hn'])) (hps _ (List.getElem_mem hn'))
          (hPr _ (by simp [List.getElem_mem hn']))
      · exact hrest.1 x hx
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact reads_at hT r hr
        · exact hps r hr
      · exact hrest.2 r hr
  | @KeysW.none _ t rest o rr os hf hn hr => fun ht hgr hPr => by
    have hT := ht t (by simp)
    have hrest := hold_keysP H hR hr (fun t' h => ht t' (by simp [h]))
      (fun r h => hgr r (by simp [h])) (fun r h => hPr r (by simp [h]))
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

theorem hold_forceP (H : PCheck w A C P) (hR : RankedWorld w A) {t : Thunk} {o : Outcome}
    (h : ForceOut w t o) : HoldT C t → (∀ r ∈ t.reads, GoodP w A r) → (∀ r ∈ t.reads, P r) →
    HoldO C o :=
  match h with
  | .ready => fun ht _ _ => by
    cases ht with
    | ready hv => exact hv
  | .pending hm => fun ht hg hP =>
    hold_mayOutP H hR hm (hg _ (by simp [Thunk.reads])) (pending_frame ht)
      (hP _ (by simp [Thunk.reads]))
termination_by structural h

/-- **The outcomes of a good place with `P` in a frame that satisfies `C` satisfy `C`.** -/
theorem hold_mayOutP (H : PCheck w A C P) (hR : RankedWorld w A) {π : Place} {o : Outcome}
    (h : MayOut w π o) : GoodP w A π → HoldF C π.frame → P π → HoldO C o :=
  match h with
  | @MayOut.step _ π M rs o hA hr => fun hg hF hP =>
    have hrs := hR.step hg hA hr
    (hold_aStepP H hR hA hg hF hP (fun r h => (hrs r h).1) hr
      (fun r h hFr hnc _ hM _ hv j _ ht op b hbo =>
        H.list (j := j) (hrs r h).1 hFr hnc (hr r h _ hM) hv ht op b hbo)
      (fun hown r h hFr o' hM => hold_mayOutP H hR (hr r h o' hM) (hrs r h).1 hFr
        (H.own hg hF hP ⟨M, rs, o, hown, hr, h⟩))).1
  | .free _ _ hv => fun _ _ _ => rigid_out hv
  | .split _ _ _ hv => fun _ _ _ => rigid_out hv
  | .opened _ _ _ _ hv => fun _ _ _ => rigid_out hv
  | .unknown _ hv => fun _ _ _ => rigid_out hv
  | @MayOut.element _ Φ k l Ψ op t o hk ht ho => fun hg hF hP =>
    have hl := hR.element hg hk
    have hT := hold_elemP H hR ht hl.1 (pending_frame (bound_frame hF hk))
      (H.elemList hg hF hP hk)
    hold_forceP H hR ho hT (FrameHold.elem_good hR hl.1 ht) (fun r hr => by
      cases t with
      | ready => simp [Thunk.reads] at hr
      | pending e Ψ' =>
        simp only [Thunk.reads, List.mem_singleton] at hr
        subst hr
        exact H.read hg hF hP (MayRead'.element hk ht)
          (notOpen_of_expr fun _ _ he => by cases he))
  | @MayOut.pick _ Φ x l o₁ o t hx h₁ hp ht ho => fun hg hF hP =>
    have hl := hR.operand hg (Or.inr (Or.inl hx))
    have hT := hold_elemP H hR ht hl.1 hF (H.operand hg hF hP (Or.inl hx))
    hold_forceP H hR ho hT (FrameHold.elem_good hR hl.1 ht) (fun r hr => by
      cases t with
      | ready => simp [Thunk.reads] at hr
      | pending e Ψ' =>
        simp only [Thunk.reads, List.mem_singleton] at hr
        subst hr
        exact H.read hg hF hP (MayRead'.pick hx h₁ hp ht) (notOpen_picks hx))
  | .pickFree _ _ _ hv => fun _ _ _ => rigid_out hv
  | @MayOut.product _ Φ l b o₁ o h₁ hp ho => fun hg hF hP =>
    hold_mayOutP H hR ho (hR.body hg (rfl : (Expr.product _ _).bodyOp? = some (_, _))).1
      (HoldF.extend hF (HoldT.pending hF) (H.pend rfl hF hP))
      (H.read hg hF hP (MayRead'.body (rfl : (Expr.product l b).bodyOp? = some (l, b)) h₁ hp)
        (notOpen_of_expr fun _ _ he => by cases he))
  | .changing _ _ hv => fun _ _ _ => rigid_out hv
termination_by structural h

/-- **The elements of a good place with `P` in a frame that satisfies `C` satisfy `C`.** -/
theorem hold_elemP (H : PCheck w A C P) (hR : RankedWorld w A) {π : Place} {t : Thunk}
    (h : ElemFrom w π t) : GoodP w A π → HoldF C π.frame → P π → HoldT C t :=
  match h with
  | .list hm hv ht => fun hg hF hP => HoldV.asList_inv (hold_mayOutP H hR hm hg hF hP) hv _ ht
  | .map _ _ => fun _ hF hP => HoldT.pending (HoldF.extend hF (HoldT.pending hF) (H.pend rfl hF hP))
  | .pass hr hf ht => fun hg hF hP =>
    hold_elemP H hR ht (hR.read hg hr).1 (hold_mayReadP H hR hr hg hF hP)
      (H.read hg hF hP hr (notOpen_flows hf))
  | @ElemFrom.member _ Φ e l ds ty j D m t hj _ _ hr ht => fun hg hF hP =>
    have hJ := HoldV.inst_inv (hold_mayOutP H hR hj (hR.project hg).1 hF
      (H.operand hg hF hP (Or.inr (Or.inr (Or.inr ⟨l, ds, ty, rfl⟩)))))
    hold_elemP H hR ht (hR.read hg hr).1 (hJ.frame _)
      (H.read hg hF hP hr (notOpen_of_expr fun _ _ he => by cases he))
  | @ElemFrom.picked _ Φ x l e Ψ o₁ t hx h₁ hp hl ht => fun hg hF hP =>
    have hl' := hR.operand hg (Or.inr (Or.inl hx))
    have hΨ := pending_frame (hold_elemP H hR hl hl'.1 hF (H.operand hg hF hP (Or.inl hx)))
    hold_elemP H hR ht (hR.read hg (ElemReads.picked_read hx h₁ hp hl)).1 hΨ
      (H.read hg hF hP (ElemReads.picked_read hx h₁ hp hl) (notOpen_picks hx))
  | @ElemFrom.head _ Φ l e Ψ v ts o t hl hv ho ht => fun hg hF hP =>
    have hv' := HoldV.asList_inv
      (hold_mayOutP H hR hl (hR.operand hg (Or.inr (Or.inl rfl))).1 hF
        (H.operand hg hF hP (Or.inl rfl))) hv
    hold_elemP H hR ht (hR.read hg (ElemReads.head_read hl hv ho).2).1
      (pending_frame (hv' (.pending e Ψ) (by simp)))
      (H.read hg hF hP (ElemReads.head_read hl hv ho).2 (notOpen_picks rfl))
  | @ElemFrom.tail _ Φ l e Ψ v ts o t hl hv hlt ho ht => fun hg hF hP =>
    have hv' := HoldV.asList_inv
      (hold_mayOutP H hR hl (hR.operand hg (Or.inr (Or.inl rfl))).1 hF
        (H.operand hg hF hP (Or.inl rfl))) hv
    hold_elemP H hR ht (hR.read hg (ElemReads.tail_read hl hv hlt ho).2).1
      (pending_frame (hv' _ (List.mem_of_getLast? hlt)))
      (H.read hg hF hP (ElemReads.tail_read hl hv hlt ho).2 (notOpen_picks rfl))
  | @ElemFrom.found _ Φ l cond e Ψ v ts k o t hl hv hk hf hc hch ho ht => fun hg hF hP =>
    have hrs := hR.step hg (ElemReads.found_aStep hl hv hk hf hc hch)
      (ElemReads.single_reads ho _)
    have hv' := HoldV.asList_inv (hold_mayOutP H hR hl (hrs _ (by simp)).1 hF
      (H.operand hg hF hP (Or.inl rfl))) hv
    hold_elemP H hR ht (hrs _ (by simp)).1 (pending_frame (hv' _ (List.mem_of_getElem? hk)))
      (H.read hg hF hP (ElemReads.found_read hl hv hk hf hc hch ho).2 (notOpen_picks rfl))
  | @ElemFrom.fallback _ Φ l e o t hb hr ho ht => fun hg hF hP =>
    hold_elemP H hR ht (hR.read hg (ElemReads.fallback_read hb hr ho)).1 hF
      (H.own hg hF hP ⟨ElemReads.single ⟨Φ, e⟩ o, [⟨Φ, e⟩], o,
        .step (Step.givenFallback hb hr (ElemReads.single_self _ _))
          (by rintro ⟨k, hk, -⟩; cases hk) (by intro l b h; simp [Expr.bodyOp?] at h)
          (MayOut.depth ho), ElemReads.single_reads ho _, by simp⟩)
termination_by structural h

/-- **The places that a good place with `P` in a frame that satisfies `C` reads are in frames that
satisfy `C`.** -/
theorem hold_mayReadP (H : PCheck w A C P) (hR : RankedWorld w A) {π ρ : Place}
    (h : MayRead' w π ρ) : GoodP w A π → HoldF C π.frame → P π → HoldF C ρ.frame :=
  match h with
  | @MayRead'.step _ π ρ M rs o hA hr hρ => fun hg hF hP =>
    have hrs := hR.step hg hA hr
    (hold_aStepP H hR hA hg hF hP (fun r h => (hrs r h).1) hr
      (fun r h hFr hnc _ hM _ hv j _ ht op b hbo =>
        H.list (j := j) (hrs r h).1 hFr hnc (hr r h _ hM) hv ht op b hbo)
      (fun hown r h hFr o' hM => hold_mayOutP H hR (hr r h o' hM) (hrs r h).1 hFr
        (H.own hg hF hP ⟨M, rs, o, hown, hr, h⟩))).2 _ hρ
  | .listOf _ _ => fun _ hF _ => hF
  | .body hb _ _ => fun _ hF hP => HoldF.extend hF (HoldT.pending hF) (H.pend hb hF hP)
  | .element hk ht => fun hg hF hP =>
    pending_frame (hold_elemP H hR ht (hR.element hg hk).1 (pending_frame (bound_frame hF hk))
      (H.elemList hg hF hP hk))
  | .pick hx _ _ ht => fun hg hF hP =>
    pending_frame (hold_elemP H hR ht (hR.operand hg (Or.inr (Or.inl hx))).1 hF
      (H.operand hg hF hP (Or.inl hx)))
  | .keyElem hx _ _ ht => fun hg hF hP =>
    pending_frame (hold_elemP H hR ht (hR.operand hg (Or.inr (Or.inr hx))).1 hF
      (H.operand hg hF hP (Or.inr (hx.imp_right Or.inl))))
  | @MayRead'.keyPlace _ Φ x l o₁ t j ps ρ hx h₁ hp ht hj hk hρ => fun hg hF hP =>
    have hl := hR.operand hg (Or.inr (Or.inr hx))
    have hT := hold_elemP H hR ht hl.1 hF (H.operand hg hF hP (Or.inr (hx.imp_right Or.inl)))
    have hJ := HoldV.inst_inv (hold_forceP H hR hj hT (FrameHold.elem_good hR hl.1 ht) (fun r hr => by
      cases t with
      | ready => simp [Thunk.reads] at hr
      | pending e Ψ' =>
        simp only [Thunk.reads, List.mem_singleton] at hr
        subst hr
        exact H.read hg hF hP (MayRead'.keyElem hx h₁ hp ht) (notOpen_key hx)))
    keyPlaces_sit hJ hk _ hρ
  | .supplied _ _ _ _ _ _ hu hρ => fun _ _ _ => H.unit hu _ hρ
termination_by structural h

end

end Hold

end ElemProvP

end Lemma.Link.QueryWorld
