module
public import Proofs.QueryOutcomeFrameOwnStep
public import Proofs.QueryOutcomeChainBelow

/-! Step (2): **the world below a place, for a check with owners**
(`FrameOwn.Below`).

As `OutcomeChain.Below` (`QueryOutcomeChainBelow`), for `FrameOwn.Check`: what the induction on `μ`
gives below a place `κ` (`Below.out`, `Below.elem`), and the obligations at `κ` itself (`At`): the
instance that an application or a row of `κ` makes satisfies `C.inst`, every binder that `κ` makes in
its own frame (an element of a list that does not change, or the list at the position `0`)
satisfies `C.bind`, and the owner pairs of the members that a name, a projection or a
keyed operation at `κ` reads satisfy `C.own`. Unlike `OutcomeChain.Below`, `C.inst` is not asked of
every instance. Then the outcomes, the elements, and the reads that the outcomes flow from
(`Place.Flows`) of `κ`, in a frame that satisfies `C`, satisfy `C` (`mayOut_below`, `elem_below`,
`mayRead_below`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FrameOwn

/-! ## A check that asks less -/

mutual

theorem HoldV.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j)
    (ho : ∀ i o, C.own i o → C'.own i o) {v : Value} (h : HoldV C v) : HoldV C' v :=
  match h with
  | .bool b => .bool b
  | .num q => .num q
  | .amt q m => .amt q m
  | .radical x d => .radical x d
  | .text s => .text s
  | .range ha hb' => .range (HoldV.mono hi hb ho ha) (HoldV.mono hi hb ho hb')
  | .list hs => .list fun t ht => HoldT.mono hi hb ho (hs t ht)
  | .inst h => .inst (HoldI.mono hi hb ho h)
  | .keyed hr hk => .keyed (fun r h => HoldI.mono hi hb ho (hr r h))
      (fun r h p hp => HoldV.mono hi hb ho (hk r h p hp))
termination_by structural h

theorem HoldT.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j)
    (ho : ∀ i o, C.own i o → C'.own i o) {t : Thunk} (h : HoldT C t) : HoldT C' t :=
  match h with
  | .ready h => .ready (HoldV.mono hi hb ho h)
  | .pending h => .pending (HoldF.mono hi hb ho h)
termination_by structural h

theorem HoldI.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j)
    (ho : ∀ i o, C.own i o → C'.own i o) {i : Instance} (h : HoldI C i) : HoldI C' i :=
  match h with
  | .mk hc hs => .mk (hi _ hc) (fun a ha => HoldT.mono hi hb ho (hs a ha))
termination_by structural h

theorem HoldF.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j)
    (ho : ∀ i o, C.own i o → C'.own i o) {Φ : Frame} (h : HoldF C Φ) : HoldF C' Φ :=
  match h with
  | .mk hO hI hs hc => .mk (ho _ _ hO) (HoldI.mono hi hb ho hI) (fun b h => HoldT.mono hi hb ho (hs b h))
      (fun k b h => hb _ _ _ _ (hc k b h))
termination_by structural h

end

theorem HoldO.mono {C C' : Check} (hi : ∀ i, C.inst i → C'.inst i)
    (hb : ∀ Φ op t j, C.bind Φ op t j → C'.bind Φ op t j)
    (ho : ∀ i o, C.own i o → C'.own i o) {o : Outcome} (h : HoldO C o) : HoldO C' o := by
  cases o with
  | val v => exact HoldV.mono hi hb ho h
  | violation => trivial

/-! ## Lemmas on the world -/

variable {C : Check}

theorem rigid_at {v : Value} (h : v.Rigid) : HoldV C v := by
  induction h with
  | scalar hv =>
    rename_i v
    cases v with
    | bool b => exact .bool b
    | num q => exact .num q
    | amt q m => exact .amt q m
    | radical x d => exact .radical x d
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

theorem sound_restrict {M : Memo} {rs : List Place}
    (hM : ∀ r ∈ rs, HoldF C r.frame → ∀ o', M r = some o' → HoldO C o') :
    SoundHold C (FrameHold.restrict M rs) := by
  intro r o h hF
  simp only [FrameHold.restrict] at h
  split at h
  · exact hM r (by assumption) hF o h
  · cases h

/-! ## The world below `κ` -/

section World

variable {w : World} {A : Annotations}

open QueryDepthW.Rank OutcomeChain

/-- What the induction gives below `κ`, for the check `C`: the outcomes and the elements of a good
place below `κ`, in a frame that satisfies `C`, satisfy `C`. -/
structure Below (w : World) (A : Annotations) (C : Check) (κ : Place) : Prop where
  out : ∀ {r : Place} {o : Outcome}, GoodP w A r → μ w A r < μ w A κ → HoldF C r.frame →
    MayOut w r o → HoldO C o
  elem : ∀ {r : Place} {t : Thunk}, GoodP w A r → μ w A r < μ w A κ → HoldF C r.frame →
    ElemFrom w r t → HoldT C t

/-- **What the rule of `π` asks of `C`**: the instance that an application, the rows of a `given` and
a supplied row make, the binders that `π` makes in its own frame (`list`, `pend`, as
`FrameHold.WorldCheck`), and the owner pairs of the members
that a name, a projection and a keyed operation read. -/
structure At (w : World) (C : Check) (π : Place) : Prop where
  app : ∀ f n args, π.expr = .apply f n args →
    MayOut w π (.val (.inst (.mk f (π.frame.instance.path ++ [.application n] ++
      π.frame.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 π.frame))))) →
    C.inst (.mk f (π.frame.instance.path ++ [.application n] ++
      π.frame.positions.map Segment.position) (args.map fun a => (a.1, Thunk.pending a.2 π.frame)))
  row : ∀ l fb D m dd n, π.expr = .given l fb →
    w.ctx.prog.definitions[π.frame.instance.definition]? = some D →
    D.member l = some m → (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) →
    π.frame.instance.argument l = none →
    w.ctx.req (π.frame.instance.path ++ [.label l]) = some (.rows n) →
    ∀ j < n, C.inst (.mk dd (π.frame.instance.path ++ [.label l, .position (j + 1)]) [])
  sup : ∀ l fb D m dd, π.expr = .given l fb → π.frame.instance.argument l = none →
    w.ctx.prog.definitions[π.frame.instance.definition]? = some D → D.member l = some m →
    (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) → w.Unsettled π.frame l m.ty →
    Key.rows (π.frame.keyOf l ++ [.position 0]) ≤ w.rowLimit →
    C.inst (.mk dd (π.frame.keyOf l ++ [.position 0]) [])
  list : ∀ l b v ts j t, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩ →
    MayOut w ⟨π.frame, l⟩ (.val v) → v.asList? = some ts → ts[j]? = some t →
      C.bind π.frame π.expr t (j + 1)
  pend : ∀ l b, π.expr.bodyOp? = some (l, b) → C.bind π.frame π.expr (.pending l π.frame) 0
  nm : ∀ l, π.expr = .name l → C.own π.frame.instance (some l)
  proj : ∀ e l ds ty j, π.expr = .project e l ds ty → MayOut w ⟨π.frame, e⟩ (.val (.inst j)) →
    C.own j (some l)
  key : ∀ l v ts, (π.expr = .unique l ∨ π.expr = .index l) → MayOut w ⟨π.frame, l⟩ (.val v) →
    v.asList? = some ts → ∀ t ∈ ts, ∀ j, ForceOut w t (.val (.inst j)) →
      ∀ D, w.ctx.prog.definitions[j.definition]? = some D → ∀ k ∈ D.key, C.own j (some k)

theorem Below.out' {κ r : Place} {o : Outcome} (O : Below w A C κ) (h : Lt w A κ r)
    (hm : MayOut w r o) (hF : HoldF C r.frame) : HoldO C o :=
  O.out h.1 h.2 hF hm

theorem Below.elem' {κ r : Place} {t : Thunk} (O : Below w A C κ) (h : Lt w A κ r)
    (ht : ElemFrom w r t) (hF : HoldF C r.frame) : HoldT C t :=
  O.elem h.1 h.2 hF ht

section Below

variable {κ : Place}

theorem force_below (O : Below w A C κ) {t : Thunk} {o : Outcome} (h : ForceOut w t o)
    (ht : HoldT C t) (hg : ∀ r ∈ t.reads, Lt w A κ r) : HoldO C o := by
  cases h with
  | ready =>
    cases ht with
    | ready hv => exact hv
  | pending hm =>
    exact O.out' (hg _ (by simp [Thunk.reads])) hm (pending_frame ht)

theorem keys_below (O : Below w A C κ) {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (h : KeysW w ts rs os)
    (hown : ∀ t ∈ ts, ∀ j, ForceOut w t (.val (.inst j)) →
      ∀ D, w.ctx.prog.definitions[j.definition]? = some D → ∀ k ∈ D.key, C.own j (some k)) :
    (∀ t ∈ ts, HoldT C t) → (∀ r ∈ rs, Lt w A κ r) →
    (∀ o ∈ os, HoldO C o) ∧ ∀ r ∈ rs, HoldF C r.frame :=
  match h with
  | .nil => fun _ _ => ⟨by simp, by simp⟩
  | @KeysW.cons _ t rest j ps rr oks os hf hp hl hk hr => fun ht hgr => by
    have hT := ht t (by simp)
    have hJ := HoldV.inst_inv (force_below O hf hT (fun r h => hgr r (by simp [h])))
    have hps := keyPlaces_sit hJ (hown t (by simp) j hf) hp
    have hrest := keys_below O hr (fun t' h => hown t' (by simp [h])) (fun t' h => ht t' (by simp [h]))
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
        have hg := hgr ps[n] (by simp [List.getElem_mem hn'])
        exact O.out' hg (hk n _ x hpn hxn') (hps _ (List.getElem_mem hn'))
      · exact hrest.1 x hx
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact reads_at hT r hr
        · exact hps r hr
      · exact hrest.2 r hr
  | @KeysW.none _ t rest o rr os hf hn hr => fun ht hgr => by
    have hT := ht t (by simp)
    have hrest := keys_below O hr (fun t' h => hown t' (by simp [h])) (fun t' h => ht t' (by simp [h]))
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

/-- A thunk forced in a restricted memo of outcomes of the world is forced in the world. -/
theorem forceOut_of_forces {M : Memo} {rs : List Place}
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces (FrameHold.restrict M rs) t rt o) : ForceOut w t o := by
  cases h with
  | ready => exact .ready
  | pending hm =>
    simp only [FrameHold.restrict] at hm
    split at hm
    · exact .pending (hr _ (by assumption) _ hm)
    · cases hm

/-- **A step of the world at a place `π` whose obligations hold**, with its reads below `κ`, keeps
`C`: its outcome, and the reads its outcome flows from. -/
theorem aStep_below (O : Below w A C κ) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : AStep w M π rs o) (hF : HoldF C π.frame) (hO : At w C π) (hgr : ∀ r ∈ rs, Lt w A κ r)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') :
    HoldO C o ∧ ∀ r ∈ rs, π.Flows r → HoldF C r.frame := by
  have hM : ∀ r ∈ rs, HoldF C r.frame → ∀ o', M r = some o' → HoldO C o' :=
    fun r h hFr o' hm => O.out (hgr r h).1 (hgr r h).2 hFr (hr r h o' hm)
  have hrM : ∀ r o', FrameHold.restrict M rs r = some o' → MayOut w r o' := by
    intro r o' hm
    simp only [FrameHold.restrict] at hm
    split at hm
    · exact hr r (by assumption) o' hm
    · cases hm
  have hmo : MayOut w π o := .step h hr
  cases h with
  | step hs hel hch hd =>
    obtain ⟨Φ, e⟩ := π
    exact step_hold (fun f n args he ho => hO.app f n args he (ho ▸ hmo))
      (fun l fb D m dd n he hD hm hT hb hreq j hj => hO.row l fb D m dd n he hD hm hT hb hreq j hj)
      (fun l b v ts hbo hm hv j t ht => hO.list l b v ts j t hbo (hch l b hbo) (hrM _ _ hm) hv ht)
      (fun l he => hO.nm l he)
      (fun e' l ds ty j he hm => hO.proj e' l ds ty j he (hrM _ _ hm))
      (fun l v ts hx hm hv t ht rt j hf _ D hD k hk => hO.key l v ts hx (hrM _ _ hm) hv t ht j
        (forceOut_of_forces hr hf) D hD k hk)
      (sound_restrict hM) hF (hs.congr (FrameHold.eqOn_restrict M rs))
  | supplied hb hD hm hs ho =>
    refine ⟨?_, by simp⟩
    cases ho with
    | shape => exact HoldO.raise _ _ _
    | rows hT hN =>
      refine HoldV.list fun t ht => ?_
      simp only [List.mem_singleton] at ht
      subst ht
      exact HoldT.ready (HoldV.inst (HoldI.mk (hO.sup _ _ _ _ _ rfl hb hD hm hT hs hN) (by simp)))
  | openReads hb _ _ _ _ _ _ =>
    exact ⟨HoldO.raise _ _ _, fun r _ hf => by simp [Place.Flows, hb] at hf⟩
  | member hj _ _ hM' =>
    have hJ := HoldV.inst_inv (O.out' (hgr _ (by simp)) hj hF)
    exact ⟨hM _ (by simp) (hJ.frame (hO.proj _ _ _ _ _ rfl hj)) _ hM',
      fun r _ hf => by simp [Place.Flows] at hf⟩
  | @head _ Φ l v t ts rt o hl hv hFo =>
    have hv' := HoldV.asList_inv (O.out' (hgr _ (by simp)) hl hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (FrameHold.eqOn_restrict M rt))
      (hv' t (by simp))
    exact ⟨hf.1, fun r _ hf' => by simp [Place.Flows] at hf'⟩
  | @tail _ Φ l v t ts rt o hl hv ht hFo =>
    have hv' := HoldV.asList_inv (O.out' (hgr _ (by simp)) hl hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_cons_of_mem _ hr))) (hFo.congr (FrameHold.eqOn_restrict M rt))
      (hv' t (List.mem_of_getLast? ht))
    exact ⟨hf.1, fun r _ hf' => by simp [Place.Flows] at hf'⟩
  | @found _ Φ l cond v ts k t rt o hl hv ht _ _ hFo _ =>
    have hv' := HoldV.asList_inv (O.out' (hgr _ (by simp)) hl hF) hv
    have hf := forces_sit (sound_restrict (C := C) (rs := rt)
      (fun r hr => hM r (List.mem_append_right _ hr))) (hFo.congr (FrameHold.eqOn_restrict M rt))
      (hv' t (List.mem_of_getElem? ht))
    exact ⟨hf.1, fun r _ hf' => by simp [Place.Flows] at hf'⟩
  | keys hx hl hv hK ho =>
    have hv' := HoldV.asList_inv (O.out' (hgr _ (by simp)) hl hF) hv
    have hk := keys_below O hK (fun t ht j hj D hD k hk => hO.key _ _ _ (by
        rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact Or.inl rfl
        · exact Or.inr rfl) hl hv t ht j hj D hD k hk) hv'
      (fun r hr => hgr r (List.mem_cons_of_mem _ hr))
    refine ⟨strict_sit ho hk.1 (fun vs hvs hf => keyedOut_sit hvs hf), ?_⟩
    intro r hr _
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hF
    · exact hk.2 r hr

/-- **The outcomes of a good place `κ` in a frame that satisfies `C` satisfy `C`**, from what holds
below it, when the obligations of `κ` hold. -/
theorem mayOut_below (hR : RankedWorld w A) (O : Below w A C κ) (hg : GoodP w A κ)
    (hF : HoldF C κ.frame) (hO : At w C κ) {o : Outcome} (h : MayOut w κ o) : HoldO C o := by
  cases h with
  | step hA hr =>
    exact (aStep_below O hA hF hO (fun r h => hR.step hg hA hr r h) hr).1
  | free _ _ hv => exact rigid_out hv
  | split _ _ _ hv => exact rigid_out hv
  | opened _ _ _ _ hv => exact rigid_out hv
  | unknown _ hv => exact rigid_out hv
  | element hk ht ho =>
    have hl := hR.element hg hk
    have hT := O.elem hl.1 hl.2 (pending_frame (bound_frame hF hk)) ht
    exact force_below O ho hT (elem_lt hR hl ht)
  | pick hx _ _ ht ho =>
    have hl := hR.operand hg (Or.inr (Or.inl hx))
    have hT := O.elem hl.1 hl.2 hF ht
    exact force_below O ho hT (elem_lt hR hl ht)
  | pickFree _ _ _ hv => exact rigid_out hv
  | product _ _ ho =>
    have hb := hR.body hg (rfl : (Expr.product _ _).bodyOp? = some (_, _))
    exact O.out hb.1 hb.2 (HoldF.extend hF (HoldT.pending hF) (hO.pend _ _ rfl)) ho
  | changing _ _ hv => exact rigid_out hv

/-- **The places that a good place `κ` reads and its outcome flows from are in frames that satisfy
`C`.** -/
theorem mayRead_below (hR : RankedWorld w A) (O : Below w A C κ) (hg : GoodP w A κ)
    (hF : HoldF C κ.frame) (hO : At w C κ) {ρ : Place} (h : MayRead' w κ ρ) (hf : κ.Flows ρ) :
    HoldF C ρ.frame := by
  cases h with
  | step hA hr hρ =>
    exact (aStep_below O hA hF hO (fun r h => hR.step hg hA hr r h) hr).2 _ hρ hf
  | listOf _ _ => exact hF
  | body hb _ _ => exact HoldF.extend hF (HoldT.pending hF) (hO.pend _ _ hb)
  | element hk ht =>
    have hl := hR.element hg hk
    exact pending_frame (O.elem hl.1 hl.2 (pending_frame (bound_frame hF hk)) ht)
  | pick hx _ _ ht =>
    have hl := hR.operand hg (Or.inr (Or.inl hx))
    exact pending_frame (O.elem hl.1 hl.2 hF ht)
  | keyElem hx _ _ ht =>
    have hl := hR.operand hg (Or.inr (Or.inr hx))
    exact pending_frame (O.elem hl.1 hl.2 hF ht)
  | keyPlace hx _ _ _ _ _ _ =>
    rcases hx with rfl | rfl
    · simp [Place.Flows] at hf
    · simp only [Place.Flows] at hf
      subst hf
      exact hF
  | supplied hb _ _ _ _ _ _ _ => simp [Place.Flows, hb] at hf

/-- **The elements of a good place `κ` in a frame that satisfies `C` satisfy `C`.** -/
theorem elem_below (hR : RankedWorld w A) (O : Below w A C κ) (hg : GoodP w A κ)
    (hF : HoldF C κ.frame) (hO : At w C κ) {t : Thunk} (h : ElemFrom w κ t) : HoldT C t := by
  cases h with
  | list hm hv ht => exact HoldV.asList_inv (mayOut_below hR O hg hF hO hm) hv _ ht
  | map _ _ => exact HoldT.pending (HoldF.extend hF (HoldT.pending hF) (hO.pend _ _ rfl))
  | pass hr hf ht =>
    have hl := hR.read hg hr
    exact O.elem hl.1 hl.2 (mayRead_below hR O hg hF hO hr hf) ht
  | member hj _ _ hr ht =>
    have hp := hR.project hg
    have hJ := HoldV.inst_inv (O.out hp.1 hp.2 hF hj)
    have hl := hR.read hg hr
    exact O.elem hl.1 hl.2 (hJ.frame (hO.proj _ _ _ _ _ rfl hj)) ht
  | picked hx h₁ hp hl ht =>
    have hl' := hR.operand hg (Or.inr (Or.inl hx))
    have hΨ := pending_frame (O.elem hl'.1 hl'.2 hF hl)
    have hr := hR.read hg (ElemReads.picked_read hx h₁ hp hl)
    exact O.elem hr.1 hr.2 hΨ ht
  | @head Φ l e Ψ v ts o t hl hv ho ht =>
    have hl' := hR.operand hg (Or.inr (Or.inl rfl))
    have hv' := HoldV.asList_inv (O.out hl'.1 hl'.2 hF hl) hv
    have hr := hR.read hg (ElemReads.head_read hl hv ho).2
    exact O.elem hr.1 hr.2 (pending_frame (hv' (.pending e Ψ) (by simp))) ht
  | tail hl hv hlt ho ht =>
    have hl' := hR.operand hg (Or.inr (Or.inl rfl))
    have hv' := HoldV.asList_inv (O.out hl'.1 hl'.2 hF hl) hv
    have hr := hR.read hg (ElemReads.tail_read hl hv hlt ho).2
    exact O.elem hr.1 hr.2 (pending_frame (hv' _ (List.mem_of_getLast? hlt))) ht
  | found hl hv hk hf hc hch ho ht =>
    have hrs := hR.step hg (ElemReads.found_aStep hl hv hk hf hc hch)
      (ElemReads.single_reads ho _)
    have hv' := HoldV.asList_inv (O.out' (hrs _ (by simp)) hl hF) hv
    exact O.elem' (hrs _ (by simp)) ht (pending_frame (hv' _ (List.mem_of_getElem? hk)))
  | fallback hb hr ho ht =>
    have hl := hR.read hg (ElemReads.fallback_read hb hr ho)
    exact O.elem hl.1 hl.2 hF ht

end Below

end World

end FrameOwn

end Lemma.Ir
