module
public import Proofs.QueryOutcomeFrameOwnBelow
public import Proofs.QueryOutcomeChainPin

/-! Step (3): **the check of a place with owners** (`OutcomeSib.relCheck`)
and its transfer, toward `ChainSibling`.

For a place `κ`, a base check `B` (a `FrameHold.Check` that the world keeps, such as `madeXC`) and a
rank part `Rk`, `relCheck B Rk κ` asks:

- of an instance `J`: `B.inst J`, and for every application `X` that made an instance on the path of
  `J` (`X.path` a prefix of `J.path`) in a frame `M` (`MakerOf`): every level of `M` is below `κ`, made
  by `κ` or held by the frame of `κ` (`LevelsBelow`), and the owner pair of `M` is `OwnOK` for `κ`; or
  `X` is on the path of an instance held by the frame of `κ` (`AncHeld`);
- of a binder: `B.bind` and the check of the levels below `κ` (`OutcomeChain.belowCheck`);
- of the owner pair `(i, o)` of a frame (`OwnOK`): `Rk κ i o` (the member is read from above, by rank),
  or the frame of `κ` holds a frame with that owner pair or an instance made on its path by an
  application in a frame with that owner pair (`HeldOwn`).

"Held by the frame of `κ`" is stated as the failure of a check on that frame (`avoidI`, `avoidO`), so it
covers every part of the frame. The frame of a good place satisfies its own check (`self_hold`), and the
check of a place `r` below `κ`, in a frame of `r` that satisfies the check of `κ`, gives the check of `κ`
(`transfer`), for a rank part that goes up along `μ` (`RkUp`). By strong induction on `μ`
(`below_all`), the outcomes and the elements of every good place satisfy its check, given the
obligations of the rules (`FrameOwn.At`) at every good place whose frame satisfies `B`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeSib

open FrameOwn

/-! ## Checks of `FrameHold` as checks of `FrameOwn`, and conjunctions -/

/-- A check of `FrameHold` as a check of `FrameOwn` that asks nothing of the owners. -/
def lift (C : FrameHold.Check) : FrameOwn.Check := ⟨C.inst, C.bind, fun _ _ => True⟩

/-- A check of `FrameOwn` without its owners. -/
def forget (C : FrameOwn.Check) : FrameHold.Check := ⟨C.inst, C.bind⟩

/-- Both checks. -/
def andC (C₁ C₂ : FrameOwn.Check) : FrameOwn.Check :=
  ⟨fun i => C₁.inst i ∧ C₂.inst i, fun Φ op t j => C₁.bind Φ op t j ∧ C₂.bind Φ op t j,
    fun i o => C₁.own i o ∧ C₂.own i o⟩

mutual

theorem liftV {C : FrameHold.Check} {v : Value} (h : FrameHold.HoldV C v) : HoldV (lift C) v :=
  match h with
  | .bool b => .bool b
  | .num q => .num q
  | .amt q m => .amt q m
  | .radical x d => .radical x d
  | .text s => .text s
  | .range ha hb => .range (liftV ha) (liftV hb)
  | .list hs => .list fun t ht => liftT (hs t ht)
  | .inst h => .inst (liftI h)
  | .keyed hr hk => .keyed (fun r h => liftI (hr r h)) (fun r h p hp => liftV (hk r h p hp))
termination_by structural h

theorem liftT {C : FrameHold.Check} {t : Thunk} (h : FrameHold.HoldT C t) : HoldT (lift C) t :=
  match h with
  | .ready h => .ready (liftV h)
  | .pending h => .pending (liftF h)
termination_by structural h

theorem liftI {C : FrameHold.Check} {i : Instance} (h : FrameHold.HoldI C i) : HoldI (lift C) i :=
  match h with
  | .mk hc hs => .mk hc (fun a ha => liftT (hs a ha))
termination_by structural h

theorem liftF {C : FrameHold.Check} {Φ : Frame} (h : FrameHold.HoldF C Φ) : HoldF (lift C) Φ :=
  match h with
  | .mk hI hs hc => .mk trivial (liftI hI) (fun b h => liftT (hs b h)) hc
termination_by structural h

end

mutual

theorem forgetV {C : FrameOwn.Check} {v : Value} (h : HoldV C v) : FrameHold.HoldV (forget C) v :=
  match h with
  | .bool b => .bool b
  | .num q => .num q
  | .amt q m => .amt q m
  | .radical x d => .radical x d
  | .text s => .text s
  | .range ha hb => .range (forgetV ha) (forgetV hb)
  | .list hs => .list fun t ht => forgetT (hs t ht)
  | .inst h => .inst (forgetI h)
  | .keyed hr hk => .keyed (fun r h => forgetI (hr r h)) (fun r h p hp => forgetV (hk r h p hp))
termination_by structural h

theorem forgetT {C : FrameOwn.Check} {t : Thunk} (h : HoldT C t) : FrameHold.HoldT (forget C) t :=
  match h with
  | .ready h => .ready (forgetV h)
  | .pending h => .pending (forgetF h)
termination_by structural h

theorem forgetI {C : FrameOwn.Check} {i : Instance} (h : HoldI C i) : FrameHold.HoldI (forget C) i :=
  match h with
  | .mk hc hs => .mk hc (fun a ha => forgetT (hs a ha))
termination_by structural h

theorem forgetF {C : FrameOwn.Check} {Φ : Frame} (h : HoldF C Φ) : FrameHold.HoldF (forget C) Φ :=
  match h with
  | .mk _ hI hs hc => .mk (forgetI hI) (fun b h => forgetT (hs b h)) hc
termination_by structural h

end

mutual

theorem andV {C₁ C₂ : FrameOwn.Check} {v : Value} (h₁ : HoldV C₁ v) (h₂ : HoldV C₂ v) :
    HoldV (andC C₁ C₂) v :=
  match h₁ with
  | .bool b => .bool b
  | .num q => .num q
  | .amt q m => .amt q m
  | .radical x d => .radical x d
  | .text s => .text s
  | .range ha hb => by
    obtain ⟨ha', hb'⟩ := h₂.range_inv
    exact .range (andV ha ha') (andV hb hb')
  | .list hs => .list fun t ht => andT (hs t ht) (h₂.list_inv t ht)
  | .inst h => .inst (andI h h₂.inst_inv)
  | .keyed hr hk => by
    obtain ⟨hr', hk'⟩ := h₂.keyed_inv
    exact .keyed (fun r h => andI (hr r h) (hr' r h)) (fun r h p hp => andV (hk r h p hp) (hk' r h p hp))
termination_by structural h₁

theorem andT {C₁ C₂ : FrameOwn.Check} {t : Thunk} (h₁ : HoldT C₁ t) (h₂ : HoldT C₂ t) :
    HoldT (andC C₁ C₂) t :=
  match h₁ with
  | .ready h => by
    cases h₂ with
    | ready h' => exact .ready (andV h h')
  | .pending h => .pending (andF h (pending_frame h₂))
termination_by structural h₁

theorem andI {C₁ C₂ : FrameOwn.Check} {i : Instance} (h₁ : HoldI C₁ i) (h₂ : HoldI C₂ i) :
    HoldI (andC C₁ C₂) i :=
  match h₁ with
  | .mk hc hs => by
    cases h₂ with
    | mk hc' hs' => exact .mk ⟨hc, hc'⟩ (fun a ha => andT (hs a ha) (hs' a ha))
termination_by structural h₁

theorem andF {C₁ C₂ : FrameOwn.Check} {Φ : Frame} (h₁ : HoldF C₁ Φ) (h₂ : HoldF C₂ Φ) :
    HoldF (andC C₁ C₂) Φ :=
  match h₁ with
  | .mk ho hI hs hc => by
    cases h₂ with
    | mk ho' hI' hs' hc' =>
      exact .mk ⟨ho, ho'⟩ (andI hI hI') (fun b h => andT (hs b h) (hs' b h))
        (fun k b h => ⟨hc k b h, hc' k b h⟩)
termination_by structural h₁

end

/-! ## Held by a frame -/

section Held

variable (w : World) (A : Annotations) (Src : Place → Value → Prop)

/-- **`M` is the frame of an application that made `X`**, a good place, whose binders are elements
of sources (`IdxS`) and whose instance is made (`MadeX`). -/
def MakerOf (X : Instance) (M : Frame) : Prop :=
  ∃ f n args, X = OutcomeChain.appInstW M f n args ∧ GoodP w A ⟨M, .apply f n args⟩ ∧
    OutcomeChain.IdxS Src M ∧ OutcomeChain.MadeX w A Src M.instance

/-- `X`, made in `M`, is on the path of `J`. -/
def Anc (X : Instance) (M : Frame) (J : Instance) : Prop := MakerOf w A Src X M ∧ X.path <+: J.path

/-- No instance on whose path `X` is. -/
def avoidI (X : Instance) : FrameOwn.Check :=
  ⟨fun J => ¬ X.path <+: J.path, fun _ _ _ _ => True, fun _ _ => True⟩

/-- No frame with the owner pair `(i, o)`, and no instance on whose path an application in a frame
with that owner pair made an instance. -/
def avoidO (i : Instance) (o : Option Nat) : FrameOwn.Check :=
  ⟨fun J => ∀ X M, Anc w A Src X M J → ¬ (M.instance = i ∧ M.owner = o), fun _ _ _ _ => True,
    fun i' o' => ¬ (i' = i ∧ o' = o)⟩

/-- **`X` is on the path of an instance held by the frame of `κ`.** -/
def AncHeld (κ : Place) (X : Instance) : Prop := ¬ HoldF (avoidI X) κ.frame

/-- **The frame of `κ` holds a frame with the owner pair `(i, o)`, or an instance made on its path in
such a frame.** -/
def HeldOwn (κ : Place) (i : Instance) (o : Option Nat) : Prop :=
  ¬ HoldF (avoidO w A Src i o) κ.frame

/-- The owner pair `(i, o)` is fine for `κ`: `Rk`, or held by its frame. -/
def OwnOK (Rk : Place → Instance → Option Nat → Prop) (κ : Place) (i : Instance) (o : Option Nat) :
    Prop :=
  Rk κ i o ∨ HeldOwn w A Src κ i o

/-- **The check of `κ`** with the base check `B` and the rank part `Rk`; the makers of the
applications (`MakerOf`) are those of the world `wm` (in the widening world, the makers of
the accepting world, for the binders of the entry frames of the accepting world). -/
def relCheck (wm : World) (B : FrameHold.Check) (Rk : Place → Instance → Option Nat → Prop)
    (κ : Place) : FrameOwn.Check :=
  ⟨fun J => B.inst J ∧ ∀ X M, Anc wm A Src X M J →
      (OutcomeChain.LevelsBelow w A κ M ∧ OwnOK wm A Src Rk κ M.instance M.owner) ∨ AncHeld κ X,
    fun Φ op t j => B.bind Φ op t j ∧ (OutcomeChain.belowCheck w A κ).bind Φ op t j,
    OwnOK wm A Src Rk κ⟩

/-- What a frame `K` holds: every instance on whose path `X` is gives `¬ avoidI X`, every owner pair
gives `¬ avoidO`. -/
def DK (K : Frame) : FrameOwn.Check :=
  ⟨fun J => ∀ X : Instance, X.path <+: J.path → ¬ HoldF (avoidI X) K, fun _ _ _ _ => True,
    fun i o => ¬ HoldF (avoidO w A Src i o) K⟩

end Held

section Self

variable {w wm : World} {A : Annotations} {Src : Place → Value → Prop}

mutual

theorem subT (K : Frame) (t : Thunk) (h : ∀ C, HoldF C K → HoldT C t) :
    HoldT (DK w A Src K) t :=
  match t with
  | .ready v => .ready (subV K v fun C hC => by cases h C hC with | ready h => exact h)
  | .pending e Ψ => .pending (subF K Ψ fun C hC => pending_frame (h C hC))
termination_by sizeOf t
decreasing_by
  · exact OutcomeChain.sizeOf_ready v
  · exact OutcomeChain.sizeOf_pending_frame e Ψ

theorem subV (K : Frame) (v : Value) (h : ∀ C, HoldF C K → HoldV C v) :
    HoldV (DK w A Src K) v :=
  match v with
  | .bool b => .bool b
  | .num q => .num q
  | .amt q m => .amt q m
  | .radical x d => .radical x d
  | .text s => .text s
  | .range a b => .range (subV K a fun C hC => (h C hC).range_inv.1)
      (subV K b fun C hC => (h C hC).range_inv.2)
  | .list ts => .list fun t ht => subT K t fun C hC => (h C hC).list_inv t ht
  | .inst i => .inst (subI K i fun C hC => (h C hC).inst_inv)
  | .keyed rows => .keyed (fun r hr => subI K r.1 fun C hC => (h C hC).keyed_inv.1 r hr)
      (fun r hr x hx => subV K x fun C hC => (h C hC).keyed_inv.2 r hr x hx)
termination_by sizeOf v
decreasing_by
  · exact OutcomeChain.sizeOf_range_lo a b
  · exact OutcomeChain.sizeOf_range_hi a b
  · exact OutcomeChain.sizeOf_list_mem ht
  · exact OutcomeChain.sizeOf_inst_val i
  · exact OutcomeChain.sizeOf_row_mem hr
  · exact OutcomeChain.sizeOf_key_mem hr hx

theorem subI (K : Frame) (i : Instance) (h : ∀ C, HoldF C K → HoldI C i) :
    HoldI (DK w A Src K) i :=
  match i with
  | .mk d p args => .mk (fun X hX hK => (h _ hK).holds hX)
      (fun a ha => subT K a.2 fun C hC => by cases h C hC with | mk _ hs => exact hs a ha)
termination_by sizeOf i
decreasing_by exact QueryDepth.sizeOf_arg_lt ha

theorem subF (K : Frame) (Ψ : Frame) (h : ∀ C, HoldF C K → HoldF C Ψ) :
    HoldF (DK w A Src K) Ψ :=
  match Ψ with
  | .mk i bs o => .mk (fun hK => (h _ hK).owns ⟨rfl, rfl⟩) (subI K i fun C hC => (h C hC).instance')
      (fun b hb => subT K b.1.1 fun C hC => (h C hC).bound b hb) (fun _ _ _ => trivial)
termination_by sizeOf Ψ
decreasing_by
  · exact QueryDepth.sizeOf_inst_lt (.mk i bs o)
  · exact QueryDepth.sizeOf_bound_lt (Φ := .mk i bs o) hb

end

/-- **The frame of a good place satisfies its own check**, when it satisfies the base check. -/
theorem self_hold {B : FrameHold.Check} {Rk : Place → Instance → Option Nat → Prop} {κ : Place}
    (hg : GoodP w A κ) (hB : FrameHold.HoldF B κ.frame) :
    HoldF (relCheck w A Src wm B Rk κ) κ.frame := by
  have h := andF (liftF hB) (andF (liftF (OutcomeChain.self_hold hg)) (subF (w := wm) (A := A)
    (Src := Src) κ.frame κ.frame fun _ h => h))
  refine HoldF.mono ?_ ?_ ?_ h
  · intro J ⟨h1, _, h3⟩
    exact ⟨h1, fun X M hA => Or.inr (h3 X hA.2)⟩
  · intro Φ op t j ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · intro i o ⟨_, _, h3⟩
    exact Or.inr h3

end Self

/-! ## From the check of a place below to the check of `κ` -/

section Transfer

variable {w wm : World} {A : Annotations} {Src : Place → Value → Prop} {B : FrameHold.Check}
  {Rk : Place → Instance → Option Nat → Prop}

/-- An application held on a path by the frame of `κ`, made in a frame with the owner pair `(i, o)`,
is held as that owner pair. -/
theorem heldOwn_of_ancHeld {κ : Place} {X : Instance} {M : Frame} {i : Instance} {o : Option Nat}
    (hm : MakerOf wm A Src X M) (hi : M.instance = i) (ho : M.owner = o) (h : AncHeld κ X) :
    HeldOwn wm A Src κ i o := by
  intro hK
  apply h
  refine HoldF.mono ?_ (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) hK
  intro J hJ hX
  exact hJ X M ⟨hm, hX⟩ ⟨hi, ho⟩

/-- The base check and the levels below `κ` of a frame that satisfies the check of `κ`. -/
theorem base_of {κ : Place} {Φ : Frame} (hF : HoldF (relCheck w A Src wm B Rk κ) Φ) :
    FrameHold.HoldF B Φ ∧ FrameHold.HoldF (OutcomeChain.belowCheck w A κ) Φ :=
  ⟨OutcomeChain.HoldF.mono (C := forget (relCheck w A Src wm B Rk κ)) (C' := B) (fun _ h => h.1)
      (fun _ _ _ _ h => h.1) (forgetF hF),
    OutcomeChain.HoldF.mono (C := forget (relCheck w A Src wm B Rk κ))
      (C' := OutcomeChain.belowCheck w A κ) (fun _ _ => trivial) (fun _ _ _ _ h => h.2) (forgetF hF)⟩

theorem own_transfer {r κ : Place} (hRk : ∀ i o, Rk r i o → Rk κ i o)
    (hF : HoldF (relCheck w A Src wm B Rk κ) r.frame) {i : Instance} {o : Option Nat}
    (h : OwnOK wm A Src Rk r i o) : OwnOK wm A Src Rk κ i o := by
  rcases h with h | h
  · exact Or.inl (hRk i o h)
  · by_contra hn
    apply h
    refine HoldF.mono ?_ (fun _ _ _ _ _ => trivial) ?_ hF
    · intro J ⟨_, hJ⟩ X M hA ⟨hi, ho⟩
      rcases hJ X M hA with ⟨_, hok⟩ | hh
      · subst hi ho
        exact hn hok
      · exact hn (Or.inr (heldOwn_of_ancHeld hA.1 hi ho hh))
    · intro i' o' hok ⟨hi, ho⟩
      subst hi ho
      exact hn hok

theorem levels_transfer {r κ : Place} {M : Frame} (hlt : μ w A r < μ w A κ)
    (hF : FrameHold.HoldF (OutcomeChain.belowCheck w A κ) r.frame)
    (h : OutcomeChain.LevelsBelow w A r M) : OutcomeChain.LevelsBelow w A κ M :=
  fun ys β op R hb => OutcomeChain.bind_transfer hlt hF _ op β.1 β.2 (h ys β op R hb)

/-- **The check of a place `r` below `κ` gives the check of `κ`, in a frame of `r` that satisfies the
check of `κ`**, when the rank part goes up from `r` to `κ`. -/
theorem transfer {r κ : Place} (hlt : μ w A r < μ w A κ) (hRk : ∀ i o, Rk r i o → Rk κ i o)
    (hF : HoldF (relCheck w A Src wm B Rk κ) r.frame) :
    (∀ J, (relCheck w A Src wm B Rk r).inst J → (relCheck w A Src wm B Rk κ).inst J) ∧
    (∀ Φ op t j, (relCheck w A Src wm B Rk r).bind Φ op t j → (relCheck w A Src wm B Rk κ).bind Φ op t j) ∧
    (∀ i o, (relCheck w A Src wm B Rk r).own i o → (relCheck w A Src wm B Rk κ).own i o) := by
  have hb := (base_of hF).2
  refine ⟨?_, ?_, fun i o h => own_transfer hRk hF h⟩
  · intro J ⟨hbJ, hJ⟩
    refine ⟨hbJ, fun X M hA => ?_⟩
    rcases hJ X M hA with ⟨hl, hok⟩ | hh
    · exact Or.inl ⟨levels_transfer hlt hb hl, own_transfer hRk hF hok⟩
    · by_cases hk : AncHeld κ X
      · exact Or.inr hk
      by_cases hlo : OutcomeChain.LevelsBelow w A κ M ∧ OwnOK wm A Src Rk κ M.instance M.owner
      · exact Or.inl hlo
      exfalso
      apply hh
      refine HoldF.mono ?_ (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) hF
      intro J' ⟨_, hJ'⟩ hX
      rcases hJ' X M ⟨hA.1, hX⟩ with h | h
      · exact hlo h
      · exact hk h
  · intro Φ op t j h
    exact ⟨h.1, OutcomeChain.bind_transfer hlt hb Φ op t j h.2⟩

end Transfer

/-! ## The induction on `μ` -/

section All

variable {w wm : World} {A : Annotations} {Src : Place → Value → Prop} {B : FrameHold.Check}
  {Rk : Place → Instance → Option Nat → Prop}

/-- **The outcomes and the elements of every good place whose frame satisfies the base check satisfy
its check**, given the obligations of the rules at every such place and a rank part that goes up
along `μ`. -/
theorem below_all (hR : QueryDepthW.Rank.RankedWorld w A)
    (hRk : ∀ {r κ : Place} {i : Instance} {o : Option Nat}, GoodP w A r → μ w A r < μ w A κ →
      Rk r i o → Rk κ i o)
    (hAt : ∀ κ, GoodP w A κ → FrameHold.HoldF B κ.frame → FrameOwn.At w (relCheck w A Src wm B Rk κ) κ)
    (κ : Place) : GoodP w A κ → FrameHold.HoldF B κ.frame →
      (∀ o, MayOut w κ o → HoldO (relCheck w A Src wm B Rk κ) o) ∧
      (∀ t, ElemFrom w κ t → HoldT (relCheck w A Src wm B Rk κ) t) := by
  induction κ using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | _ κ ih =>
  intro hg hB
  have hF := self_hold (Rk := Rk) (Src := Src) (wm := wm) hg hB
  have O : Below w A (relCheck w A Src wm B Rk κ) κ :=
    { out := fun {r o} hgr hlt hFr ho => by
        obtain ⟨t1, t2, t3⟩ := transfer hlt (fun i o => hRk hgr hlt) hFr
        exact HoldO.mono t1 t2 t3 ((ih r hlt hgr (base_of hFr).1).1 o ho)
      elem := fun {r t} hgr hlt hFr ht => by
        obtain ⟨t1, t2, t3⟩ := transfer hlt (fun i o => hRk hgr hlt) hFr
        exact HoldT.mono t1 t2 t3 ((ih r hlt hgr (base_of hFr).1).2 t ht) }
  exact ⟨fun o ho => mayOut_below hR O hg hF (hAt κ hg hB) ho,
    fun t ht => elem_below hR O hg hF (hAt κ hg hB) ht⟩

end All

end OutcomeSib

end Lemma.Ir
