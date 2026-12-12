module
public import Proofs.Query.RoomCountLegit
public import Proofs.QueryOutcomeChainReachHold
public import Proofs.QueryRankStepIterBase
public import Proofs.QueryRankStepRead
public import Proofs.QueryRank
public import Proofs.QueryRoomCount
public import Proofs.QueryRecord

/-! Layer 9 of the room (route B), G14, the first items of lc-run-7's order: **the frames of the
places the run ensures are legit** (`ens_legit`), the swap of a root keeps a legit frame
(`legit_swap`, `canon_legit`), the frame of an entry of `total` is legit in the widening world
(`entry_legit_widening`), and **`liftF` keeps legit frames apart** when each binder at the position
`0` is over a list that may change (`liftF_inj`, with `ZeroCh`).

- The swap (`legit_swap`): as `OutcomeChain.prov_swap`, by `FrameHold.hold_rF`; a list that does
  not change does not change renamed (`Ren.noChange_ren`), its value is renamed (`Ren.mayOut_ren`),
  and so is each element (`Ren.asList_rV`).
- The entry (`entry_legit_widening`): as `ReachHold.entry_holdI`, by `placedIn_holdF`; a binder of
  the answer at the position `j + 1` is the element `j` of the value of an entry of the answer at its
  list place, an outcome of the widening world (`entries_mayOut_widening`), whose list does not
  change there (a value has no `present` source, `not_mayBePresent_total`, and a place that changes
  may have one, `Fix.fix_changes`).
- The run (`ens_legit`): every place of `Ens` is good and in a legit frame, from a good entry in a
  legit frame: a step of B3a's `Step` (`StepOwn` is one, `stepOwn_step`) by `step_props`,
  `canon_legit`, `demands_holdF`, `walk_holdF`, `hold_mayRead`; an element rule (`ElemSrc`) by the
  ranking (`RankedWorld`, `RKR.project_lt`, `RKI.body_pos`, `fallback_good`), `hold_elem`,
  `hold_mayOut` and `legit_cond'`; a place of the global walk (`GWalk`) by `chain_good`,
  `RKP.app_good`, `member_good`, `hold_aInst`, and for the size of a unit a global read
  (`OpenRead`) of the open `given`; a need of `must` (`MustStep`) by `mustNeeds_props`,
  `mustNeeds_holdF`.
- `liftF` (`liftF_inj`): two legit frames with the same lift are one when every binder at the
  position `0` is over a list that changes (`ZeroCh`): the lift moves only the position `0` to `1`,
  and a legit binder at the position `1` is over a list that does not change.
- `ZeroCh` (`zeroCh_of_legit`): a legit binder at the position `0` is over a list that may have a
  `present` source (`FrameHold.WorldCheck.pend` gives it, as the three rules that make such a binder
  do: `MayOut.product`, `ElemFrom.map`, `MayRead'.body`), and its list place is good (`GoodB.zero`),
  so it changes at the fixpoint (`changes_widening`, `changes_accepting`). So `liftP` is injective
  on the table of a run (`ids_liftP_injOn`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.FrameHold Lemma.Ir.Demand Lemma.Ir.Ren Lemma.Ir.QueryDepthW
  Lemma.Ir.QueryDepthW.Rank Lemma.Ir.Room

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}

/-! ## Checks that the run keeps -/

/-- What the closure of the run asks of a check `C` of the frames: the world keeps it, the swap of
a root for a root of its class keeps a frame that holds only keys below the root, and a condition of
`find` (`ElemSrc.cond`) extends a frame that satisfies it to one that does. -/
structure Keeps (w : World) (A : Annotations) (C : Check) : Prop where
  world : WorldCheck w A C
  swap : ∀ {R R' : Key} {dd : Nat}, OneClass w R R' dd → ∀ {Φ : Frame}, HoldF C Φ →
    oF (Below R R) Φ → HoldF C (rF (swapK R R') Φ)
  cond : ∀ {Φ : Frame} {l c : Expr} {v : Value} {ts : List Thunk} {k : Nat} {t : Thunk},
    GoodP w A ⟨Φ, l⟩ → HoldF C Φ → ¬ w.Changes ⟨Φ, l⟩ → MayOut w ⟨Φ, l⟩ (.val v) →
    v.asList? = some ts → ts[k]? = some t → HoldF C (Φ.extend (.find l c) t (k + 1))

/-- **A legit binder in a frame below the root `R` or `R'` of one class is legit renamed.** -/
theorem legitBind_swap (E : Env w A L) {R R' : Key} {dd : Nat} (hO : OneClass w R R' dd)
    {Ψ : Frame} {op : Expr} {t : Thunk} {j : Nat} (hc : LegitBind w Ψ op t j)
    (hΨ : oF (Below R R') Ψ) :
    LegitBind w (rF (swapK R R') Ψ) op (rT (swapK R R') t) j := by
  have hW := E.wlaws hO
  obtain ⟨l, b, hb, h⟩ := hc
  refine ⟨l, b, hb, ?_⟩
  rcases h with ⟨rfl, rfl, hm⟩ | ⟨j', rfl, hch, v, ts, hm, hv, ht⟩
  · exact Or.inl ⟨rfl, by simp, mayBePresent_ren hW (π := ⟨Ψ, l⟩) hΨ hm⟩
  · refine Or.inr ⟨j', rfl, noChange_ren hW hΨ hch, rV (swapK R R') v,
      ts.map (rT (swapK R R')), ?_, ?_, ?_⟩
    · have := (mayOut_ren hW hm (π := ⟨Ψ, l⟩) hΨ).2
      simpa using this
    · rw [asList_rV, hv]
      rfl
    · rw [List.getElem?_map, ht]
      rfl

/-- **The swap of a root for a root of its class keeps a legit frame** that holds only keys below
the root. -/
theorem legit_swap (E : Env w A L) {R R' : Key} {dd : Nat} (hO : OneClass w R R' dd) {Φ : Frame}
    (hF : HoldF (Legit w) Φ) (ho : oF (Below R R) Φ) :
    HoldF (Legit w) (rF (swapK R R') Φ) :=
  Lemma.Ir.FrameHold.hold_rF (K := Below R R') (fun _ _ _ => trivial)
    (fun _ _ _ _ hc hΨ _ => legitBind_swap E hO hc hΨ) hF
    (oF_mono (fun _ hk => hk.elim Or.inl Or.inl) ho)

/-- **The run keeps `Legit`.** -/
theorem keeps_legit (E : Env w A L) : Keeps w A (Legit w) where
  world := worldCheck_legit
  swap hO _ hF ho := legit_swap E hO hF ho
  cond hg hF hch hl hv hk := legit_cond' E.ranked hg hF hch hl hv hk

section Generic

variable {C : Check}

/-- Meeting a root keeps a frame that satisfies a check the run keeps. -/
theorem next_hold (K : Keeps w A C) (hch : ClassChoice w ch) {R : Key} {π : Place}
    (hr : ch R ≠ R → ∃ dd, IsRoot w R dd) (hb : ch R ≠ R → oP (Below R R) π)
    (hF : HoldF C π.frame) : HoldF C (next ch R π).frame := by
  by_cases he : ch R = R
  · rw [next_self he]
    exact hF
  · rw [next_swap he]
    obtain ⟨dd, hR⟩ := hr he
    exact K.swap (hch.rep R dd hR) hF (hb he)

/-- **Canonicalizing keeps a frame that satisfies a check the run keeps.** -/
theorem canon_hold (K : Keeps w A C) (hch : ClassChoice w ch) {s : Nat} {π π' : Place}
    (h : Canon w ch s π π') (hF : HoldF C π.frame) : HoldF C π'.frame := by
  induction h with
  | stop => exact hF
  | swap _ _ hr hb _ ih => exact ih (next_hold K hch hr hb hF)

end Generic

/-- Meeting a root keeps a legit frame. -/
theorem next_legit (E : Env w A L) (hch : ClassChoice w ch) {R : Key} {π : Place}
    (hr : ch R ≠ R → ∃ dd, IsRoot w R dd) (hb : ch R ≠ R → oP (Below R R) π)
    (hF : HoldF (Legit w) π.frame) : HoldF (Legit w) (next ch R π).frame :=
  next_hold (keeps_legit E) hch hr hb hF

/-- **Canonicalizing keeps a legit frame.** -/
theorem canon_legit (E : Env w A L) (hch : ClassChoice w ch) {s : Nat} {π π' : Place}
    (h : Canon w ch s π π') (hF : HoldF (Legit w) π.frame) : HoldF (Legit w) π'.frame :=
  canon_hold (keeps_legit E) hch h hF

/-! ## The entry -/

/-- **A binder of the answer of `total` is legit in the widening world**: at the position `j + 1`
the element `j` of the value of an entry of the answer at its list place, an outcome of the widening
world (`entries_mayOut_widening`), whose list does not change there (a value has no `present`
source, `not_mayBePresent_total`, and a place that changes may have one, `Fix.fix_changes`). -/
theorem answer_legitBind_widening {c : Ctx} {es : List Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) {Φ : Frame} {op l b : Expr} {v : Value}
    {ts : List Thunk} {t : Thunk} {j : Nat} {a : Entry} (hb : op.bodyOp? = some (l, b))
    (ham : a ∈ es) (hap : a.place = ⟨Φ, l⟩) (hao : a.outcome = .val v) (hv : v.asList? = some ts)
    (ht : ts[j]? = some t) : LegitBind (c.widening A L) Φ op t (j + 1) := by
  obtain ⟨k, hka⟩ := List.mem_iff_getElem?.mp ham
  have hmo : MayOut (c.widening A L) ⟨Φ, l⟩ (.val v) := by
    have := OutcomeChain.ReachHold.entries_mayOut_widening hS hT k a hka
    rw [hap, hao] at this
    exact this
  have hnc : ¬ (c.widening A L).Changes ⟨Φ, l⟩ := by
    intro hch
    have hmb : MayBePresent (c.widening A L) ⟨Φ, l⟩ :=
      Fix.fix_changes (Fix.fix_exists hS) hch
    have hnp : ¬ a.outcome.HasPresent := by
      rw [hao]
      rintro ⟨s, hs, -⟩
      simp [Outcome.sources] at hs
    have := not_mayBePresent_total hS hT ham hnp
    rw [hap] at this
    exact this hmb
  exact ⟨l, b, hb, Or.inr ⟨j, rfl, hnc, v, ts, hmo, hv, ht⟩⟩

/-- **The frame of every entry of the answer of `total` satisfies a check** with no condition on
instances whose `bind` holds of every binder of the answer: the element `j` of the value of an entry
of the answer at its list place, at the position `j + 1`. -/
theorem entry_hold_answer {c : Ctx} {es : List Entry} {e : Entry} {C : Check}
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) (hinst : ∀ i, C.inst i)
    (hbind : ∀ (Φ : Frame) (op l b : Expr) (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat)
      (a : Entry), op.bodyOp? = some (l, b) → a ∈ es → a.place = ⟨Φ, l⟩ → a.outcome = .val v →
      v.asList? = some ts → ts[j]? = some t → C.bind Φ op t (j + 1)) :
    HoldF C e.place.frame := by
  have hA := hT.1
  have hall := hT.placedIn
  refine (OutcomeChain.ReachHold.placedIn_holdF (C := C)
    (HoldI.mk (hinst _) (by simp)) (fun i x hi hM hF => ?_)
    (fun Φ op l b v ts t j hE _ hb hl hv ht => ?_)).all hA hall e he
  · obtain ⟨⟨Φ, ex⟩, o, rds⟩ := x
    have hs := hA.2 i _ hi
    refine step_hold (C := C) (hinst _) (fun _ _ _ _ => hinst _)
      (by intros; exact hinst _) ?_ hM hF hs
    intro l b v ts hb hl hv j t ht
    obtain ⟨k, a, -, hka, hap, hao⟩ := Memo.ofEntries_take hl
    exact hbind Φ ex l b v ts t j a hb (List.mem_of_getElem? hka) hap hao hv ht
  · obtain ⟨k, a, hka, hap, hao⟩ := RKA.entry_of_memo hl
    exact hbind Φ op l b v ts t j a hb (List.mem_of_getElem? hka) hap hao hv ht

/-- **The frame of every entry of the answer of `total` is legit in the widening world.** -/
theorem entry_legit_widening {c : Ctx} {es : List Entry} {e : Entry} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    HoldF (Legit (c.widening A L)) e.place.frame :=
  entry_hold_answer hT he (fun _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ hb ham hap hao hv ht =>
      answer_legitBind_widening hS hT hb ham hap hao hv ht)

/-! ## Goodness of the element rules and of the global walk -/

section GenericRun

variable {C : Check}


/-- The fallback of a good `given` is good (`RKP.fallback_lt` without its leaf premise, which only
its order needs). -/
theorem fallback_good (E : Env w A L) {Φ : Frame} {l : Nat} {f : Expr}
    (hg : GoodP w A ⟨Φ, .given l (some f)⟩) : GoodP w A ⟨Φ, f⟩ := by
  have hR := E.hyp.setup.planned.haccepted.hranked
  obtain ⟨r, l0, h⟩ := hg.inv.1
  obtain ⟨d, Γ, ns, ops, a, hd, hocc, hF, -, -⟩ := tiedW_inv (fun m u h => by cases h) h
  have hrk := hocc.ranked hR
  cases hrk with
  | plain hpl => exact absurd hpl (by simp [Expr.Plain])
  | body ho => simp [Expr.bodyOp?] at ho
  | keyed hx => rcases hx with h | h <;> cases h
  | given hT hl hfb hfr =>
    obtain ⟨pa, hpa⟩ : ∃ pa, a.parts = [pa] := by
      simp only [Option.toList_some, List.length_singleton] at hl
      obtain ⟨pa, hpa⟩ := List.length_eq_one_iff.mp hl
      exact ⟨pa, hpa⟩
    have hmem : (f, pa) ∈ (some f).toList.zip a.parts := by simp [hpa]
    exact GoodP.mk ⟨_, _, tiedW_of (hocc.fallback_not_sizeOf E.hyp.setup rfl) hd
      (OccR.fallback hocc hmem) hF⟩ hg.inv.2

/-- **A place an element rule of a good place in a frame that satisfies `C` recalls is good and in
a frame that satisfies `C`**, for a check `C` the run keeps. -/
theorem elemSrc_hold (E : Env w A L) (K : Keeps w A C) {π σ : Place} (hg : GoodP w A π)
    (hF : HoldF C π.frame) (h : ElemSrc w π σ) :
    GoodP w A σ ∧ HoldF C σ.frame := by
  have hR := E.ranked
  cases h with
  | pickList hx => exact ⟨(hR.operand hg (Or.inr (Or.inl hx))).1, hF⟩
  | bodyList hb => exact ⟨(hR.operand hg (Or.inl (by simp [hb]))).1, hF⟩
  | keyList hx => exact ⟨(hR.operand hg (Or.inr (Or.inr hx))).1, hF⟩
  | operand => exact ⟨(hR.project hg).1, hF⟩
  | member hj hD hm =>
    have hpe := hR.project hg
    refine ⟨(RKR.project_lt E.hyp hg hj
      (RKR.goodI_of (mayOutR E.hyp hj hpe.1 _ rfl)) hD hm).1, ?_⟩
    exact (HoldV.inst_inv (hold_mayOut K.world hR hj hpe.1 hF)).frame _
  | binderList hk =>
    exact ⟨(hR.element hg hk).1, pending_frame (bound_frame hF hk)⟩
  | picked hx hl =>
    have hgl := (hR.operand hg (Or.inr (Or.inl hx))).1
    exact ⟨(hR.elem hgl hl).1, pending_frame (hold_elem K.world hR hl hgl hF)⟩
  | head hl hv =>
    have hgl := (hR.operand hg (Or.inr (Or.inl rfl))).1
    have he : ElemFrom w _ (.pending _ _) := ElemFrom.list hl hv List.mem_cons_self
    exact ⟨(hR.elem hgl he).1, pending_frame (hold_elem K.world hR he hgl hF)⟩
  | tail hl hv hlt =>
    have hgl := (hR.operand hg (Or.inr (Or.inl rfl))).1
    have he := ElemFrom.list hl hv (List.mem_of_getLast? hlt)
    exact ⟨(hR.elem hgl he).1, pending_frame (hold_elem K.world hR he hgl hF)⟩
  | @cond Φ l c v ts k t hch hl hv hk =>
    have hb : (Expr.find l c).bodyOp? = some (l, c) := rfl
    have hgl := (hR.operand hg (Or.inl (by rw [hb]; rfl))).1
    refine ⟨(RKI.body_pos E.hyp hg hb (RKI.elems E.hyp hg hb hl (mayOutR E.hyp hl) hv _
      (List.mem_of_getElem? hk)) (by omega)).1, ?_⟩
    exact K.cond hgl hF hch hl hv hk
  | @found Φ l c e Ψ v ts k hl hv hk =>
    have hb : (Expr.find l c).bodyOp? = some (l, c) := rfl
    have hgl := (hR.operand hg (Or.inl (by rw [hb]; rfl))).1
    have he := ElemFrom.list hl hv (List.mem_of_getElem? hk)
    exact ⟨(hR.elem hgl he).1, pending_frame (hold_elem K.world hR he hgl hF)⟩
  | fallback => exact ⟨fallback_good E hg, hF⟩

/-- **A place of the global walk of a good open `given` in a frame that satisfies `C` is good and
in a frame that satisfies `C`.** -/
theorem gWalk_hold (E : Env w A L) (K : Keeps w A C) {π σ : Place} (hg : GoodP w A π)
    (hF : HoldF C π.frame) (ho : OpenGiven w π) (h : GWalk w ch π σ) :
    GoodP w A σ ∧ HoldF C σ.frame := by
  have hR := E.ranked
  cases h with
  | app hI he =>
    obtain ⟨⟨rs, hi⟩, hs, -⟩ := hI
    obtain ⟨hgi, hT, -, hrs⟩ := chain_good E hi hs
    exact ⟨(RKP.app_good E.hyp hgi hT he).1,
      (hold_aInst K.world hR hi (fun r hr => (hrs r hr).1)).1.frameOf _⟩
  | list hI hD hm hr =>
    obtain ⟨⟨rs, hi⟩, hs, -⟩ := hI
    obtain ⟨hgi, hT, -, hrs⟩ := chain_good E hi hs
    exact ⟨(member_good E.hyp hgi hT hD hm).1,
      (hold_aInst K.world hR hi (fun r hr => (hrs r hr).1)).1.frame _⟩
  | @size Φ l fb I D m rv f hI hD hm hsh hf hk =>
    obtain ⟨⟨rs, hi⟩, -, -⟩ := hI
    obtain ⟨Φ', l', fb', D', m', he, hb, hD', hm', hsup⟩ := ho
    simp only [Place.mk.injEq, Expr.given.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    have hrd : MayRead' w ⟨Φ, .given l fb⟩ ⟨I.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩ :=
      openRead_mayRead ⟨Φ, l, fb, D, m, rv, f, _, rfl, hb, hD, hm, hsup, hsh, hf,
        UnitReads.size hk hi, by simp⟩
    exact ⟨(hR.read hg hrd).1, hold_mayRead K.world hR hrd hg hF⟩

/-! ## The run -/

/-- `StepOwn` is a step of B3a's `Step`. -/
theorem stepOwn_step {ρ σ : Place} (h : StepOwn w ch ρ σ) : Step w ch ρ σ := by
  rcases h with ⟨π, hc, hd⟩ | hr | ho
  · refine Or.inl ⟨π, hc, ?_⟩
    cases hd with
    | read h => exact .read (Record.mayReadOwn_mayRead h)
    | unit hf hw =>
      obtain ⟨Φ, l, fb, D, m, rv, he, hb, hD, hm, -, hsh, hn, hr⟩ := hf
      exact .unit ⟨Φ, l, fb, D, m, rv, he, hb, hD, hm, hsh, hn, Or.inl hr⟩ hw
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr ho)

/-- **A step of the run from a good place in a frame that satisfies `C` goes to a good place in a
frame that satisfies `C`.** -/
theorem idStep_hold (E : Env w A L) (K : Keeps w A C) (hch : ClassChoice w ch) {ρ σ : Place}
    (hg : GoodP w A ρ)
    (hF : HoldF C ρ.frame) (h : IdStep w ch ρ σ) :
    GoodP w A σ ∧ HoldF C σ.frame := by
  rcases h with hs | ⟨π, hc, he⟩ | ⟨π, hc, ho, hw⟩
  · refine ⟨(step_props E hch hg (stepOwn_step hs)).1, ?_⟩
    rcases hs with ⟨π, hc, hd⟩ | ⟨R, hm, hw⟩ | ⟨π, τ, hc, ho, hc'⟩
    · have hgπ := (canon_props E hch hc).1.mpr hg
      have hFπ := canon_hold K hch hc hF
      cases hd with
      | read h => exact hold_mayRead K.world E.ranked (Record.mayReadOwn_mayRead h) hgπ hFπ
      | unit hf hw =>
        obtain ⟨Φ, l, fb, D, m, rv, he, hb, hD, hm, -, hsh, hn, hr⟩ := hf
        obtain ⟨dd, hs⟩ := unitKey_site ⟨Φ, l, fb, D, m, rv, he, hb, hD, hm, hsh, hn, Or.inl hr⟩
        exact OutcomeChain.ReachHold.walk_holdF E K.world (toUnit_keys hs) hw
    · exact OutcomeChain.ReachHold.walk_holdF E K.world
        (toRoot_keys (meets_props E hch hm).1) hw
    · have hgπ := (canon_props E hch hc).1.mpr hg
      have hFπ := canon_hold K hch hc hF
      exact canon_hold K hch hc'
        (hold_mayRead K.world E.ranked (openRead_mayRead ho) hgπ hFπ)
  · exact elemSrc_hold E K ((canon_props E hch hc).1.mpr hg) (canon_hold K hch hc hF) he
  · exact gWalk_hold E K ((canon_props E hch hc).1.mpr hg) (canon_hold K hch hc hF) ho hw

/-- A need of `must` from a good place in a frame that satisfies `C` is a good place in a frame
that satisfies `C`. -/
theorem mustStep_hold (E : Env w A L) (K : Keeps w A C) (hch : ClassChoice w ch) {ρ σ : Place}
    (hg : GoodP w A ρ)
    (hF : HoldF C ρ.frame) (h : MustStep w ch ρ σ) :
    GoodP w A σ ∧ HoldF C σ.frame := by
  obtain ⟨π, hc, hn⟩ := h
  have hgπ := (canon_props E hch hc).1.mpr hg
  exact ⟨(mustNeeds_props E hgπ hn).1,
    OutcomeChain.ReachHold.mustNeeds_holdF E K.world hgπ (canon_hold K hch hc hF) hn⟩

theorem rtc_hold {S : Place → Place → Prop}
    (hS : ∀ {ρ σ}, GoodP w A ρ → HoldF C ρ.frame → S ρ σ →
      GoodP w A σ ∧ HoldF C σ.frame)
    {ρ σ : Place} (hg : GoodP w A ρ) (hF : HoldF C ρ.frame)
    (h : Relation.ReflTransGen S ρ σ) : GoodP w A σ ∧ HoldF C σ.frame := by
  induction h with
  | refl => exact ⟨hg, hF⟩
  | tail _ hs ih => exact hS ih.1 ih.2 hs

/-- **Every place the run ensures is good and in a frame that satisfies `C`**, from a good entry in
a frame that satisfies `C`. -/
theorem ens_hold (E : Env w A L) (K : Keeps w A C) (hch : ClassChoice w ch) {k : RunKind}
    {π₀ : Place}
    (hg : GoodP w A π₀) (hF : HoldF C π₀.frame) {σ : Place} (h : Ens k w ch π₀ σ) :
    GoodP w A σ ∧ HoldF C σ.frame := by
  cases k with
  | query => exact rtc_hold (fun hg hF hs => idStep_hold E K hch hg hF hs) hg hF h
  | must =>
    obtain ⟨ρ, h1, h2⟩ := h
    obtain ⟨hgρ, hFρ⟩ := rtc_hold (fun hg hF hs => mustStep_hold E K hch hg hF hs) hg hF h1
    exact rtc_hold (fun hg hF hs => idStep_hold E K hch hg hF hs) hgρ hFρ h2

/-- **The canonical place of a place the run ensures is good and in a frame that satisfies `C`.** -/
theorem ens_canon_hold (E : Env w A L) (K : Keeps w A C) (hch : ClassChoice w ch) {k : RunKind}
    {π₀ ρ π : Place}
    (hg : GoodP w A π₀) (hF : HoldF C π₀.frame) (h : Ens k w ch π₀ ρ)
    (hc : Canon w ch 0 ρ π) : GoodP w A π ∧ HoldF C π.frame := by
  obtain ⟨hgρ, hFρ⟩ := ens_hold E K hch hg hF h
  exact ⟨(canon_props E hch hc).1.mpr hgρ, canon_hold K hch hc hFρ⟩

/-- **Every place of the table is good and in a frame that satisfies `C`**, when the reads and
families of the
records of the run (`rec`) of a good place in a frame that satisfies `C` are. -/
theorem ids_hold (E : Env w A L) (K : Keeps w A C) (hch : ClassChoice w ch) {k : RunKind}
    {π₀ : Place}
    {rec : Place → ARec → Prop}
    (hrec : ∀ σ a, GoodP w A σ → HoldF C σ.frame → rec σ a →
      ∀ π ∈ a.reads ++ a.families, GoodP w A π ∧ HoldF C π.frame)
    (hg : GoodP w A π₀) (hF : HoldF C π₀.frame) {π : Place}
    (h : Ids k w ch π₀ rec π) : GoodP w A π ∧ HoldF C π.frame := by
  rcases h with h | ⟨ρ, hρ, hc⟩ | ⟨σ, a, hσ, ha, hπ⟩
  · exact ens_hold E K hch hg hF h
  · exact ens_canon_hold E K hch hg hF hρ hc
  · obtain ⟨hgσ, hFσ⟩ := ens_hold E K hch hg hF hσ
    exact hrec σ a hgσ hFσ ha π hπ

end GenericRun

/-! ## The run in legit frames -/

/-- **A place an element rule of a good place in a legit frame recalls is good and in a legit
frame.** -/
theorem elemSrc_legit (E : Env w A L) {π σ : Place} (hg : GoodP w A π)
    (hF : HoldF (Legit w) π.frame) (h : ElemSrc w π σ) :
    GoodP w A σ ∧ HoldF (Legit w) σ.frame :=
  elemSrc_hold E (keeps_legit E) hg hF h

/-- **A place of the global walk of a good open `given` in a legit frame is good and in a legit
frame.** -/
theorem gWalk_legit (E : Env w A L) {π σ : Place} (hg : GoodP w A π)
    (hF : HoldF (Legit w) π.frame) (ho : OpenGiven w π) (h : GWalk w ch π σ) :
    GoodP w A σ ∧ HoldF (Legit w) σ.frame :=
  gWalk_hold E (keeps_legit E) hg hF ho h

/-- **A step of the run from a good place in a legit frame goes to a good place in a legit
frame.** -/
theorem idStep_legit (E : Env w A L) (hch : ClassChoice w ch) {ρ σ : Place} (hg : GoodP w A ρ)
    (hF : HoldF (Legit w) ρ.frame) (h : IdStep w ch ρ σ) :
    GoodP w A σ ∧ HoldF (Legit w) σ.frame :=
  idStep_hold E (keeps_legit E) hch hg hF h

/-- A need of `must` from a good place in a legit frame is a good place in a legit frame. -/
theorem mustStep_legit (E : Env w A L) (hch : ClassChoice w ch) {ρ σ : Place} (hg : GoodP w A ρ)
    (hF : HoldF (Legit w) ρ.frame) (h : MustStep w ch ρ σ) :
    GoodP w A σ ∧ HoldF (Legit w) σ.frame :=
  mustStep_hold E (keeps_legit E) hch hg hF h

/-- **Every place the run ensures is good and in a legit frame**, from a good entry in a legit
frame. -/
theorem ens_legit (E : Env w A L) (hch : ClassChoice w ch) {k : RunKind} {π₀ : Place}
    (hg : GoodP w A π₀) (hF : HoldF (Legit w) π₀.frame) {σ : Place} (h : Ens k w ch π₀ σ) :
    GoodP w A σ ∧ HoldF (Legit w) σ.frame :=
  ens_hold E (keeps_legit E) hch hg hF h

/-- **The canonical place of a place the run ensures is good and in a legit frame.** -/
theorem ens_canon_legit (E : Env w A L) (hch : ClassChoice w ch) {k : RunKind} {π₀ ρ π : Place}
    (hg : GoodP w A π₀) (hF : HoldF (Legit w) π₀.frame) (h : Ens k w ch π₀ ρ)
    (hc : Canon w ch 0 ρ π) : GoodP w A π ∧ HoldF (Legit w) π.frame :=
  ens_canon_hold E (keeps_legit E) hch hg hF h hc

/-- **Every place of the table is good and in a legit frame**, when the reads and families of the
records of the run (`rec`) of a good place in a legit frame are. -/
theorem ids_legit (E : Env w A L) (hch : ClassChoice w ch) {k : RunKind} {π₀ : Place}
    {rec : Place → ARec → Prop}
    (hrec : ∀ σ a, GoodP w A σ → HoldF (Legit w) σ.frame → rec σ a →
      ∀ π ∈ a.reads ++ a.families, GoodP w A π ∧ HoldF (Legit w) π.frame)
    (hg : GoodP w A π₀) (hF : HoldF (Legit w) π₀.frame) {π : Place}
    (h : Ids k w ch π₀ rec π) : GoodP w A π ∧ HoldF (Legit w) π.frame :=
  ids_hold E (keeps_legit E) hch hrec hg hF h

/-! ## `liftF` keeps legit frames apart -/

/-- Every binder of the frame (not of the frames inside it) at the position `0` is over a list
that may change, in the frame outside it. -/
def ZeroCh (w : World) (Φ : Frame) : Prop :=
  ∀ (k : Nat) (t : Thunk) (op : Expr), Φ.bound[k]? = some ((t, 0), op) →
    ∃ l b, op.bodyOp? = some (l, b) ∧ w.Changes ⟨outside Φ.instance Φ.bound Φ.owner k, l⟩

/-- **A good legit frame has `ZeroCh`** in a world where a good place that may have a `present`
source changes (`hfix`; the widening and the accepting worlds, `changes_widening`,
`changes_accepting`): a legit binder at the position `0` is over a list that may have a `present`
source, and the binder is good (`GoodB.zero`), so its list place is good. -/
theorem zeroCh_of_legit (hfix : ∀ π, GoodP w A π → MayBePresent w π → w.Changes π) {Φ : Frame}
    (hg : GoodF w A Φ) (hF : HoldF (Legit w) Φ) : ZeroCh w Φ := by
  obtain ⟨i, bs, ow⟩ := Φ
  intro k t op hk
  cases hF with
  | mk _ _ hc =>
    obtain ⟨l, b, hb, h⟩ := hc k _ hk
    rcases h with ⟨-, -, hm⟩ | ⟨j', hj, -⟩
    · cases hg with
      | mk _ hgb =>
        cases hgb k t 0 op hk with
        | zero hb' hgl =>
          rw [hb] at hb'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
          exact ⟨l, b, hb, hfix _ hgl hm⟩
        | pos _ hj _ => exact absurd rfl hj
    · simp at hj

/-- In the widening world a good place that may have a `present` source changes (the fixpoint). -/
theorem changes_widening {c : Ctx} {L : Limits} (hS : Setup c A L) (π : Place)
    (hg : GoodP (c.widening A L) A π) (hm : MayBePresent (c.widening A L) π) :
    (c.widening A L).Changes π :=
  (Fix.fix_good (Fix.fix_exists hS)
    (Fix.good_of_with (w := c.wideningCh A L fun _ => False) (Ch := chOf c A L) hg)).mpr hm

/-- In the accepting world a good place that may have a `present` source changes (the fixpoint). -/
theorem changes_accepting {c : Ctx} {L : Limits} (hS : Setup c A L) (π : Place)
    (hg : GoodP (c.accepting A L) A π) (hm : MayBePresent (c.accepting A L) π) :
    (c.accepting A L).Changes π :=
  (Fix.fix_good (Fix.fix_existsA hS)
    (Fix.good_of_with (w := c.acceptingCh A L fun _ => False) (Ch := chOfA c A L) hg)).mpr hm

theorem liftB_eq {b b' : (Thunk × Nat) × Expr} (h : liftB b = liftB b') :
    b.1.1 = b'.1.1 ∧ b.2 = b'.2 ∧ (b.1.2 = b'.1.2 ∨ (b.1.2 = 0 ∧ b'.1.2 = 1) ∨
      (b.1.2 = 1 ∧ b'.1.2 = 0)) := by
  obtain ⟨⟨t, j⟩, op⟩ := b
  obtain ⟨⟨t', j'⟩, op'⟩ := b'
  simp only [liftB, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, hj⟩, rfl⟩ := h
  refine ⟨rfl, rfl, ?_⟩
  simp only
  split at hj <;> split at hj <;> omega

/-- A legit binder at the position `1` is over a list that does not change. -/
theorem legit_one {Φ : Frame} {op : Expr} {t : Thunk} (h : LegitBind w Φ op t 1) :
    ∃ l b, op.bodyOp? = some (l, b) ∧ ¬ w.Changes ⟨Φ, l⟩ := by
  obtain ⟨l, b, hb, h⟩ := h
  rcases h with ⟨h0, -⟩ | ⟨j', hj, hch, -⟩
  · omega
  · exact ⟨l, b, hb, hch⟩

theorem holdF_tail {i : Instance} {ow : Option Nat} {c : (Thunk × Nat) × Expr}
    {cs : List ((Thunk × Nat) × Expr)} (h : HoldF (Legit w) (.mk i (c :: cs) ow)) :
    HoldF (Legit w) (.mk i cs ow) := by
  cases h with
  | mk hi hb hc =>
    exact HoldF.mk hi (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      (fun k x hk => hc (k + 1) x hk)

theorem zeroCh_tail {i : Instance} {ow : Option Nat} {c : (Thunk × Nat) × Expr}
    {cs : List ((Thunk × Nat) × Expr)} (h : ZeroCh w (.mk i (c :: cs) ow)) :
    ZeroCh w (.mk i cs ow) :=
  fun k t op hk => h (k + 1) t op hk

theorem holdF_head {i : Instance} {ow : Option Nat} {c : (Thunk × Nat) × Expr}
    {cs : List ((Thunk × Nat) × Expr)} (h : HoldF (Legit w) (.mk i (c :: cs) ow)) :
    LegitBind w (.mk i cs ow) c.2 c.1.1 c.1.2 := by
  cases h with
  | mk _ _ hc => exact hc 0 c rfl

/-- Binders of one list of legit frames whose lifts agree are one, when each binder at the
position `0` is over a list that changes. -/
theorem liftBs_inj (i : Instance) (ow : Option Nat) :
    ∀ (bs bs' : List ((Thunk × Nat) × Expr)), HoldF (Legit w) (.mk i bs ow) →
      HoldF (Legit w) (.mk i bs' ow) → ZeroCh w (.mk i bs ow) → ZeroCh w (.mk i bs' ow) →
      bs.map liftB = bs'.map liftB → bs = bs'
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | b :: bs, b' :: bs', hF, hF', hz, hz', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hb, hbs⟩ := h
    have ih := liftBs_inj i ow bs bs' (holdF_tail hF) (holdF_tail hF') (zeroCh_tail hz)
      (zeroCh_tail hz') hbs
    subst ih
    obtain ⟨⟨t, j⟩, op⟩ := b
    obtain ⟨⟨t', j'⟩, op'⟩ := b'
    obtain ⟨ht, hop, hj⟩ := liftB_eq hb
    simp only at ht hop hj
    subst ht
    subst hop
    rcases hj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · obtain ⟨l, b, hb0, hc⟩ := hz 0 t op rfl
      obtain ⟨l', b', hb1, hn⟩ := legit_one (holdF_head hF')
      rw [hb0] at hb1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb1)
      exact absurd hc hn
    · obtain ⟨l, b, hb0, hc⟩ := hz' 0 t op rfl
      obtain ⟨l', b', hb1, hn⟩ := legit_one (holdF_head hF)
      rw [hb0] at hb1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb1)
      exact absurd hc hn

/-- **`liftF` keeps legit frames apart** when each binder at the position `0` is over a list that
changes (`ZeroCh`). -/
theorem liftF_inj {Φ Φ' : Frame} (hF : HoldF (Legit w) Φ) (hF' : HoldF (Legit w) Φ')
    (hz : ZeroCh w Φ) (hz' : ZeroCh w Φ') (h : liftF Φ = liftF Φ') : Φ = Φ' := by
  obtain ⟨i, bs, ow⟩ := Φ
  obtain ⟨i', bs', ow'⟩ := Φ'
  simp only [liftF, Frame.mk.injEq] at h
  obtain ⟨rfl, hbs, rfl⟩ := h
  rw [liftBs_inj i ow bs bs' hF hF' hz hz' hbs]

/-- **`liftP` is injective on the places in legit frames with `ZeroCh`.** -/
theorem liftP_injOn {X : Set Place} (hX : ∀ π ∈ X, HoldF (Legit w) π.frame ∧ ZeroCh w π.frame) :
    Set.InjOn liftP X := by
  intro π hπ π' hπ' h
  obtain ⟨Φ, e⟩ := π
  obtain ⟨Φ', e'⟩ := π'
  simp only [liftP, Place.mk.injEq] at h
  obtain ⟨hf, rfl⟩ := h
  have := liftF_inj (hX _ hπ).1 (hX _ hπ').1 (hX _ hπ).2 (hX _ hπ').2 hf
  subst this
  rfl

/-- **`liftP` is injective on the places of the table** (`Ids`) of a run from a good entry in a
legit frame, in a world where a good place that may have a `present` source changes: every such
place is good and in a legit frame (`ids_legit`), so its frame has `ZeroCh` (`zeroCh_of_legit`). -/
theorem ids_liftP_injOn (E : Env w A L) (hch : ClassChoice w ch)
    (hfix : ∀ π, GoodP w A π → MayBePresent w π → w.Changes π) {k : RunKind} {π₀ : Place}
    {rec : Place → ARec → Prop}
    (hrec : ∀ σ a, GoodP w A σ → HoldF (Legit w) σ.frame → rec σ a →
      ∀ π ∈ a.reads ++ a.families, GoodP w A π ∧ HoldF (Legit w) π.frame)
    (hg : GoodP w A π₀) (hF : HoldF (Legit w) π₀.frame) :
    Set.InjOn liftP {π | Ids k w ch π₀ rec π} :=
  liftP_injOn fun _ hπ =>
    have h := ids_legit E hch hrec hg hF hπ
    ⟨h.2, zeroCh_of_legit hfix (OutcomeChain.goodP_frame h.1) h.2⟩

end Lemma.Link.RoomCount
