module
public import Proofs.Query.RoomCountMustRows
public import Proofs.QueryOutcomeChainSibWA
public import Proofs.Query.RoomCountWithin

/-! Layer 9 of the room (route B), G14 for `must` (lc-run-15): **the one memo of `must` and its
lift**, the route of lc-run-14 section 3.

The frames of the table of `must` bind, besides the binders of the accepting world (`wa`), binders
of the answer (`EntryBind`): at positions `j + 1`, elements of lists of the widening world (`ww`).
Over a list place that changes in `wa`, the accepting world binds only its unknown element (at `0`),
and the answer binds elements of the widening value. So:

- **The lift** (`liftFM`): a binder at a position `j + 1` over a list that changes in `wa` moves to
  `j + 2` (`shiftF`), then the position `0` moves to `1` (`liftF`). On frames whose binders at `0`
  are over lists that change (`ZeroCh`) it is injective (`liftFM_inj`): over a list that changes the
  positions go `0 ↦ 1`, `j + 1 ↦ j + 2`; over one that does not there is no `0`.
- **The cross-world lemma** (`cross_out`): at a place good in `ww` that does not change in `wa`, an
  outcome of `ww` is the one outcome of `wa` (`PinCrossProof.cov`, `pinned_uniqueA`); and such a
  place does not change in `ww` either (`cross_changes`).
- **The memos** (`MfM`, `MtM`), at the lift of a frame `Φ` of `SrcM` (a frame of `LPM`, good in
  `wa`): at a place that changes in `wa`, the frames memo holds `.pending x Φ` followed by the
  elements of the widening value (when the place is good in `ww` and does not change there), and
  the lengths memo that widening value; at a place that does not change in `wa`, both hold its one
  outcome in `wa`. So the lengths memo holds the one outcome of a good place with no `present`
  source of either world (`mtM_pinA`, `mtM_pinW`), and every value it holds is one
  (`mtM_cases`).
- **The cover** (`cover_must`): every place of the table of `must` in a frame of `CWM`, lifted, is a
  place of the nodes over `MfM` (`bindsIn_must`: the binders of the accepting world as in `query`,
  a binder of the answer over a list that changes at `j + 2` in `.pending :: widening value`, over
  one that does not at `j + 1` in the value, the one of `wa` by the cross-world lemma). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.BoundProof Lemma.Ir.FrameHold Lemma.Ir.Ren
  Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.OutcomeChain Lemma.Ir.QueryDepthW.Family

variable {w w' : World} {A : Annotations} {L : Limits}

/-! ## The lift -/

/-- The position of a binder at `j` over the list of `op` in the frame `Φo`, moved up by one when
it is not `0` and the list changes in `w`. -/
noncomputable def shiftJ (w : World) (Φo : Frame) (op : Expr) (j : Nat) : Nat :=
  match op.bodyOp? with
  | some (l, _) => if j ≠ 0 ∧ w.Changes ⟨Φo, l⟩ then j + 1 else j
  | none => j

/-- The binders of a frame with their positions moved (`shiftJ`), each in the frame outside it. -/
noncomputable def shiftBs (w : World) (i : Instance) (ow : Option Nat) :
    List ((Thunk × Nat) × Expr) → List ((Thunk × Nat) × Expr)
  | [] => []
  | ((t, j), op) :: bs => ((t, shiftJ w (.mk i bs ow) op j), op) :: shiftBs w i ow bs

/-- A frame with its binders moved (`shiftBs`). -/
noncomputable def shiftF (w : World) : Frame → Frame
  | .mk i bs ow => .mk i (shiftBs w i ow bs) ow

/-- **The lift of `must`**: the binders moved, then the position `0` moved to `1`. -/
noncomputable def liftFM (w : World) (Φ : Frame) : Frame := liftF (shiftF w Φ)

/-- A place in the lifted frame. -/
noncomputable def liftPM (w : World) (π : Place) : Place := ⟨liftFM w π.frame, π.expr⟩

theorem liftFM_instance (Φ : Frame) : (liftFM w Φ).instance = Φ.instance := by
  obtain ⟨i, bs, ow⟩ := Φ
  rfl

theorem liftFM_nil (i : Instance) (ow : Option Nat) : liftFM w (.mk i [] ow) = .mk i [] ow := rfl

theorem liftFM_frame (i : Instance) (l : Nat) : liftFM w (i.frame l) = i.frame l := rfl

theorem liftFM_sizeFrame (i : Instance) : liftFM w i.sizeFrame = i.sizeFrame := rfl

theorem shiftBs_ops (i : Instance) (ow : Option Nat) :
    ∀ bs : List ((Thunk × Nat) × Expr), (shiftBs w i ow bs).map (·.2) = bs.map (·.2)
  | [] => rfl
  | ((t, j), op) :: bs => by simp [shiftBs, shiftBs_ops i ow bs]

theorem shiftF_mk (i : Instance) (bs : List ((Thunk × Nat) × Expr)) (ow : Option Nat) :
    shiftF w (.mk i bs ow) = .mk i (shiftBs w i ow bs) ow := rfl

theorem liftFM_mk (i : Instance) (bs : List ((Thunk × Nat) × Expr)) (ow : Option Nat) :
    liftFM w (.mk i bs ow) = liftF (.mk i (shiftBs w i ow bs) ow) := rfl

/-- The lift of a frame extended by a binder. -/
theorem liftFM_cons (i : Instance) (t : Thunk) (j : Nat) (op : Expr)
    (bs : List ((Thunk × Nat) × Expr)) (ow : Option Nat) :
    liftFM w (.mk i (((t, j), op) :: bs) ow) = (liftFM w (.mk i bs ow)).extend op t
      (if shiftJ w (.mk i bs ow) op j = 0 then 1 else shiftJ w (.mk i bs ow) op j) := rfl

theorem liftFM_extend (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) :
    liftFM w (Φ.extend op t j) = (liftFM w Φ).extend op t
      (if shiftJ w Φ op j = 0 then 1 else shiftJ w Φ op j) := by
  obtain ⟨i, bs, ow⟩ := Φ
  rfl

theorem shiftJ_zero (Φo : Frame) (op : Expr) : shiftJ w Φo op 0 = 0 := by
  unfold shiftJ
  split <;> simp

theorem shiftJ_ch {Φo : Frame} {op l b : Expr} (hb : op.bodyOp? = some (l, b)) {j : Nat}
    (hj : j ≠ 0) (hc : w.Changes ⟨Φo, l⟩) : shiftJ w Φo op j = j + 1 := by
  unfold shiftJ
  rw [hb]
  simp [hj, hc]

theorem shiftJ_nch {Φo : Frame} {op l b : Expr} (hb : op.bodyOp? = some (l, b)) (j : Nat)
    (hc : ¬ w.Changes ⟨Φo, l⟩) : shiftJ w Φo op j = j := by
  unfold shiftJ
  rw [hb]
  simp [hc]

/-- The position a binder is lifted to. -/
theorem liftJ_cases (Φo : Frame) (op : Expr) (j : Nat) :
    (if shiftJ w Φo op j = 0 then 1 else shiftJ w Φo op j) =
      if j = 0 then 1 else shiftJ w Φo op j := by
  by_cases hj : j = 0
  · subst hj; simp [shiftJ_zero]
  · have : shiftJ w Φo op j ≠ 0 := by
      unfold shiftJ; split
      · split <;> omega
      · exact hj
    simp [hj, this]

/-- **Two binders over one list place in one frame, at positions whose lifts agree, are at one
position**, when a binder at `0` is over a list that changes. -/
theorem liftJ_inj {Φo : Frame} {op : Expr} {j j' : Nat}
    (hz : j = 0 → ∃ l b, op.bodyOp? = some (l, b) ∧ w.Changes ⟨Φo, l⟩)
    (hz' : j' = 0 → ∃ l b, op.bodyOp? = some (l, b) ∧ w.Changes ⟨Φo, l⟩)
    (h : (if shiftJ w Φo op j = 0 then 1 else shiftJ w Φo op j) =
      (if shiftJ w Φo op j' = 0 then 1 else shiftJ w Φo op j')) : j = j' := by
  rw [liftJ_cases, liftJ_cases] at h
  by_cases hj : j = 0 <;> by_cases hj' : j' = 0
  · omega
  · obtain ⟨l, b, hb, hc⟩ := hz hj
    simp only [hj, hj', ↓reduceIte, shiftJ_ch hb hj' hc] at h
    omega
  · obtain ⟨l, b, hb, hc⟩ := hz' hj'
    simp only [hj, hj', ↓reduceIte, shiftJ_ch hb hj hc] at h
    omega
  · simp only [hj, hj', ↓reduceIte] at h
    rcases hb : op.bodyOp? with _ | ⟨l, b⟩
    · unfold shiftJ at h
      rw [hb] at h
      exact h
    · by_cases hc : w.Changes ⟨Φo, l⟩
      · rw [shiftJ_ch hb hj hc, shiftJ_ch hb hj' hc] at h
        omega
      · rw [shiftJ_nch hb j hc, shiftJ_nch hb j' hc] at h
        exact h

/-- The binders of one instance and owner whose lifts agree are one, when every binder at `0` is over
a list that changes. -/
theorem shiftBs_inj (i : Instance) (ow : Option Nat) :
    ∀ (bs bs' : List ((Thunk × Nat) × Expr)), ZeroCh w (.mk i bs ow) → ZeroCh w (.mk i bs' ow) →
      (shiftBs w i ow bs).map liftB = (shiftBs w i ow bs').map liftB → bs = bs'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [shiftBs] at h
  | _ :: _, [], _, _, h => by simp [shiftBs] at h
  | ((t, j), op) :: bs, ((t', j'), op') :: bs', hz, hz', h => by
    simp only [shiftBs, List.map_cons, List.cons.injEq, liftB, Prod.mk.injEq] at h
    obtain ⟨⟨⟨rfl, hj⟩, rfl⟩, hbs⟩ := h
    have ih := shiftBs_inj i ow bs bs' (zeroCh_tail hz) (zeroCh_tail hz') hbs
    subst ih
    have e := liftJ_inj (w := w) (Φo := .mk i bs ow) (op := op) (j := j) (j' := j')
      (fun h0 => by subst h0; exact hz 0 t op rfl)
      (fun h0 => by subst h0; exact hz' 0 t op rfl) hj
    rw [e]

/-- **The lift of `must` is injective on frames with `ZeroCh`.** -/
theorem liftFM_inj {Φ Φ' : Frame} (hz : ZeroCh w Φ) (hz' : ZeroCh w Φ')
    (h : liftFM w Φ = liftFM w Φ') : Φ = Φ' := by
  obtain ⟨i, bs, ow⟩ := Φ
  obtain ⟨i', bs', ow'⟩ := Φ'
  simp only [liftFM_mk, liftF, Frame.mk.injEq] at h
  obtain ⟨rfl, hbs, rfl⟩ := h
  rw [shiftBs_inj i ow bs bs' hz hz' hbs]

/-! ## Frames of `LegitM` -/

theorem holdF_tailC {C : Check} {i : Instance} {ow : Option Nat} {b : (Thunk × Nat) × Expr}
    {bs : List ((Thunk × Nat) × Expr)} (h : HoldF C (.mk i (b :: bs) ow)) :
    HoldF C (.mk i bs ow) := by
  cases h with
  | mk hi hb hc =>
    exact HoldF.mk hi (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      (fun k x hk => hc (k + 1) x hk)

theorem holdF_headC {C : Check} {i : Instance} {ow : Option Nat} {b : (Thunk × Nat) × Expr}
    {bs : List ((Thunk × Nat) × Expr)} (h : HoldF C (.mk i (b :: bs) ow)) :
    C.bind (.mk i bs ow) b.2 b.1.1 b.1.2 := by
  cases h with
  | mk _ _ hc => exact hc 0 b rfl

/-- **A good frame of `LegitM` has `ZeroCh`** in a world where a good place that may have a
`present` source changes: a binder of the answer is never at `0`. -/
theorem zeroCh_of_legitM (hfix : ∀ π, GoodP w A π → MayBePresent w π → w.Changes π) {Φ : Frame}
    (hg : GoodF w A Φ) (hF : HoldF (LegitM w w') Φ) : ZeroCh w Φ := by
  obtain ⟨i, bs, ow⟩ := Φ
  intro k t op hk
  cases hF with
  | mk _ _ hc =>
    rcases hc k _ hk with ⟨l, b, hb, h⟩ | ⟨h0, -⟩
    · rcases h with ⟨-, -, hm⟩ | ⟨j', hj, -⟩
      · cases hg with
        | mk _ hgb =>
          cases hgb k t 0 op hk with
          | zero hb' hgl =>
            rw [hb] at hb'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
            exact ⟨l, b, hb, hfix _ hgl hm⟩
          | pos _ hj _ => exact absurd rfl hj
      · simp at hj
    · exact absurd rfl h0

/-! ## The two worlds -/

variable {c : Ctx}

/-- In the widening world, a good place with no `present` source does not change, and conversely. -/
theorem ww_changes_iff (hS : Setup c A L) {π : Place} (hg : GoodP (c.widening A L) A π) :
    (c.widening A L).Changes π ↔ MayBePresent (c.widening A L) π :=
  (famW_widening hS).fix π hg

theorem wa_changes_iff (hS : Setup c A L) {π : Place} (hg : GoodP (c.accepting A L) A π) :
    (c.accepting A L).Changes π ↔ MayBePresent (c.accepting A L) π :=
  (famW_accepting hS).fix π hg

/-- **A place good in `ww` that may have a `present` source there may have one in `wa`**
(`PinCrossProof.cov` of a `present` outcome). -/
theorem cross_mbp (hS : Setup c A L) {π : Place} (hg : GoodP (c.widening A L) A π)
    (hm : MayBePresent (c.widening A L) π) : MayBePresent (c.accepting A L) π := by
  obtain ⟨o, ho, hp⟩ := hm
  exact (PinCrossProof.cov hS π hg o ho).mbp hp

/-- **A place good in `ww` that does not change in `wa` does not change in `ww`.** -/
theorem cross_changes (hS : Setup c A L) {π : Place} (hg : GoodP (c.widening A L) A π)
    (hnc : ¬ (c.accepting A L).Changes π) : ¬ (c.widening A L).Changes π := fun hc =>
  hnc ((wa_changes_iff hS (OutcomeSib.goodP_wa hg)).mpr
    (cross_mbp hS hg ((ww_changes_iff hS hg).mp hc)))

/-- **The cross-world lemma**: at a place good in `ww` that does not change in `wa`, an outcome of
`ww` is an outcome of `wa`, and every outcome of `wa` there is it. -/
theorem cross_out (hS : Setup c A L) {π : Place} (hg : GoodP (c.widening A L) A π)
    (hnc : ¬ (c.accepting A L).Changes π) {o : Outcome} (ho : MayOut (c.widening A L) π o) :
    MayOut (c.accepting A L) π o ∧ ∀ o', MayOut (c.accepting A L) π o' → o' = o := by
  have hga := OutcomeSib.goodP_wa hg
  have hnp : ¬ MayBePresent (c.accepting A L) π := fun hm => hnc ((wa_changes_iff hS hga).mpr hm)
  rcases PinCrossProof.cov hS π hg o ho with h | ⟨hm, -⟩
  · exact ⟨h, fun o' h' => pinned_uniqueA hS hga hnp h' h⟩
  · exact absurd hm hnp

/-! ## The memos -/

/-- The frames the lifted frames are told from: frames of the table of `must` (`LPM`) good in the
accepting world. -/
def SrcM (c : Ctx) (A : Annotations) (L : Limits) (Φ : Frame) : Prop :=
  HoldF (LPM (c.accepting A L) (c.widening A L) A) Φ ∧ GoodF (c.accepting A L) A Φ

theorem SrcM.zeroCh (hS : Setup c A L) {Φ : Frame} (h : SrcM c A L Φ) :
    ZeroCh (c.accepting A L) Φ :=
  zeroCh_of_legitM (fun _ hg hm => (wa_changes_iff hS hg).mpr hm) h.2 (legitM_of_lpm h.1)

theorem SrcM.tail {i : Instance} {ow : Option Nat} {b : (Thunk × Nat) × Expr}
    {bs : List ((Thunk × Nat) × Expr)} (h : SrcM c A L (.mk i (b :: bs) ow)) :
    SrcM c A L (.mk i bs ow) :=
  ⟨holdF_tailC h.1, goodF_tail h.2⟩

theorem SrcM.frame {Φ : Frame} (h : SrcM c A L Φ) (l : Nat) : SrcM c A L (Φ.instance.frame l) := by
  refine ⟨h.1.instance'.frame l, ?_⟩
  obtain ⟨i, bs, ow⟩ := Φ
  cases h.2 with
  | mk hi _ => exact GoodF.mk hi (fun k _ _ _ hk => by simp at hk)

theorem SrcM.arg {Φ : Frame} (h : SrcM c A L Φ) {l : Nat} {e : Expr} {Ψ : Frame}
    (ha : Φ.instance.argument l = some (.pending e Ψ)) (hg : GoodF (c.accepting A L) A Ψ) :
    SrcM c A L Ψ := by
  have ht := HoldI.argument h.1.instance' ha
  cases ht with
  | pending hF => exact ⟨hF, hg⟩

/-- The outcome a place has in the memos of `must`: at a place that changes in `wa`, the one
outcome of `ww` when it is good there and does not change there; at one that does not, the one
outcome of `wa` when it is good there. -/
noncomputable def outM (c : Ctx) (A : Annotations) (L : Limits) (π : Place) : Option Outcome :=
  if (c.accepting A L).Changes π then
    if h : GoodP (c.widening A L) A π ∧ ¬ (c.widening A L).Changes π ∧
        ∃ o, MayOut (c.widening A L) π o then some h.2.2.choose else none
  else if h : GoodP (c.accepting A L) A π ∧ ∃ o, MayOut (c.accepting A L) π o then
    some h.2.choose else none

/-- The elements of a list value an outcome holds. -/
def listOfO : Option Outcome → List Thunk
  | some (.val v) => v.asList?.getD []
  | _ => []

theorem lenOf_listOfO (o : Option Outcome) : (listOfO o).length = lenOf o := by
  rcases o with _ | (v | ⟨S, h⟩)
  · rfl
  · cases hv : v.asList? <;> simp [listOfO, lenOf, hv]
  · rfl

/-- The value the frames memo of `must` holds at a place: over a list that changes in `wa`, its
unknown element followed by the elements `outM` holds; else what `outM` holds. -/
noncomputable def mfAt (c : Ctx) (A : Annotations) (L : Limits) (Φ : Frame) (x : Expr) :
    Option Outcome :=
  if (c.accepting A L).Changes ⟨Φ, x⟩ then
    some (.val (.list (.pending x Φ :: listOfO (outM c A L ⟨Φ, x⟩))))
  else outM c A L ⟨Φ, x⟩

/-- **The frames memo of `must`.** -/
noncomputable def MfM (c : Ctx) (A : Annotations) (L : Limits) : Memo := fun π =>
  if h : ∃ Φ, SrcM c A L Φ ∧ liftFM (c.accepting A L) Φ = π.frame then mfAt c A L h.choose π.expr
  else none

/-- **The lengths memo of `must`.** -/
noncomputable def MtM (c : Ctx) (A : Annotations) (L : Limits) : Memo := fun π =>
  if h : ∃ Φ, SrcM c A L Φ ∧ liftFM (c.accepting A L) Φ = π.frame then outM c A L ⟨h.choose, π.expr⟩
  else none

theorem srcM_choose (hS : Setup c A L) {Φ : Frame} (hΦ : SrcM c A L Φ)
    (h : ∃ Φ', SrcM c A L Φ' ∧ liftFM (c.accepting A L) Φ' = liftFM (c.accepting A L) Φ) :
    h.choose = Φ :=
  liftFM_inj (h.choose_spec.1.zeroCh hS) (hΦ.zeroCh hS) h.choose_spec.2

theorem mfM_eq (hS : Setup c A L) {Φ : Frame} (hΦ : SrcM c A L Φ) (x : Expr) :
    MfM c A L ⟨liftFM (c.accepting A L) Φ, x⟩ = mfAt c A L Φ x := by
  have h : ∃ Φ', SrcM c A L Φ' ∧ liftFM (c.accepting A L) Φ' = liftFM (c.accepting A L) Φ :=
    ⟨Φ, hΦ, rfl⟩
  unfold MfM
  rw [dite_eq_left_of_eq_true (eq_true h)]
  simp only [srcM_choose hS hΦ h]

theorem mtM_eq (hS : Setup c A L) {Φ : Frame} (hΦ : SrcM c A L Φ) (x : Expr) :
    MtM c A L ⟨liftFM (c.accepting A L) Φ, x⟩ = outM c A L ⟨Φ, x⟩ := by
  have h : ∃ Φ', SrcM c A L Φ' ∧ liftFM (c.accepting A L) Φ' = liftFM (c.accepting A L) Φ :=
    ⟨Φ, hΦ, rfl⟩
  unfold MtM
  rw [dite_eq_left_of_eq_true (eq_true h)]
  simp only [srcM_choose hS hΦ h]

theorem mfM_none {π : Place} (h : ¬ ∃ Φ, SrcM c A L Φ ∧ liftFM (c.accepting A L) Φ = π.frame) :
    MfM c A L π = none := by
  unfold MfM
  rw [dite_eq_right_of_eq_false (eq_false h)]

theorem mtM_none {π : Place} (h : ¬ ∃ Φ, SrcM c A L Φ ∧ liftFM (c.accepting A L) Φ = π.frame) :
    MtM c A L π = none := by
  unfold MtM
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- **`outM` at a good place of `wa` with no `present` source there is its one outcome.** -/
theorem outM_pinA (hS : Setup c A L) {π : Place} (hg : GoodP (c.accepting A L) A π)
    (hnp : ¬ MayBePresent (c.accepting A L) π) {o : Outcome} (ho : MayOut (c.accepting A L) π o) :
    outM c A L π = some o := by
  have hnc : ¬ (c.accepting A L).Changes π := fun hc => hnp ((wa_changes_iff hS hg).mp hc)
  have hex : GoodP (c.accepting A L) A π ∧ ∃ o, MayOut (c.accepting A L) π o := ⟨hg, o, ho⟩
  unfold outM
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnc), dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg some (pinned_uniqueA hS hg hnp hex.2.choose_spec ho)

/-- **`outM` at a good place of `ww` with no `present` source there is its one outcome** (the
cross-world lemma when it does not change in `wa`). -/
theorem outM_pinW (hS : Setup c A L) {π : Place} (hg : GoodP (c.widening A L) A π)
    (hnp : ¬ MayBePresent (c.widening A L) π) {o : Outcome} (ho : MayOut (c.widening A L) π o) :
    outM c A L π = some o := by
  have hncw : ¬ (c.widening A L).Changes π := fun hc => hnp ((ww_changes_iff hS hg).mp hc)
  unfold outM
  by_cases hc : (c.accepting A L).Changes π
  · have hex : GoodP (c.widening A L) A π ∧ ¬ (c.widening A L).Changes π ∧
        ∃ o, MayOut (c.widening A L) π o := ⟨hg, hncw, o, ho⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg some (pinned_unique hS hg hnp hex.2.2.choose_spec ho)
  · obtain ⟨hoa, huniq⟩ := cross_out hS hg hc ho
    have hex : GoodP (c.accepting A L) A π ∧ ∃ o, MayOut (c.accepting A L) π o :=
      ⟨OutcomeSib.goodP_wa hg, o, hoa⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg some (huniq _ hex.2.choose_spec)

/-- **What `outM` holds**: the one outcome of a good place with no `present` source, of `wa` or of
`ww`. -/
theorem outM_cases (hS : Setup c A L) {π : Place} {o : Outcome} (h : outM c A L π = some o) :
    (GoodP (c.accepting A L) A π ∧ ¬ MayBePresent (c.accepting A L) π ∧
      MayOut (c.accepting A L) π o) ∨
    (GoodP (c.widening A L) A π ∧ ¬ MayBePresent (c.widening A L) π ∧
      MayOut (c.widening A L) π o) := by
  unfold outM at h
  split at h
  · split at h
    · rename_i hex
      cases h
      exact Or.inr ⟨hex.1, fun hm => hex.2.1 ((ww_changes_iff hS hex.1).mpr hm),
        hex.2.2.choose_spec⟩
    · cases h
  · rename_i hc
    split at h
    · rename_i hex
      cases h
      exact Or.inl ⟨hex.1, fun hm => hc ((wa_changes_iff hS hex.1).mpr hm), hex.2.choose_spec⟩
    · cases h

theorem mtM_pinA (hS : Setup c A L) {Φ : Frame} (hΦ : SrcM c A L Φ) {x : Expr} {o : Outcome}
    (hg : GoodP (c.accepting A L) A ⟨Φ, x⟩) (hnp : ¬ MayBePresent (c.accepting A L) ⟨Φ, x⟩)
    (ho : MayOut (c.accepting A L) ⟨Φ, x⟩ o) :
    MtM c A L ⟨liftFM (c.accepting A L) Φ, x⟩ = some o := by
  rw [mtM_eq hS hΦ]
  exact outM_pinA hS hg hnp ho

theorem mtM_pinW (hS : Setup c A L) {Φ : Frame} (hΦ : SrcM c A L Φ) {x : Expr} {o : Outcome}
    (hg : GoodP (c.widening A L) A ⟨Φ, x⟩) (hnp : ¬ MayBePresent (c.widening A L) ⟨Φ, x⟩)
    (ho : MayOut (c.widening A L) ⟨Φ, x⟩ o) :
    MtM c A L ⟨liftFM (c.accepting A L) Φ, x⟩ = some o := by
  rw [mtM_eq hS hΦ]
  exact outM_pinW hS hg hnp ho

/-- **What `MtM` holds**: at the lift of a frame of `SrcM`, the one outcome of a good place with no
`present` source of `wa` or `ww`. -/
theorem mtM_cases (hS : Setup c A L) {π : Place} {o : Outcome} (h : MtM c A L π = some o) :
    ∃ Φ, SrcM c A L Φ ∧ π.frame = liftFM (c.accepting A L) Φ ∧
      ((GoodP (c.accepting A L) A ⟨Φ, π.expr⟩ ∧ ¬ MayBePresent (c.accepting A L) ⟨Φ, π.expr⟩ ∧
        MayOut (c.accepting A L) ⟨Φ, π.expr⟩ o) ∨
      (GoodP (c.widening A L) A ⟨Φ, π.expr⟩ ∧ ¬ MayBePresent (c.widening A L) ⟨Φ, π.expr⟩ ∧
        MayOut (c.widening A L) ⟨Φ, π.expr⟩ o)) := by
  by_cases hs : ∃ Φ, SrcM c A L Φ ∧ liftFM (c.accepting A L) Φ = π.frame
  · obtain ⟨Φ, hΦ, hf⟩ := hs
    obtain ⟨π1, x⟩ := π
    simp only at hf
    subst hf
    rw [mtM_eq hS hΦ] at h
    exact ⟨Φ, hΦ, rfl, outM_cases hS h⟩
  · rw [mtM_none hs] at h
    cases h

/-- **The frames of a body over `MfM`**: at most the elements `MtM` holds, and one more. -/
theorem mfM_len (hS : Setup c A L) (π : Place) :
    (listOfO (MfM c A L π)).length ≤ lenOf (MtM c A L π) + 1 := by
  by_cases hs : ∃ Φ, SrcM c A L Φ ∧ liftFM (c.accepting A L) Φ = π.frame
  · obtain ⟨Φ, hΦ, hf⟩ := hs
    obtain ⟨π1, x⟩ := π
    simp only at hf
    subst hf
    rw [mfM_eq hS hΦ, mtM_eq hS hΦ]
    unfold mfAt
    split
    · have := lenOf_listOfO (outM c A L ⟨Φ, x⟩)
      simp only [listOfO, Value.asList?, Option.getD_some, List.length_cons] at this ⊢
      omega
    · rw [lenOf_listOfO]
      omega
  · rw [mfM_none hs, mtM_none hs]
    simp [listOfO]

/-- **`TotG.body` for the memos of `must`.** -/
theorem body_must (hS : Setup c A L) (e l : Expr) (S : Finset Frame) :
    (bodyFrames (MfM c A L) e l S).card ≤ vsum (MtM c A L) S l + S.card := by
  refine (card_bodyFrames_le _ e l S).trans ?_
  unfold vsum
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Φ' _ => ?_
  rw [← lenOf_listOfO]
  exact mfM_len hS ⟨Φ', l⟩

end Lemma.Link.RoomCount
