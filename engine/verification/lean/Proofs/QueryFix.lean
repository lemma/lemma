module
public import Proofs.QueryRank
public import Proofs.QueryStepFacts
public import Proofs.QueryElemReads

/-! The places that may change, as a
fixpoint. `chFixW w A` decides the places in the order of the measure `μ` of part R, each once: a
good place changes when it may have a `present` source in the world in which the places below it
change as decided; a place that is not good never changes. In a world that `μ` ranks for every `Ch`
it is a fixpoint and the only one, so it is `chOfW w A`, the places that change in every fixpoint
(`chOfW_fixW`): `chOfW w A` is a fixpoint (`fixW_exists`) and the only one (`fixW_unique`), for the
widening world (`fix_exists`, `fix_unique`).

Both rest on locality (`local_mayOut` and the rules beside it): part R orders the premises of a
derivation at a good place below it, and `w.Changes` is consulted only at a list operand, strictly
below its place, so what a good place may be depends on the changing places only strictly below it.

`IsFix` asks `GoodP` on the right, so a place that is not good never changes: R gives no order off
the good places. Then `Ch π` gives `MayBePresent` at every place (`fix_changes`), and the two agree
at every good place (`fix_good`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Fix

open Rank

/-! ## Worlds that differ in what changes -/

section Twin

variable {w : World} {A : Annotations}

theorem twin_of (Ch : Place → Prop) : RKA.Twin w (w.withChanges Ch) where
  prog := rfl
  rows := rfl
  gives := fun h => h
  ev := rfl
  leaf := fun _ h => h
  leaf2 := fun _ h hn => absurd h hn

theorem twin_to (Ch : Place → Prop) : RKA.Twin (w.withChanges Ch) w where
  prog := rfl
  rows := rfl
  gives := fun h => h
  ev := rfl
  leaf := fun _ h => h
  leaf2 := fun _ h hn => absurd h hn

theorem good_with {Ch : Place → Prop} {π : Place} (h : GoodP w A π) :
    GoodP (w.withChanges Ch) A π :=
  RKA.tP (twin_of Ch) h

theorem good_of_with {Ch : Place → Prop} {π : Place} (h : GoodP (w.withChanges Ch) A π) :
    GoodP w A π :=
  RKA.tP (twin_to Ch) h

end Twin

/-! ## Locality -/

section Local

variable {w : World} {A : Annotations} {Ch : Place → Prop}
  {n : Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat}

/-- The places that change in `w` and in `Ch` agree at the good places below `n`. -/
def Agree (w : World) (A : Annotations) (Ch : Place → Prop)
    (n : Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat) : Prop :=
  ∀ ρ, GoodP w A ρ → μ w A ρ < n → (w.Changes ρ ↔ Ch ρ)

/-- A good place not above `n`. -/
def Within (w : World) (A : Annotations) (n : Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat ×ₗ Nat) (π : Place) :
    Prop :=
  GoodP w A π ∧ μ w A π ≤ n

theorem within_lt {π ρ : Place} (hπ : Within w A n π) (h : GoodP w A ρ ∧ μ w A ρ < μ w A π) :
    Within w A n ρ :=
  ⟨h.1, le_trans (le_of_lt h.2) hπ.2⟩

theorem agree_lt (hag : Agree w A Ch n) {π ρ : Place} (hπ : Within w A n π)
    (h : GoodP w A ρ ∧ μ w A ρ < μ w A π) : w.Changes ρ ↔ Ch ρ :=
  hag ρ h.1 (lt_of_lt_of_le h.2 hπ.2)

/-- The list of a list operator at a place not above `n` changes in `Ch` as in `w`. -/
theorem step_hc (hR : RankedWorld w A) (hag : Agree w A Ch n) {π : Place} (hπ : Within w A n π)
    (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) :
    ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ Ch ⟨π.frame, l⟩ := by
  obtain ⟨Φ, e⟩ := π
  intro l b hb hch
  exact hc l b hb ((agree_lt hag hπ (hR.operand hπ.1 (Or.inl (by simp [hb])))).2 hch)

/-- The place of a pending element of a place not above `n` is not above `n`. -/
theorem elem_reads (hR : RankedWorld w A) {κ : Place} {t : Thunk} (hκ : Within w A n κ)
    (ht : ElemFrom w κ t) : ∀ r ∈ t.reads, Within w A n r := by
  intro r hr
  cases t with
  | ready v => simp [Thunk.reads] at hr
  | pending e Ψ =>
    simp only [Thunk.reads, List.mem_singleton] at hr
    subst hr
    obtain ⟨hg, hle⟩ := hR.elem hκ.1 ht
    exact ⟨hg, le_trans hle hκ.2⟩

theorem found_mem {Φ : Frame} {l cond : Expr} {ts : List Thunk} {k k' : Nat} {t' : Thunk}
    {rt : List Place} (hk : k' ≤ k) (ht : ts[k']? = some t') :
    (⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ : Place) ∈
      (⟨Φ, l⟩ :: elementPlaces (.find l cond) Φ (ts.take (k + 1)) cond) ++ rt := by
  apply List.mem_append_left
  apply List.mem_cons_of_mem
  apply QuerySimStepList.elementPlaces_mem
  rw [List.getElem?_take]
  simp [show k' < k + 1 by omega, ht]

/-- An outcome of a `given` whose value may still change is one whatever changes. -/
theorem supplied_with {Φ : Frame} {l : Nat} {T : Ty} {o : Outcome} (h : Supplied w Φ l T o) :
    Supplied (w.withChanges Ch) Φ l T o := by
  cases h with
  | shape => exact .shape
  | rows hT => exact .rows hT

mutual

theorem local_aStep (hR : RankedWorld w A) (hag : Agree w A Ch n) {M : Memo} {π : Place}
    {rs : List Place} {o : Outcome} (h : AStep w M π rs o) :
    Within w A n π → (∀ r ∈ rs, Within w A n r) → AStep (w.withChanges Ch) M π rs o :=
  match h with
  | .step hs he hc => fun hπ _ => AStep.step hs he (step_hc hR hag hπ hc)
  | .supplied hb hD hm hs ho => fun _ _ => AStep.supplied hb hD hm hs (supplied_with ho)
  | .openReads hb hD hm hs hsh hf hu => fun _ hw =>
    AStep.openReads hb hD hm hs hsh hf (local_unit hR hag hu hw)
  | .member hj hD hm hM => fun _ hw =>
    AStep.member (local_mayOut hR hag hj (hw _ (by simp))) hD hm hM
  | .head hl hv hF => fun _ hw => AStep.head (local_mayOut hR hag hl (hw _ (by simp))) hv hF
  | .tail hl hv ht hF => fun _ hw =>
    AStep.tail (local_mayOut hR hag hl (hw _ (by simp))) hv ht hF
  | .found hl hv ht hf hc hF hch => fun hπ hw =>
    AStep.found (local_mayOut hR hag hl (hw _ (by simp))) hv ht
      (fun k' t' hk ht' => local_mayOut hR hag (hf k' t' hk ht') (hw _ (found_mem (by omega) ht')))
      (local_mayOut hR hag hc (hw _ (found_mem (Nat.le_refl _) ht))) hF
      (fun hch' => hch ((agree_lt hag hπ (hR.operand hπ.1 (Or.inl rfl))).2 hch'))
  | .keys hx hl hv hK ho => fun _ hw =>
    AStep.keys hx (local_mayOut hR hag hl (hw _ (by simp))) hv
      (local_keys hR hag hK (fun r hr => hw r (List.mem_cons_of_mem _ hr))) ho
termination_by structural h

theorem local_keys (hR : RankedWorld w A) (hag : Agree w A Ch n) {ts : List Thunk}
    {rs : List Place} {os : List Outcome} (h : KeysW w ts rs os) :
    (∀ r ∈ rs, Within w A n r) → KeysW (w.withChanges Ch) ts rs os :=
  match h with
  | .nil => fun _ => KeysW.nil
  | .cons hf hp hl hk hr => fun hw =>
    KeysW.cons (local_force hR hag hf (fun r h => hw r (by simp [h]))) hp hl
      (fun n' p x hp' hx =>
        local_mayOut hR hag (hk n' p x hp' hx) (hw p (by simp [List.mem_of_getElem? hp'])))
      (local_keys hR hag hr (fun r h => hw r (by simp [h])))
  | .none hf hn hr => fun hw =>
    KeysW.none (local_force hR hag hf (fun r h => hw r (by simp [h]))) hn
      (local_keys hR hag hr (fun r h => hw r (by simp [h])))
termination_by structural h

theorem local_force (hR : RankedWorld w A) (hag : Agree w A Ch n) {t : Thunk} {o : Outcome}
    (h : ForceOut w t o) : (∀ r ∈ t.reads, Within w A n r) → ForceOut (w.withChanges Ch) t o :=
  match h with
  | .ready => fun _ => ForceOut.ready
  | .pending hm => fun hw =>
    ForceOut.pending (local_mayOut hR hag hm (hw _ (by simp [Thunk.reads])))
termination_by structural h

theorem local_aInst (hR : RankedWorld w A) (hag : Agree w A Ch n) {p : Key} {i : Instance}
    {rs : List Place} (h : AInstanceAt w p i rs) :
    (∀ r ∈ rs, Within w A n r) → AInstanceAt (w.withChanges Ch) p i rs :=
  match h with
  | .root => fun _ => AInstanceAt.root
  | .app hi he hm hp => fun hw =>
    AInstanceAt.app (local_aInst hR hag hi (fun r h => hw r (by simp [h]))) he
      (local_mayOut hR hag hm (hw _ (by simp))) hp
  | .row hi hD hmm hr ht hf hp => fun hw =>
    AInstanceAt.row (local_aInst hR hag hi (fun r h => hw r (by simp [h]))) hD hmm hr
      (local_elem hR hag ht (hw _ (by simp)))
      (local_force hR hag hf (fun r h => hw r (by simp [h]))) hp
termination_by structural h

theorem local_unit (hR : RankedWorld w A) (hag : Agree w A Ch n) {f : Key × Nat × Nat × Int}
    {rs : List Place} (h : UnitReads w f rs) :
    (∀ r ∈ rs, Within w A n r) → UnitReads (w.withChanges Ch) f rs :=
  match h with
  | .size hκ hi => fun hw =>
    UnitReads.size hκ (local_aInst hR hag hi (fun r h => hw r (by simp [h])))
  | .list hq hκ hi hD hm hr => fun hw =>
    UnitReads.list hq hκ (local_aInst hR hag hi (fun r h => hw r (by simp [h]))) hD hm hr
termination_by structural h

/-- **Locality**: an outcome of a place not above `n` is one in every world whose changing places
agree with those of `w` at the good places below `n`. -/
theorem local_mayOut (hR : RankedWorld w A) (hag : Agree w A Ch n) {π : Place} {o : Outcome}
    (h : MayOut w π o) : Within w A n π → MayOut (w.withChanges Ch) π o :=
  match h with
  | .step hA hr => fun hπ =>
    have hrs := hR.step hπ.1 hA hr
    MayOut.step (local_aStep hR hag hA hπ (fun r h => within_lt hπ (hrs r h)))
      (fun r h o' hM => local_mayOut hR hag (hr r h o' hM) (within_lt hπ (hrs r h)))
  | .free h₁ hp hv => fun hπ => MayOut.free (local_mayOut hR hag h₁ hπ) hp hv
  | .split h₁ h₂ hne hv => fun hπ =>
    MayOut.split (local_mayOut hR hag h₁ hπ) (local_mayOut hR hag h₂ hπ) hne hv
  | .opened hb hD hm hs hv => fun _ => MayOut.opened hb hD hm hs hv
  | .unknown he hv => fun _ => MayOut.unknown he hv
  | .element hk ht ho => fun hπ =>
    have hl := within_lt hπ (hR.element hπ.1 hk)
    MayOut.element hk (local_elem hR hag ht hl) (local_force hR hag ho (elem_reads hR hl ht))
  | .pick hx h₁ hp ht ho => fun hπ =>
    have hl := within_lt hπ (hR.operand hπ.1 (Or.inr (Or.inl hx)))
    MayOut.pick hx (local_mayOut hR hag h₁ hl) hp (local_elem hR hag ht hl)
      (local_force hR hag ho (elem_reads hR hl ht))
  | .pickFree hx h₁ hp hv => fun hπ =>
    MayOut.pickFree hx
      (local_mayOut hR hag h₁ (within_lt hπ (hR.operand hπ.1 (Or.inr (Or.inl hx))))) hp hv
  | .product h₁ hp ho => fun hπ =>
    MayOut.product (local_mayOut hR hag h₁ (within_lt hπ (hR.operand hπ.1 (Or.inl rfl)))) hp
      (local_mayOut hR hag ho
        (within_lt hπ (hR.body hπ.1 (rfl : (Expr.product _ _).bodyOp? = some (_, _)))))
  | .changing hb hc hv => fun hπ =>
    MayOut.changing hb ((agree_lt hag hπ (hR.operand hπ.1 (Or.inl (by simp [hb])))).1 hc) hv
termination_by structural h

theorem local_elem (hR : RankedWorld w A) (hag : Agree w A Ch n) {π : Place} {t : Thunk}
    (h : ElemFrom w π t) : Within w A n π → ElemFrom (w.withChanges Ch) π t :=
  match h with
  | .list hm hv ht => fun hπ => ElemFrom.list (local_mayOut hR hag hm hπ) hv ht
  | .map h₁ hp => fun hπ =>
    ElemFrom.map (local_mayOut hR hag h₁ (within_lt hπ (hR.operand hπ.1 (Or.inl rfl)))) hp
  | .pass hr hf ht => fun hπ =>
    ElemFrom.pass (local_mayRead hR hag hr hπ) hf
      (local_elem hR hag ht (within_lt hπ (hR.read hπ.1 hr)))
  | .member hj hD hm hr ht => fun hπ =>
    ElemFrom.member (local_mayOut hR hag hj (within_lt hπ (hR.project hπ.1))) hD hm
      (local_mayRead hR hag hr hπ) (local_elem hR hag ht (within_lt hπ (hR.read hπ.1 hr)))
  | .picked hx h₁ hp hl ht => fun hπ =>
    have hl' := within_lt hπ (hR.operand hπ.1 (Or.inr (Or.inl hx)))
    ElemFrom.picked hx (local_mayOut hR hag h₁ hl') hp (local_elem hR hag hl hl')
      (local_elem hR hag ht
        (within_lt hπ (hR.read hπ.1 (ElemReads.picked_read hx h₁ hp hl))))
  | .head hl hv ho ht => fun hπ =>
    have he := within_lt hπ (hR.read hπ.1 (ElemReads.head_read hl hv ho).2)
    ElemFrom.head (local_mayOut hR hag hl (within_lt hπ (hR.operand hπ.1 (Or.inr (Or.inl rfl)))))
      hv (local_mayOut hR hag ho he) (local_elem hR hag ht he)
  | .tail hl hv hlt ho ht => fun hπ =>
    have he := within_lt hπ (hR.read hπ.1 (ElemReads.tail_read hl hv hlt ho).2)
    ElemFrom.tail (local_mayOut hR hag hl (within_lt hπ (hR.operand hπ.1 (Or.inr (Or.inl rfl)))))
      hv hlt (local_mayOut hR hag ho he) (local_elem hR hag ht he)
  | .found hl hv hk hf hc hch ho ht => fun hπ =>
    have hrs := hR.step hπ.1 (ElemReads.found_aStep hl hv hk hf hc hch) (ElemReads.single_reads ho _)
    have he := within_lt hπ (hrs _ (by simp))
    ElemFrom.found (local_mayOut hR hag hl (within_lt hπ (hrs _ (by simp)))) hv hk
      (fun k' t' hk' ht' =>
        local_mayOut hR hag (hf k' t' hk' ht') (within_lt hπ (hrs _ (found_mem (by omega) ht'))))
      (local_mayOut hR hag hc (within_lt hπ (hrs _ (found_mem (Nat.le_refl _) hk))))
      (fun hch' => hch ((agree_lt hag hπ (hR.operand hπ.1 (Or.inl rfl))).2 hch'))
      (local_mayOut hR hag ho he) (local_elem hR hag ht he)
  | .fallback hb hr ho ht => fun hπ =>
    have he := within_lt hπ (hR.read hπ.1 (ElemReads.fallback_read hb hr ho))
    ElemFrom.fallback hb hr (local_mayOut hR hag ho he) (local_elem hR hag ht he)
termination_by structural h

theorem local_mayRead (hR : RankedWorld w A) (hag : Agree w A Ch n) {π ρ : Place}
    (h : MayRead' w π ρ) : Within w A n π → MayRead' (w.withChanges Ch) π ρ :=
  match h with
  | .step hA hr hρ => fun hπ =>
    have hrs := hR.step hπ.1 hA hr
    MayRead'.step (local_aStep hR hag hA hπ (fun r h => within_lt hπ (hrs r h)))
      (fun r h o' hM => local_mayOut hR hag (hr r h o' hM) (within_lt hπ (hrs r h))) hρ
  | .listOf hb hc => fun hπ =>
    MayRead'.listOf hb ((agree_lt hag hπ (hR.operand hπ.1 (Or.inl (by simp [hb])))).1 hc)
  | .body hb h₁ hp => fun hπ =>
    MayRead'.body hb
      (local_mayOut hR hag h₁ (within_lt hπ (hR.operand hπ.1 (Or.inl (by simp [hb]))))) hp
  | .element hk ht => fun hπ =>
    MayRead'.element hk (local_elem hR hag ht (within_lt hπ (hR.element hπ.1 hk)))
  | .pick hx h₁ hp ht => fun hπ =>
    have hl := within_lt hπ (hR.operand hπ.1 (Or.inr (Or.inl hx)))
    MayRead'.pick hx (local_mayOut hR hag h₁ hl) hp (local_elem hR hag ht hl)
  | .keyElem hx h₁ hp ht => fun hπ =>
    have hl := within_lt hπ (hR.operand hπ.1 (Or.inr (Or.inr hx)))
    MayRead'.keyElem hx (local_mayOut hR hag h₁ hl) hp (local_elem hR hag ht hl)
  | .keyPlace hx h₁ hp ht hj hk hρ => fun hπ =>
    have hl := within_lt hπ (hR.operand hπ.1 (Or.inr (Or.inr hx)))
    MayRead'.keyPlace hx (local_mayOut hR hag h₁ hl) hp (local_elem hR hag ht hl)
      (local_force hR hag hj (elem_reads hR hl ht)) hk hρ
  | .supplied hb hD hm hr hsh hf hu hρ => fun hπ =>
    MayRead'.supplied hb hD hm hr hsh hf
      (local_unit hR hag hu
        (fun r h => within_lt hπ (hR.read hπ.1 (MayRead'.supplied hb hD hm hr hsh hf hu h)))) hρ
termination_by structural h

end

end Local

/-! ## The fixpoint -/

section Fixpoint

variable {w : World} {A : Annotations}

/-- The places decided in the order of `μ`, each once: a good place changes when it may have a
`present` source in the world in which the places below it change as decided. A place that is not
good never changes. -/
noncomputable def chFixW (w : World) (A : Annotations) : Place → Prop :=
  (InvImage.wf (μ w A) wellFounded_lt).fix fun π rec =>
    GoodP w A π ∧ MayBePresent (w.withChanges (fun ρ => ∃ h : μ w A ρ < μ w A π, rec ρ h)) π

/-- The equation of `chFixW`. -/
theorem chFixW_eq (π : Place) : chFixW w A π ↔ GoodP w A π ∧
    MayBePresent (w.withChanges (fun ρ => μ w A ρ < μ w A π ∧ chFixW w A ρ)) π := by
  unfold chFixW
  rw [WellFounded.fix_eq]
  simp only [exists_prop]

/-- What a good place may be depends on the changing places only at the good places below it. -/
theorem mbp_local (hR : ∀ Ch, RankedWorld (w.withChanges Ch) A) {Ch₁ Ch₂ : Place → Prop}
    {π : Place} (hg : GoodP w A π)
    (hag : ∀ ρ, GoodP w A ρ → μ w A ρ < μ w A π → (Ch₁ ρ ↔ Ch₂ ρ))
    (h : MayBePresent (w.withChanges Ch₁) π) : MayBePresent (w.withChanges Ch₂) π := by
  obtain ⟨o, ho, hp⟩ := h
  refine ⟨o, ?_, hp⟩
  have hA : Agree (w.withChanges Ch₁) A Ch₂ (μ w A π) :=
    fun ρ hρ hlt => hag ρ (good_of_with hρ) hlt
  exact local_mayOut (hR Ch₁) hA ho ⟨good_with hg, le_refl _⟩

/-- The places decided in the order of `μ` are a fixpoint. -/
theorem chFixW_fix (hR : ∀ Ch, RankedWorld (w.withChanges Ch) A) :
    World.IsFix w A (chFixW w A) := by
  intro π
  rw [chFixW_eq]
  constructor
  · rintro ⟨hg, h⟩
    exact ⟨hg, mbp_local hR hg (fun ρ _ hlt => ⟨fun h => h.2, fun h => ⟨hlt, h⟩⟩) h⟩
  · rintro ⟨hg, h⟩
    exact ⟨hg, mbp_local hR hg (fun ρ _ hlt => ⟨fun h => ⟨hlt, h⟩, fun h => h.2⟩) h⟩

/-- A fixpoint is the places decided in the order of `μ`. -/
theorem chFixW_unique (hR : ∀ Ch, RankedWorld (w.withChanges Ch) A) {Ch : Place → Prop}
    (h : World.IsFix w A Ch) : Ch = chFixW w A := by
  have hC := chFixW_fix hR
  funext π
  apply propext
  induction π using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | h π ih =>
    rw [h π, hC π]
    constructor
    · rintro ⟨hg, hm⟩
      exact ⟨hg, mbp_local hR hg (fun ρ _ hlt => ih ρ hlt) hm⟩
    · rintro ⟨hg, hm⟩
      exact ⟨hg, mbp_local hR hg (fun ρ _ hlt => (ih ρ hlt).symm) hm⟩

/-- The places that change in every fixpoint are the places decided in the order of `μ`. -/
theorem chOfW_fixW (hR : ∀ Ch, RankedWorld (w.withChanges Ch) A) : chOfW w A = chFixW w A := by
  funext π
  apply propext
  constructor
  · intro h
    exact h _ (chFixW_fix hR)
  · intro h Ch hCh
    rw [chFixW_unique hR hCh]
    exact h

/-- The equation of `chOfW`, in a world that `μ` ranks for every `Ch`. -/
theorem chOfW_eq (hR : ∀ Ch, RankedWorld (w.withChanges Ch) A) (π : Place) :
    chOfW w A π ↔ GoodP w A π ∧
      MayBePresent (w.withChanges (fun ρ => μ w A ρ < μ w A π ∧ chOfW w A ρ)) π := by
  rw [chOfW_fixW hR]
  exact chFixW_eq π

/-- **The places that may change are a fixpoint.** -/
theorem fixW_exists (hR : ∀ Ch, RankedWorld (w.withChanges Ch) A) : World.IsFix w A (chOfW w A) := by
  rw [chOfW_fixW hR]
  exact chFixW_fix hR

/-- **The fixpoint is unique.** -/
theorem fixW_unique (hR : ∀ Ch, RankedWorld (w.withChanges Ch) A) {Ch : Place → Prop}
    (h : World.IsFix w A Ch) : Ch = chOfW w A := by
  rw [chOfW_fixW hR]
  exact chFixW_unique hR h

/-- At the fixpoint a place that changes may have a `present` source, at every place. -/
theorem fix_changes {Ch : Place → Prop} (h : World.IsFix w A Ch) {π : Place} (hc : Ch π) :
    MayBePresent (w.withChanges Ch) π :=
  ((h π).mp hc).2

/-- At the fixpoint a good place changes exactly when it may have a `present` source. -/
theorem fix_good {Ch : Place → Prop} (h : World.IsFix w A Ch) {π : Place} (hg : GoodP w A π) :
    Ch π ↔ MayBePresent (w.withChanges Ch) π :=
  ⟨fun hc => ((h π).mp hc).2, fun hm => (h π).mpr ⟨hg, hm⟩⟩

end Fixpoint

/-! ## The widening world -/

section Worlds

variable {c : Ctx} {A : Annotations} {Ch : Place → Prop}

/-- **`chOf` is a fixpoint of the widening world.** -/
theorem fix_exists (hS : Setup c A) :
    World.IsFix (Ctx.wideningCh c (fun _ => False)) A (chOf c A) :=
  fixW_exists (w := Ctx.wideningCh c (fun _ => False)) fun Ch => ranked_widening hS Ch

/-- **The fixpoint of the widening world is `chOf`.** -/
theorem fix_unique (hS : Setup c A) (h : World.IsFix (Ctx.wideningCh c (fun _ => False)) A Ch) :
    Ch = chOf c A :=
  fixW_unique (w := Ctx.wideningCh c (fun _ => False)) (fun Ch => ranked_widening hS Ch) h

end Worlds

end Fix

end QueryDepthW

end Lemma.Ir
