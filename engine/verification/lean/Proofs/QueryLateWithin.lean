module

public import Proofs.QueryLateHold
public import Proofs.QueryRankLate

/-! **What a place asks for next satisfies every check that its own frame satisfies** (`Late.Within`).
The check is any that the world keeps (`Hold.WorldCheck`), so a place that is asked for while the
records of others are made is in a made frame when the place that asks for it is. -/

@[expose] public section

namespace Lemma.Ir.Late

open Classical
open QueryDepthW QueryDepthW.Family FrameHold StepPrefix RankPrefix

variable {w : World} {A : Annotations}

/-- The frame of `ρ` satisfies every check of the world that the frame of `π` satisfies. -/
def Within (w : World) (A : Annotations) (π ρ : Place) : Prop :=
  ∀ C, Hold.WorldCheck w A C → HoldF C π.frame → HoldF C ρ.frame

theorem Within.refl (π : Place) : Within w A π π := fun _ _ h => h

theorem Within.trans {π ρ σ : Place} (h : Within w A π ρ) (h' : Within w A ρ σ) : Within w A π σ :=
  fun C H hF => h' C H (h C H hF)

theorem Within.same {Φ : Frame} {e e' : Expr} : Within w A ⟨Φ, e⟩ ⟨Φ, e'⟩ := fun _ _ h => h

theorem within_read (hR : RankedWorld w A) {π ρ : Place} (hg : GoodP w A π) (h : MayRead' w π ρ) :
    Within w A π ρ := fun _ H hF => Hold.hold_mayRead H hR h hg hF

theorem within_elem (hR : RankedWorld w A) {π : Place} {e : Expr} {Ψ : Frame} (hg : GoodP w A π)
    (h : ElemFrom w π (.pending e Ψ)) : Within w A π ⟨Ψ, e⟩ :=
  fun _ H hF => pending_frame (Hold.hold_elem H hR h hg hF)

theorem within_body {Φ : Frame} {e l b : Expr} (hg : GoodP w A ⟨Φ, e⟩) (hb : e.bodyOp? = some (l, b))
    (hp : MayBePresent w ⟨Φ, l⟩) : Within w A ⟨Φ, e⟩ ⟨Φ.extend e (.pending l Φ) 0, b⟩ :=
  fun _ H hF => HoldF.extend hF (.pending hF) (H.pend hg hb hp hF)

theorem within_element {Φ : Frame} {k j : Nat} {l : Expr} {Ψ : Frame} {op : Expr}
    (hk : Φ.bound[k]? = some ((.pending l Ψ, j), op)) : Within w A ⟨Φ, .binder k⟩ ⟨Ψ, l⟩ :=
  fun _ _ hF => pending_frame (bound_frame hF hk)

/-- A member of an instance that a good place may be. -/
theorem within_member (hR : RankedWorld w A) {Φ : Frame} {e x : Expr} {j : Instance} {l : Nat}
    {b : Expr} (hg : GoodP w A ⟨Φ, e⟩) (h : MayOut w ⟨Φ, e⟩ (.val (.inst j))) :
    Within w A ⟨Φ, x⟩ ⟨j.frame l, b⟩ :=
  fun _ H hF => (HoldV.inst_inv (Hold.hold_mayOut H hR h hg hF)).frame l

/-- An element of a list that the list place of an operator may be, when it does not change. -/
theorem within_listed (hR : RankedWorld w A) {Φ : Frame} {x l b : Expr} {v : Value} {ts : List Thunk}
    (hg : GoodP w A ⟨Φ, x⟩) (hb : x.bodyOp? = some (l, b)) (hc : ¬ w.Changes ⟨Φ, l⟩)
    (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) {i : Nat} {t : Thunk}
    (ht : ts[i]? = some t) : Within w A ⟨Φ, x⟩ ⟨Φ.extend x t (i + 1), b⟩ := fun _ H hF =>
  have hgl := (hR.operand hg (Or.inl (by rw [hb]; rfl))).1
  HoldF.extend hF (HoldV.asList_inv (Hold.hold_mayOut H hR hl hgl hF) hv _ (List.mem_of_getElem? ht))
    (H.list hg hb hF hc hl hv ht)

/-- The place of a pending element of a list that a good place in the frame may be. -/
theorem within_reads (hR : RankedWorld w A) {Φ : Frame} {x l : Expr} {v : Value} {ts : List Thunk}
    (hg : GoodP w A ⟨Φ, l⟩) (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) {t : Thunk}
    (ht : t ∈ ts) {σ : Place} (hσ : σ ∈ t.reads) : Within w A ⟨Φ, x⟩ σ := fun _ H hF =>
  reads_at (HoldV.asList_inv (Hold.hold_mayOut H hR hl hg hF) hv _ ht) _ hσ

/-- A key place of an instance that an element of such a list may be. -/
theorem within_key (hR : RankedWorld w A) {Φ : Frame} {x l : Expr} {v : Value} {ts : List Thunk}
    (hg : GoodP w A ⟨Φ, l⟩) (hc : ¬ w.Changes ⟨Φ, l⟩) (hl : MayOut w ⟨Φ, l⟩ (.val v))
    (hv : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) {j : Instance}
    (hj : ForceOut w t (.val (.inst j))) {ps : List Place} (hk : keyPlaces w.ctx.prog j = some ps)
    {σ : Place} (hσ : σ ∈ ps) : Within w A ⟨Φ, x⟩ σ := fun _ H hF =>
  have hT := HoldV.asList_inv (Hold.hold_mayOut H hR hl hg hF) hv _ ht
  keyPlaces_sit (HoldV.inst_inv (Hold.hold_force H hR hj hT
    (Hold.elem_good hR hg (.list hl hv ht fun _ => hc)))) hk _ hσ

/-! ## A read after a prefix -/

section Prefix

variable {c : Ctx} {M : Memo} {C : Check}

theorem instNext_hold {pre : List Place} {i : Instance} {s : Key} {σ : Place}
    (hM : ∀ r ∈ pre, HoldF C r.frame → ∀ o, M r = some o → HoldO C o) (hi : HoldI C i)
    (h : InstNext c M pre i s σ) : HoldF C σ.frame := by
  cases h with
  | app _ => exact hi.frameOf _
  | list _ _ => exact hi.frame _
  | row _ _ hp hm ht hσ =>
    exact reads_at (HoldV.list_inv (hM _ hp (hi.frame _) _ hm) _ (List.mem_of_getElem? ht)) _ hσ

theorem instanceAt_hold {pre : List Place} {q : Key} {i : Instance} {rsI : List Place}
    (hroot : C.inst (.mk c.prog.root [] []))
    (hM : ∀ r ∈ pre, HoldF C r.frame → ∀ o, M r = some o → HoldO C o)
    (h : InstanceAt c M q i rsI) (hrs : ∀ r ∈ rsI, r ∈ pre) : HoldI C i :=
  (instanceAt_sit (sound_restrict hM) hroot (h.congr (eqOn_restrict_sub hrs))).1

/-- **The prefix form of `FrameHold.step_hold`**: a read after `pre` is in a frame that satisfies `C`
when the frame of `π` does, the root satisfies `C.inst`, the outcomes of `pre` in frames that satisfy
`C` satisfy it, and `C.bind` holds of the elements of the lists that `π` reads in its frame in
`pre`. -/
theorem readVia_hold {pre : List Place} {π σ : Place} (hroot : C.inst (.mk c.prog.root [] []))
    (hbind : ∀ l b v ts, π.expr.bodyOp? = some (l, b) → (⟨π.frame, l⟩ : Place) ∈ pre →
      M ⟨π.frame, l⟩ = some (.val v) → v.asList? = some ts → ∀ (j : Nat) (t : Thunk),
        ts[j]? = some t → C.bind π.frame π.expr t (j + 1))
    (hM : ∀ r ∈ pre, HoldF C r.frame → ∀ o, M r = some o → HoldO C o)
    (hF : HoldF C π.frame) (h : ReadVia c M pre π σ) : HoldF C σ.frame := by
  cases h with
  | part _ _ => exact hF
  | size _ _ _ _ => exact hF
  | «name» _ _ _ => exact hF.instance'.frame _
  | binder _ ht hσ => exact reads_at (hF.binder ht) _ hσ
  | arg _ hb hσ => exact reads_at (hF.instance'.argument hb) _ hσ
  | member _ hp hj _ _ => exact (HoldV.inst_inv (hM _ hp hF _ hj)).frame _
  | elem hb hp hl hv ht =>
    have hmem := List.mem_of_getElem? ht
    exact HoldF.extend hF (HoldV.asList_inv (hM _ hp hF _ hl) hv _ hmem)
      (hbind _ _ _ _ hb hp hl hv _ _ ht)
  | pick _ hp hl hv ht hσ => exact reads_at (HoldV.asList_inv (hM _ hp hF _ hl) hv _ ht) _ hσ
  | keyPlace _ hp hl hv ht hj hrt hk hσ =>
    have hT := HoldV.asList_inv (hM _ hp hF _ hl) hv _ ht
    have hJ := HoldV.inst_inv
      (forces_sit (sound_restrict hM) (hj.congr (eqOn_restrict_sub hrt)) hT).1
    exact keyPlaces_sit hJ hk _ hσ
  | unitSize _ _ hp hj => exact (HoldV.inst_inv (hM _ hp hF _ hj)).sizeFrame
  | supplied _ _ _ _ _ hv =>
    cases hv with
    | next _ _ hi hrs hn => exact instNext_hold hM (instanceAt_hold hroot hM hi hrs) hn
    | size _ hi hrs => exact (instanceAt_hold hroot hM hi hrs).sizeFrame

end Prefix

/-- A read after outcomes of good places, when the list that the rule walks does not change. -/
theorem via_within (hR : RankedWorld w A) {M : Memo} {pre : List Place} {π σ : Place} (hg : GoodP w A π)
    (hgp : ∀ r ∈ pre, GoodP w A r) (hpre : ∀ r ∈ pre, ∀ o, M r = some o → MayOut w r o)
    (hbody : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
    (h : ReadVia w.ctx M pre π σ) : Within w A π σ := fun _ H hF =>
  readVia_hold H.root
    (fun l b _ _ hb hp hm hv _ _ ht => H.list hg hb hF (hbody l b hb) (hpre _ hp _ hm) hv ht)
    (fun r hr hFr o hM => Hold.hold_mayOut H hR (hpre r hr o hM) (hgp r hr) hFr) hF h

/-- **The read `rs[k]` of a step at a good place**, when the reads before it have outcomes of the world,
the step takes nothing through the value of a place whose late reads it would need, and the list that it
walks does not change. -/
theorem step_within (F : FamWorld w A) {M : Memo} {π σ : Place} {rs : List Place} {o : Outcome}
    {k : Nat} (hg : GoodP w A π) (hs : Step w.ctx M π rs o) (hk : rs[k]? = some σ)
    (hpre : ∀ j < k, ∀ r o', rs[j]? = some r → M r = some o' → MayOut w r o')
    (hthr : ∀ x, π.expr.through? = some x → (∀ t ks, π.expr ≠ .lookup t ks) → ¬ w.CutAt π.frame x)
    (hbody : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩) :
    Within w A π σ := by
  refine via_within F.ranked hg (fun r hr => ?_) (fun r hr o hM => ?_) hbody (step_readVia hs hk)
  · obtain ⟨i, hi, hri⟩ := mem_take_index hr
    exact (step_rank_prefix F hg hs hri (fun j hj => hpre j (hj.trans hi)) hthr
      fun l b hb hc => hbody l b hb hc.2).1
  · obtain ⟨i, hi, hri⟩ := mem_take_index hr
    exact hpre i hi r o hri hM

end Lemma.Ir.Late
