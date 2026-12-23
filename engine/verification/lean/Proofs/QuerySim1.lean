module
public import Proofs.QuerySimStepBasic
public import Proofs.QuerySimStepStrict
public import Proofs.QuerySimStepList
public import Proofs.QuerySimGiven
public import Proofs.QueryRankWorldPathInv
public import Proofs.QuerySimBarrierDefs

/-! The simulation of one world in another, part 1: one rule of a place
(`step_sim`), and the cases of the world rules that follow from what the places they read may be
in the target. The recursion over the derivations of the source is in `QuerySim.lean`; every case
here takes the coverage of what it reads as a premise. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- What the simulation needs at the places a source place depends on (`World.Dep`): `SimOkAtR` at
every target place each becomes, and `SimChange`. -/
def SimOkS (w₁ w₂ : World) (π : Place) : Prop :=
  (∀ ρ, World.Dep w₁ π ρ → ∀ ρ₂, PRel w₂ ρ ρ₂ → SimOkAtR w₁ w₂ ρ ρ₂) ∧ SimChange w₁ w₂ π

theorem SimOkS.dep {w₁ w₂ : World} {π ρ : Place} (h : SimOkS w₁ w₂ π)
    (hd : World.Dep w₁ π ρ) : SimOkS w₁ w₂ ρ :=
  ⟨fun τ hτ => h.1 τ (hd.trans hτ), fun Φ e l b hτ => h.2 Φ e l b (hd.trans hτ)⟩

theorem SimOkS.read {w₁ w₂ : World} {π ρ : Place} (h : SimOkS w₁ w₂ π)
    (hr : MayRead' w₁ π ρ) : SimOkS w₁ w₂ ρ :=
  h.dep (.read .here hr)

theorem SimOkS.at {w₁ w₂ : World} {π₁ π₂ : Place} (h : SimOkS w₁ w₂ π₁) (hπ : PRel w₂ π₁ π₂) :
    SimOkAtR w₁ w₂ π₁ π₂ :=
  h.1 π₁ .here π₂ hπ

/-- One rule of a place, followed in the target: every group of rules. -/
theorem step_sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    {M : Memo} {π₁ π₂ : Place} {rs : List Place} {o : Outcome}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂) (h : Step w₁.ctx M π₁ rs o)
    (he : ¬ π₁.IsElement) (hag : LocalAgree w₁ w₂ O₁ O₂ π₁) (ih : ReadsCov w₁ w₂ M rs)
    (hπ : PRel w₂ π₁ π₂) : StepCov w₂ π₂ rs o := by
  cases hg : π₁.expr.simGroup
  · exact (step_sim_basic hW h he hg hag ih hπ).all hnf.1
  · exact step_sim_strict hW h he hg hag ih hπ
  · exact (step_sim_list hW h he hg hag ih hπ).all hnf.1
  · exact step_sim_given hW hnf.1 hnf.2 h he hg hag ih hπ

namespace QuerySim

open QuerySimStepBasic QuerySimStepList QuerySimGiven

/-! ## Rigid values and `split` -/

theorem rigid_eq_left {w : World} {v v' : Value} (hr : v'.Rigid) (h : VRel w v v') : v = v' := by
  induction hr generalizing v with
  | scalar hv => exact (VRel.eq_of_view h (by rw [VRel.view h]; exact hv)).symm
  | range _ _ iha ihb =>
    cases h with
    | same => rfl
    | range h1 h2 => rw [iha h1, ihb h2]

theorem orel_rigid {w : World} {v : Value} {o' : Outcome} (hr : v.Rigid)
    (h : ORel w (.val v) o') : o' = .val v := by
  cases h with
  | val h => rw [QuerySimStepStrict.rigid_eq hr h]

theorem orel_eq_of_rigid {w : World} {o : Outcome} {v : Value} (hr : v.Rigid)
    (h : ORel w o (.val v)) : o = .val v := by
  cases h with
  | val h => rw [rigid_eq_left hr h]

/-- Outcomes related to outcomes that are apart are apart. -/
theorem apart_sim {w : World} {o₁ o₂ o₁' o₂' : Outcome} (h₁ : ORel w o₁ o₁')
    (h₂ : ORel w o₂ o₂') (hne : o₁.Apart o₂) : o₁'.Apart o₂' := by
  obtain ⟨hne, hr⟩ := hne
  rcases hr with ⟨v, rfl, hv⟩ | ⟨v, rfl, hv⟩
  · have e1 := orel_rigid hv h₁
    subst e1
    refine ⟨fun he => hne ?_, Or.inl ⟨v, rfl, hv⟩⟩
    subst he
    exact (orel_eq_of_rigid hv h₂).symm
  · have e2 := orel_rigid hv h₂
    subst e2
    refine ⟨fun he => hne ?_, Or.inr ⟨v, rfl, hv⟩⟩
    subst he
    exact orel_eq_of_rigid hv h₁

/-- `split`: two covered outcomes that are apart. -/
theorem split_cov {w : World} {π : Place} {o o₁ o₂ : Outcome} (h₁ : Covered w π o₁)
    (h₂ : Covered w π o₂) (hne : o₁.Apart o₂)
    (hv : ∀ v, o = .val v → v.Rigid) : Covered w π o := by
  rcases h₁ with ⟨o₁', m₁, r₁⟩ | ⟨hp, -⟩ | ⟨hp, -⟩
  · rcases h₂ with ⟨o₂', m₂, r₂⟩ | ⟨hp, -⟩ | ⟨hp, -⟩
    · exact Covered.of_mayOut (.split m₁ m₂ (apart_sim r₁ r₂ hne) hv)
    · exact Covered.free hp hv
    · exact Covered.free hp hv
  · exact Covered.free hp hv
  · exact Covered.free hp hv

/-! ## Definitions and `given` -/

theorem def_sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) {i i' : Instance} (hI : IRel w₂ i i')
    {D : Definition} (hD : w₁.ctx.prog.definitions[i.definition]? = some D) :
    w₂.ctx.prog.definitions[i'.definition]? = some D := by
  rw [IRel.definition hI, ← hW.prog]
  exact hD

theorem raise_orel {w : World} {c c' : Ctx} {Φ Ψ : Frame} {r : Requirement}
    (hr : r ≠ .present) : ORel w (c.raise Φ r) (c'.raise Ψ r) := by
  refine .violation fun hp => ?_
  obtain ⟨s, hs, hsp⟩ := hp
  simp only [Outcome.sources, List.mem_singleton] at hs
  subst hs
  exact absurd hsp hr

/-- `opened`. -/
theorem opened_cov {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) {Φ Ψ : Frame} {l : Nat}
    {fb : Option Expr} {D : Definition} {m : MemberDecl} {o : Outcome}
    (hag : LocalAgree w₁ w₂ O₁ O₂ ⟨Φ, .given l fb⟩) (hΦ : FRel w₂ Φ Ψ)
    (hb : Φ.instance.argument l = none)
    (hD : w₁.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hs : w₁.Unsettled Φ l m.ty)
    (hv : ∀ v, o = .val v → v.Rigid) :
    Covered w₂ ⟨Ψ, .given l fb⟩ o :=
  Covered.of_mayOut (.opened ((IRel.argument_none (FRel.instance hΦ) l) hb)
    (def_sim hW (FRel.instance hΦ) hD) hm (World.Unsettled.sim hW hag hb hΦ hs) hv)

/-- `AStep.supplied`. -/
theorem supplied_cov {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) {Φ Ψ : Frame} {l : Nat}
    {fb : Option Expr} {D : Definition} {m : MemberDecl} {o : Outcome}
    (hag : LocalAgree w₁ w₂ O₁ O₂ ⟨Φ, .given l fb⟩) (hΦ : FRel w₂ Φ Ψ)
    (hb : Φ.instance.argument l = none)
    (hD : w₁.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hs : w₁.Unsettled Φ l m.ty) (ho : Supplied w₁ Φ l m.ty o) :
    StepCov w₂ ⟨Ψ, .given l fb⟩ [] o := by
  have hb₂ := (IRel.argument_none (FRel.instance hΦ) l) hb
  have hD₂ := def_sim hW (FRel.instance hΦ) hD
  have hs₂ := World.Unsettled.sim hW hag hb hΦ hs
  have hr : ∀ r ∈ ([] : List Place), ∀ x, (fun _ => none : Memo) r = some x → MayOut w₂ r x := by
    intro r hr; simp at hr
  refine ⟨?_, by simp⟩
  cases ho with
  | shape =>
    exact Or.inl ⟨_, .step (AStep.supplied hb₂ hD₂ hm hs₂ .shape) hr, raise_orel (by simp)⟩
  | @rows dd hT =>
    refine Or.inl ⟨_, .step (AStep.supplied (fb := fb) hb₂ hD₂ hm hs₂ (.rows hT)) hr, ?_⟩
    rcases hs with hs | ⟨rv, f, -, hsh, hf, -⟩
    · obtain ⟨k, hk, ho⟩ := hW.sup₁ _ _ hs
      have ho₂ := (hag.keys k ⟨Φ, l, fb, rfl, hb, Or.inl hk⟩).1 ho
      obtain ⟨hn₁, hn₂⟩ := hW.noRows hs
      have h₁ := open_rows_unsited hW hn₂ ho₂ hk (by rw [← hW.prog]; exact hD) hm hT
      rw [Ctx.evidence_eq hW.prog.symm hW.ann.symm] at h₁
      have hk₂ := Key.Gen.matches hn₂ (FRel.keyOf hΦ l) hk
        (Evidence.KeyOf.rowsSited (hW.open₂ _ ho₂).2)
      have h₂ := open_rows_unsited hW hn₂ ho₂ hk₂ hD₂ hm hT
      simp only [World.possibleRow, hn₁, hn₂, h₁, h₂, or_self, ↓reduceIte]
      refine .val (.list rfl ?_)
      intro j a b ha hb'
      cases j with
      | zero =>
        cases ha
        cases hb'
        exact .ready (.inst (row_related hW.prog (FRel.instance hΦ)))
      | succ => simp at ha
    · have hnt := (QueryDepthW.Rank.RKP.shape_names hsh hf).2 dd
      rcases hT with ht | ht
      · exact absurd ht hnt.1
      · exact absurd ht hnt.2

/-- `AStep.openReads`. -/
theorem openReads_cov {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) {Φ Ψ : Frame} {l : Nat}
    {fb : Option Expr} {D : Definition} {m : MemberDecl} {rv : ReqVal}
    {f : Key × Nat × Nat × Int} {rs : List Place}
    (hag : LocalAgree w₁ w₂ O₁ O₂ ⟨Φ, .given l fb⟩) (hΦ : FRel w₂ Φ Ψ)
    (hb : Φ.instance.argument l = none)
    (hD : w₁.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hs : w₁.Supplies Φ l) (hsh : Shape w₁.ctx Φ.instance.definition l m.ty rv)
    (hf : rv.Names f)
    (hu : ∃ rs', UnitReads w₂ f rs' ∧ ∀ r ∈ rs, ∃ r' ∈ rs', PRel w₂ r r') :
    StepCov w₂ ⟨Ψ, .given l fb⟩ rs (w₁.ctx.raise Φ (.shape m.ty)) := by
  have hb₂ := (IRel.argument_none (FRel.instance hΦ) l) hb
  have hD₂ := def_sim hW (FRel.instance hΦ) hD
  have hs₂ := World.Supplies.sim hW hag hb hΦ hs
  have hsh₂ : Shape w₂.ctx Ψ.instance.definition l m.ty rv := by
    rw [IRel.definition (FRel.instance hΦ)]
    exact Shape.congr hW.prog hW.ann hsh
  obtain ⟨rs', hu₂, hrr⟩ := hu
  have hA := AStep.openReads (M := fun _ => none) (fb := fb) hb₂ hD₂ hm hs₂ hsh₂ hf hu₂
  have hr : ∀ r ∈ rs', ∀ x, (fun _ => none : Memo) r = some x → MayOut w₂ r x := by
    intro r _ x hx; cases hx
  refine ⟨Or.inl ⟨_, .step hA hr, raise_orel (by simp)⟩, fun r hrm => ?_⟩
  obtain ⟨r', hr', hpr⟩ := hrr r hrm
  exact ⟨r', hpr, MayRead'.step hA hr hr'⟩

/-! ## A member of an instance -/

/-- `AStep.member`. -/
theorem member_cov {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) {M : Memo} {Φ Ψ : Frame} {e : Expr}
    {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance} {D : Definition} {m : MemberDecl}
    {o : Outcome} (hΦ : FRel w₂ Φ Ψ) (hj : Covered w₂ ⟨Ψ, e⟩ (.val (.inst j)))
    (hD : w₁.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
    (h : M ⟨j.frame l, m.expr⟩ = some o) (hcov : HCov w₂ M [⟨Φ, e⟩, ⟨j.frame l, m.expr⟩]) :
    StepCov w₂ ⟨Ψ, .project e l ds ty⟩ [⟨Φ, e⟩, ⟨j.frame l, m.expr⟩] o := by
  obtain ⟨j', hj', hI⟩ := Covered.inst hj
  have hD₂ := def_sim hW hI hD
  have hc := hcov _ (by simp) _ h ⟨j'.frame l, m.expr⟩ ⟨rfl, FRel.ofInstance hI (some l)⟩
  have hA : ∀ o', AStep w₂ (memo1 ⟨j'.frame l, m.expr⟩ o') ⟨Ψ, .project e l ds ty⟩
      [⟨Ψ, e⟩, ⟨j'.frame l, m.expr⟩] o' :=
    fun o' => AStep.member hj' hD₂ hm (memo1_self _ _)
  obtain ⟨hcv, hrd⟩ := cov_lift (fun o' ho' => MayOut.step (hA o') (memo1_hr ho' _))
    (fun o' ho' => MayRead'.step (hA o') (memo1_hr ho' _) (by simp))
    (fun hrd t ht => ElemFrom.member hj' hD₂ hm hrd ht) hc
  obtain ⟨o', ho'⟩ := Covered.exists_mayOut hc
  refine ⟨hcv, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨⟨Ψ, e⟩, ⟨rfl, hΦ⟩, MayRead'.step (hA o') (memo1_hr ho' _) (by simp)⟩
  · exact ⟨⟨j'.frame l, m.expr⟩, ⟨rfl, FRel.ofInstance hI (some l)⟩, hrd⟩

/-! ## Elements -/

/-- What forcing a source thunk gives, covered by every related target thunk. -/
def ForceCov (w : World) (t : Thunk) (o : Outcome) : Prop :=
  ∀ t₂, TRel w t t₂ → ForceCovered w t₂ o

theorem forceOut_ready {w : World} {v : Value} {o : Outcome} (h : ForceOut w (.ready v) o) :
    o = .val v := by
  cases h; rfl

/-- `MayOut.element`: the binder at the position `0` in the target. -/
theorem element_cov {w₁ w : World} {O₁ O : Key → Prop}
    (hW : SimWorlds w₁ w O₁ O) {Ψ Ψl : Frame} {k : Nat} {l op : Expr} {t : Thunk}
    {o : Outcome} (hk : Ψ.bound[k]? = some ((.pending l Ψl, 0), op))
    (hel : ElemCov w ⟨Ψl, l⟩ t) (hF1 : ForceOut w₁ t o) (hF : ForceCov w t o) :
    Covered w ⟨Ψ, .binder k⟩ o := by
  cases hel with
  | @pending _ e Φt Ψt hEF hΦt =>
    rcases hF _ (.pending hΦt) with ⟨o', hFo, hor⟩ | ⟨e', Ψ', heq, hc⟩
    · exact Or.inl ⟨o', .element hk hEF hFo, hor⟩
    · cases heq
      exact (cov_pass (fun o' ho' => MayOut.element hk hEF (.pending ho'))
        (fun _ _ => MayRead'.element hk hEF) trivial hc).1
  | ordinary _ he ht =>
    refine Covered.of_mayOut (.unknown ⟨k, rfl, ?_⟩ (hW.force_data hF1 he ht))
    simp [Frame.positions, hk]
  | scalar hv =>
    have he := forceOut_ready hF1
    subst he
    refine Covered.of_mayOut (.unknown ⟨k, rfl, ?_⟩ (fun v' h' => by cases h'; exact hv))
    simp [Frame.positions, hk]
  | ready hEF hFo hor =>
    have he := forceOut_ready hF1
    subst he
    exact Or.inl ⟨_, .element hk hEF hFo, hor⟩

/-- `MayOut.pick`: a pick from a list that may have a `present` source in the target. -/
theorem pick_cov {w₁ w : World} {O₁ O : Key → Prop}
    (hW : SimWorlds w₁ w O₁ O) {Ψ : Frame} {x l : Expr} {o₁ : Outcome} {t : Thunk}
    {o : Outcome} (hx : x.picksFrom? = some l) (h₁ : MayOut w ⟨Ψ, l⟩ o₁) (hp : o₁.HasPresent)
    (hel : ElemCov w ⟨Ψ, l⟩ t) (hF1 : ForceOut w₁ t o) (hF : ForceCov w t o) :
    Covered w ⟨Ψ, x⟩ o := by
  cases hel with
  | @pending _ e Φt Ψt hEF hΦt =>
    rcases hF _ (.pending hΦt) with ⟨o', hFo, hor⟩ | ⟨e', Ψ', heq, hc⟩
    · exact Or.inl ⟨o', .pick hx h₁ hp hEF hFo, hor⟩
    · cases heq
      exact (cov_lift (fun o' ho' => MayOut.pick hx h₁ hp hEF (.pending ho'))
        (fun _ _ => MayRead'.pick hx h₁ hp hEF) (fun _ _ ht => ElemFrom.picked hx h₁ hp hEF ht)
        hc).1
  | ordinary _ he ht =>
    exact Covered.of_mayOut (.pickFree hx h₁ hp (hW.force_data hF1 he ht))
  | scalar hv =>
    have he := forceOut_ready hF1
    subst he
    exact Covered.of_mayOut (.pickFree hx h₁ hp (fun v' h' => by cases h'; exact hv))
  | ready hEF hFo hor =>
    have he := forceOut_ready hF1
    subst he
    exact Or.inl ⟨_, .pick hx h₁ hp hEF hFo, hor⟩

/-- An element covered at a list place that the source forces to an instance: an element that the
list place may hold may be a related instance, reading related places. -/
theorem elem_inst {w₁ w : World} {O₁ O : Key → Prop}
    (hW : SimWorlds w₁ w O₁ O) {L : Place} {t : Thunk} {j : Instance}
    (hel : ElemCov w L t) (hF1 : ForceOut w₁ t (.val (.inst j)))
    (hF : ForceCov w t (.val (.inst j))) :
    ∃ t'' j', ElemFrom w L t'' ∧ ForceOut w t'' (.val (.inst j')) ∧ IRel w j j' ∧
      ∀ r ∈ t.reads, ∃ r' ∈ t''.reads, PRel w r r' := by
  cases hel with
  | @pending _ e Φt Ψt hEF hΦt =>
    have hrd : ∀ r ∈ (Thunk.pending e Φt).reads, ∃ r' ∈ (Thunk.pending e Ψt).reads,
        PRel w r r' := by
      intro r hr
      simp only [Thunk.reads, List.mem_singleton] at hr
      subst hr
      exact ⟨⟨Ψt, e⟩, by simp [Thunk.reads], ⟨rfl, hΦt⟩⟩
    rcases hF _ (.pending hΦt) with ⟨o', hFo, hor⟩ | ⟨e', Ψ', heq, hc⟩
    · cases hor with
      | val hvv =>
        obtain ⟨j', rfl, hI⟩ := VRel.inst_left hvv
        exact ⟨_, j', hEF, hFo, hI, hrd⟩
    · cases heq
      obtain ⟨j', hj', hI⟩ := Covered.inst hc
      exact ⟨_, j', hEF, .pending hj', hI, hrd⟩
  | ordinary _ he ht =>
    exact absurd rfl ((hW.force_data hF1 he ht _ rfl).ne_inst j)
  | scalar hv =>
    have he := forceOut_ready hF1
    cases he
    exact absurd rfl (hv.ne_inst j)
  | ready hEF hFo hor =>
    have he := forceOut_ready hF1
    cases he
    cases hor with
    | val hvv =>
      obtain ⟨j', rfl, hI⟩ := VRel.inst_left hvv
      exact ⟨_, j', hEF, hFo, hI, by simp [Thunk.reads]⟩

/-- `MayOut.product`. -/
theorem product_cov {w : World} {Ψ : Frame} {l b : Expr} {o₁ o : Outcome}
    (h₁ : MayOut w ⟨Ψ, l⟩ o₁) (hp : o₁.HasPresent)
    (hc : Covered w ⟨Ψ.extend (.product l b) (.pending l Ψ) 0, b⟩ o) :
    Covered w ⟨Ψ, .product l b⟩ o :=
  (cov_pass (fun _ ho' => MayOut.product h₁ hp ho') (fun _ _ => MayRead'.body rfl h₁ hp)
    ⟨rfl, _, _, rfl⟩ hc).1

/-- The binder of a related frame bound at the position `0` is bound to a related list. -/
theorem bound_zero {w : World} {Φ Ψ : Frame} (hΦ : FRel w Φ Ψ) {k : Nat} {l op : Expr}
    {Ψl : Frame} (hk : Φ.bound[k]? = some ((.pending l Ψl, 0), op)) :
    ∃ Ψl', Ψ.bound[k]? = some ((.pending l Ψl', 0), op) ∧ FRel w Ψl Ψl' := by
  obtain ⟨t', j', hk', hr⟩ := FRel.bound hΦ k hk
  rcases hr with ⟨rfl, htr⟩ | ⟨h0, -⟩
  · cases htr with
    | same => exact ⟨_, hk', .same⟩
    | pending h => exact ⟨_, hk', h⟩
  · exact absurd rfl h0

end QuerySim

end Lemma.Ir
