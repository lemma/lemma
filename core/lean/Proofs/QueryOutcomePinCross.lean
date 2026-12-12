module
public import Proofs.QueryOutcomePinCrossBase

/-! Part OE of goal 5, run 24b: **`PinCross`**. Every outcome of a good place of the widening world
(`Ctx.widening`) is an outcome of the place in the accepting world (`Ctx.accepting`), or a value that
is not rigid at a place that may have a `present` source there (`cov`). By induction on `μ` of the
widening world (`RankedWorld`: what a good place reads is good and below it), and, at one place, on
the ways the place may be (`mayOut_cov`): the rule of the place (`step_cov`, `aStep_cov`); a value
read through a value read on its own (`member`, `head`, `tail`, `found`, `keys`), where the instance
or the list read may have a `present` source in the accepting world, and then so may the place; and
the ways of a place that may still change, which the accepting world has as well.

Then `PinCross`: a good place that does not change in the accepting world may have no `present`
source there (`fix_good`), so a value it has in the widening world it has in the accepting world,
whose outcomes there are one (`pin_accepting`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeChain

namespace PinCrossProof

open QueryDepthW QueryDepthW.QueryTwo QueryDepthW.Rank QueryDepthW.Fix

variable {c : Ctx} {A : Annotations} {L : Limits}

/-! ## The two worlds -/

theorem supplies_acc {Φ : Frame} {l : Nat} (h : (c.widening A L).Supplies Φ l) :
    (c.accepting A L).Supplies Φ l := by
  obtain ⟨k, hk, hO⟩ := h
  exact ⟨k, hk, hO.2.2⟩

theorem unsettled_acc (hS : Setup c A L) {Φ : Frame} {l : Nat} {T : Ty}
    (h : (c.widening A L).Unsettled Φ l T) : (c.accepting A L).Unsettled Φ l T := by
  rcases h with h | ⟨rv, f, hr, -, -, -⟩
  · exact Or.inl (supplies_acc h)
  · exact unsettled_of_req hS hr

/-! ## Outcomes with a `present` source -/

theorem strict_present {os : List Outcome} {y : Outcome} (hy : y ∈ os) (hp : y.HasPresent)
    (f : List Value → Option Outcome) : ∃ o, strict os f = some o ∧ o.HasPresent := by
  obtain ⟨S, hS, rfl⟩ := hasPresent_violation hp
  have hv : ¬ os.all Outcome.IsVal = true := by
    intro h
    have := List.all_eq_true.mp h _ hy
    simp [Outcome.IsVal] at this
  obtain ⟨o, ho⟩ := combined_isSome hv
  refine ⟨o, ?_, ?_⟩
  · have hf : os.all Outcome.IsVal = false := by simpa using hv
    simp only [strict, hf, Bool.false_eq_true, ite_false]
    exact ho
  · obtain ⟨s, hs, hr⟩ := hp
    exact ⟨s, (combined_src ho).mpr ⟨_, hy, hs⟩, hr⟩

theorem zip_at {ps : List Place} {oks : List Outcome} {f : Place → Outcome → Outcome} {n : Nat}
    {x : Outcome} (h : (List.zipWith f ps oks)[n]? = some x) :
    ∃ p y, ps[n]? = some p ∧ oks[n]? = some y ∧ x = f p y := by
  rw [List.getElem?_zipWith] at h
  cases hp : ps[n]? <;> cases hy : oks[n]? <;> simp_all

theorem zip_get {ps : List Place} {oks : List Outcome} {f : Place → Outcome → Outcome} {n : Nat}
    {p : Place} {y : Outcome} (hp : ps[n]? = some p) (hy : oks[n]? = some y) :
    (List.zipWith f ps oks)[n]? = some (f p y) := by
  rw [List.getElem?_zipWith, hp, hy]

/-! ## The elements and keys of `unique` and `index` -/

/-- The elements of `unique` and `index`, and the members of their keys, in the accepting world:
the same outcomes, or outcomes one of which has a `present` source. -/
theorem keysW_cov (hS : Setup c A L) : ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome},
    KeysW (c.widening A L) ts rs os →
    (∀ r ∈ rs, ∀ o', MayOut (c.widening A L) r o' → Cov (c.accepting A L) r o') →
    ∃ rs' os', KeysW (c.accepting A L) ts rs' os' ∧ (os' = os ∨ ∃ y ∈ os', y.HasPresent)
  | _, _, _, .nil, _ => ⟨_, _, KeysW.nil, Or.inl rfl⟩
  | _, _, _, .cons (t := t) (j := j) (ps := ps) (oks := oks) hf hp hl hk hr, IH => by
    obtain ⟨rr', os', hK', hos⟩ := keysW_cov hS hr
      (fun r hm => IH r (List.mem_append_right _ hm))
    have hT : ForceOut (c.accepting A L) t (.val (.inst j)) ∨
        ∃ p, ForceOut (c.accepting A L) t p ∧ p.HasPresent := by
      cases hf with
      | ready => exact Or.inl ForceOut.ready
      | pending hm =>
        rcases IH _ (by simp [Thunk.reads]) _ hm with h' | ⟨hmb, -⟩
        · exact Or.inl (ForceOut.pending h')
        · obtain ⟨p, hp', hpp⟩ := hmb
          exact Or.inr ⟨p, ForceOut.pending hp', hpp⟩
    have hkC : ∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x →
        Cov (c.accepting A L) p x := fun n p x hpn hxn =>
      IH p (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getElem? hpn))) x
        (hk n p x hpn hxn)
    rcases hT with hT | ⟨p, hT, hpp⟩
    · by_cases hall : ∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x →
          MayOut (c.accepting A L) p x
      · refine ⟨_, _, KeysW.cons hT hp hl hall hK', ?_⟩
        rcases hos with rfl | ⟨y, hy, hyp⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ (List.mem_append_right _ hy), hyp⟩
      · push Not at hall
        obtain ⟨n, p, x, hpn, hxn, hnx⟩ := hall
        let g : Place → Outcome → Outcome := fun p x =>
          if MayOut (c.accepting A L) p x then x else presentOf (c.accepting A L) p
        have hmb : MayBePresent (c.accepting A L) p := by
          rcases hkC n p x hpn hxn with h' | ⟨h', -⟩
          · exact absurd h' hnx
          · exact h'
        have hl' : (List.zipWith g ps oks).length = ps.length := by
          rw [List.length_zipWith, hl, Nat.min_self]
        have hk' : ∀ (n : Nat) p x, ps[n]? = some p → (List.zipWith g ps oks)[n]? = some x →
            MayOut (c.accepting A L) p x := by
          intro n' p' x' hp' hx'
          obtain ⟨p'', y, hp'', hy, rfl⟩ := zip_at hx'
          rw [hp'] at hp''
          cases hp''
          by_cases hm : MayOut (c.accepting A L) p' y
          · simp only [g, hm, ↓reduceIte]
          · simp only [g, hm, ↓reduceIte]
            rcases hkC n' p' y hp' hy with h' | ⟨h', -⟩
            · exact absurd h' hm
            · exact (presentOf_spec h').1
        refine ⟨_, _, KeysW.cons hT hp hl' hk' hK', Or.inr ⟨g p x, ?_, ?_⟩⟩
        · apply List.mem_cons_of_mem
          apply List.mem_append_left
          exact List.mem_of_getElem? (zip_get hpn hxn)
        · simp only [g, hnx, ↓reduceIte]
          exact (presentOf_spec hmb).2
    · exact ⟨_, _, KeysW.none hT (hasPresent_noValue hpp) hK',
        Or.inr ⟨p, List.mem_cons_self .., hpp⟩⟩
  | _, _, _, .none (t := t) (o := o) hf hn hr, IH => by
    obtain ⟨rr', os', hK', hos⟩ := keysW_cov hS hr
      (fun r hm => IH r (List.mem_append_right _ hm))
    have hT : ForceOut (c.accepting A L) t o := by
      cases hf with
      | ready => exact absurd rfl (hn _)
      | pending hm => exact ForceOut.pending ((IH _ (by simp [Thunk.reads]) _ hm).noValue hn)
    refine ⟨_, _, KeysW.none hT hn hK', ?_⟩
    rcases hos with rfl | ⟨y, hy, hyp⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hyp⟩
termination_by structural _ _ _ h => h

/-! ## Forcing an element -/

/-- Forcing an element of a list, in the accepting world: the same outcome, or one with a `present`
source. -/
theorem forces_cov {π : Place} {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M t rt o)
    (hr : ∀ r ∈ rt, ∀ o', M r = some o' → MayOut (c.widening A L) r o')
    (IH : ∀ r ∈ rt, ∀ o', MayOut (c.widening A L) r o' → Cov (c.accepting A L) r o')
    (K : ∀ (M' : Memo) o', Forces M' t rt o' →
      (∀ r x, M' r = some x → MayOut (c.accepting A L) r x) → MayOut (c.accepting A L) π o') :
    Cov (c.accepting A L) π o := by
  cases h with
  | ready => exact Or.inl (K (fun _ => none) _ Forces.ready (fun _ _ h => by cases h))
  | @pending e Ψ _ hm =>
    rcases IH _ (List.mem_singleton_self _) _ (hr _ (List.mem_singleton_self _) _ hm) with
      h' | ⟨hmb, -⟩
    · exact Or.inl (K _ _ forces_single fun r x hx => single_reads h' [r] r (by simp) x hx)
    · obtain ⟨p, hp, hpp⟩ := hmb
      exact cov_of_present (K _ _ forces_single fun r x hx => single_reads hp [r] r (by simp) x hx)
        hpp _

/-! ## The rules of a place -/

theorem not_elem_project {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} :
    ¬ Place.IsElement ⟨Φ, .project e l ds ty⟩ := by
  rintro ⟨k, hk, -⟩
  cases hk

/-- **A rule of a place of the widening world, in the accepting world**: when what it reads is
covered there, so is its outcome. -/
theorem aStep_cov (hS : Setup c A L) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hA : AStep (c.widening A L) M π rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut (c.widening A L) r o')
    (IH : ∀ r ∈ rs, ∀ o', MayOut (c.widening A L) r o' → Cov (c.accepting A L) r o') :
    Cov (c.accepting A L) π o := by
  cases hA with
  | step h he _ hd => exact step_cov hS h he hd fun r hm o' hM => IH r hm o' (hr r hm o' hM)
  | supplied hb hD hm hs _ =>
    exact cov_of_all (fun o hv => MayOut.opened (w := c.accepting A L) hb hD hm
      (unsettled_acc hS hs) hv) _
  | openReads hb hD hm hs _ _ _ =>
    exact cov_of_all (fun o hv => MayOut.opened (w := c.accepting A L) hb hD hm
      (Or.inl (supplies_acc hs)) hv) _
  | @member _ Φ e l ds ty j D m _ hj hD hm h =>
    rcases IH _ (by simp) _ hj with hj' | ⟨hmb, -⟩
    · rcases IH _ (by simp) _ (hr _ (by simp) _ h) with h' | ⟨hmb', -⟩
      · exact Or.inl (MayOut.step (AStep.member hj' hD hm (single_eq _ _)) (single_reads h' _))
      · obtain ⟨p, hp, hpp⟩ := hmb'
        exact cov_of_present (MayOut.step (AStep.member hj' hD hm (single_eq _ _))
          (single_reads hp _)) hpp _
    · obtain ⟨p, hp, hpp⟩ := hmb
      exact cov_of_present (MayOut.step (AStep.step (Step.projectNone (single_eq _ _)
        (hasPresent_noValue hpp)) not_elem_project (fun _ _ hb => by cases hb)
        (hasPresent_depth hpp _)) (single_reads hp _)) hpp _
  | @head _ Φ l v t ts rt _ hl hv h =>
    rcases IH _ (List.mem_cons_self ..) _ hl with hl' | ⟨hmb, -⟩
    · exact forces_cov h (fun r hm => hr r (List.mem_cons_of_mem _ hm))
        (fun r hm => IH r (List.mem_cons_of_mem _ hm))
        fun M' o' hf hr' => MayOut.step (AStep.head hl' hv hf) fun r _ x hx => hr' r x hx
    · obtain ⟨p, hp, hpp⟩ := hmb
      exact cov_of_all (fun o hv => MayOut.pickFree (x := .first l) rfl hp hpp hv) _
  | @tail _ Φ l v t ts rt _ hl hv ht h =>
    rcases IH _ (List.mem_cons_self ..) _ hl with hl' | ⟨hmb, -⟩
    · exact forces_cov h (fun r hm => hr r (List.mem_cons_of_mem _ hm))
        (fun r hm => IH r (List.mem_cons_of_mem _ hm))
        fun M' o' hf hr' => MayOut.step (AStep.tail hl' hv ht hf) fun r _ x hx => hr' r x hx
    · obtain ⟨p, hp, hpp⟩ := hmb
      exact cov_of_all (fun o hv => MayOut.pickFree (x := .last l) rfl hp hpp hv) _
  | @found _ Φ l cond v ts k t rt _ hl hv ht hf hc h _ =>
    rcases IH _ (by simp) _ hl with hl' | ⟨hmb, -⟩
    · by_cases hca : (c.accepting A L).Changes ⟨Φ, l⟩
      · exact cov_of_all (fun o hv => MayOut.changing (e := .find l cond) rfl hca hv) _
      have hf' : ∀ k' t', k' < k → ts[k']? = some t' → MayOut (c.accepting A L)
          ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)) :=
        fun k' t' hk ht' => (IH _ (found_mem (Nat.le_of_lt hk) ht') _ (hf k' t' hk ht')).rigid
          (rigid_bool _)
      have hc' : MayOut (c.accepting A L) ⟨Φ.extend (.find l cond) t (k + 1), cond⟩
          (.val (.bool true)) := (IH _ (found_mem (Nat.le_refl k) ht) _ hc).rigid (rigid_bool _)
      exact forces_cov h (fun r hm => hr r (List.mem_append_right _ hm))
        (fun r hm => IH r (List.mem_append_right _ hm))
        fun M' o' hfo hr' => MayOut.step (AStep.found hl' hv ht hf' hc' hfo hca)
          fun r _ x hx => hr' r x hx
    · obtain ⟨p, hp, hpp⟩ := hmb
      exact cov_of_all (fun o hv => MayOut.pickFree (x := .find l cond) rfl hp hpp hv) _
  | @keys _ Φ x l b v ts rs' os _ hx hl hv hK ho =>
    rcases IH _ (List.mem_cons_self ..) _ hl with hl' | ⟨hmb, -⟩
    · obtain ⟨rs'', os', hK', hos⟩ := keysW_cov hS hK
        (fun r hm => IH r (List.mem_cons_of_mem _ hm))
      rcases hos with rfl | ⟨y, hy, hyp⟩
      · exact Or.inl (MayOut.step (M := fun _ => none) (AStep.keys hx hl' hv hK' ho)
          (none_reads _))
      · obtain ⟨o', ho', hp'⟩ := strict_present hy hyp (keyedOut (c.accepting A L).ctx Φ b)
        exact cov_of_present (MayOut.step (M := fun _ => none) (AStep.keys hx hl' hv hK' ho')
          (none_reads _)) hp' _
    · obtain ⟨p, hp, hpp⟩ := hmb
      have hn := hasPresent_noValue hpp
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact cov_of_present (MayOut.step (AStep.step (Step.uniqueNone (single_eq _ _) hn)
          (by rintro ⟨k, hk, -⟩; cases hk) (fun _ _ hb => by cases hb)
          (hasPresent_depth hpp _)) (single_reads hp _)) hpp _
      · exact cov_of_present (MayOut.step (AStep.step (Step.indexNone (single_eq _ _) hn)
          (by rintro ⟨k, hk, -⟩; cases hk) (fun _ _ hb => by cases hb)
          (hasPresent_depth hpp _)) (single_reads hp _)) hpp _

/-! ## The ways a place may be -/

/-- `product` of a list that may still change, in the accepting world. -/
theorem product_cov (hR : RankedWorld (c.widening A L) A) {Φ : Frame} {l b : Expr}
    {o₁ o : Outcome} (hg : GoodP (c.widening A L) A ⟨Φ, .product l b⟩)
    (IH : ∀ ρ, μ (c.widening A L) A ρ < μ (c.widening A L) A ⟨Φ, .product l b⟩ →
      GoodP (c.widening A L) A ρ → ∀ o, MayOut (c.widening A L) ρ o → Cov (c.accepting A L) ρ o)
    (h₁ : MayOut (c.widening A L) ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
    (ho : MayOut (c.widening A L) ⟨Φ.extend (.product l b) (.pending l Φ) 0, b⟩ o) :
    Cov (c.accepting A L) ⟨Φ, .product l b⟩ o := by
  have h := hR.operand (l := l) hg (Or.inl rfl)
  obtain ⟨p, hp', hpp⟩ := (IH _ h.2 h.1 _ h₁).mbp hp
  have hb := hR.body hg (rfl : (Expr.product l b).bodyOp? = some (l, b))
  rcases IH _ hb.2 hb.1 _ ho with h' | ⟨hmb, -⟩
  · exact Or.inl (MayOut.product hp' hpp h')
  · obtain ⟨q, hq, hqp⟩ := hmb
    exact cov_of_present (MayOut.product hp' hpp hq) hqp _

/-- A list operator whose list may change in the widening world, in the accepting world. -/
theorem changing_cov (hS : Setup c A L) (hR : RankedWorld (c.widening A L) A) {Φ : Frame}
    {e l b : Expr} {o : Outcome} (hg : GoodP (c.widening A L) A ⟨Φ, e⟩)
    (IH : ∀ ρ, μ (c.widening A L) A ρ < μ (c.widening A L) A ⟨Φ, e⟩ →
      GoodP (c.widening A L) A ρ → ∀ o, MayOut (c.widening A L) ρ o → Cov (c.accepting A L) ρ o)
    (hb : e.bodyOp? = some (l, b)) (hc : (c.widening A L).Changes ⟨Φ, l⟩)
    (hv : ∀ v, o = .val v → v.Rigid) : Cov (c.accepting A L) ⟨Φ, e⟩ o := by
  have hmb : MayBePresent (c.widening A L) ⟨Φ, l⟩ := fix_changes (fix_exists hS) hc
  obtain ⟨p, hp, hpp⟩ := hmb
  have h := hR.operand (l := l) hg (Or.inl (by rw [hb]; rfl))
  obtain ⟨q, hq, hqp⟩ := (IH _ h.2 h.1 _ hp).mbp hpp
  by_cases hca : (c.accepting A L).Changes ⟨Φ, l⟩
  · exact Or.inl (MayOut.changing hb hca hv)
  · exact cov_of_present (MayOut.step (QuerySim.p8_noneStep hb hca q (hasPresent_noValue hqp))
      (QuerySimStepBasic.memo1_hr hq _)) hqp _

/-- The ways a good place of the widening world may be, in the accepting world, when the places
below it are covered. -/
theorem mayOut_cov (hS : Setup c A L) (hR : RankedWorld (c.widening A L) A) :
    ∀ {π : Place} {o : Outcome}, GoodP (c.widening A L) A π →
    (∀ ρ, μ (c.widening A L) A ρ < μ (c.widening A L) A π → GoodP (c.widening A L) A ρ →
      ∀ o, MayOut (c.widening A L) ρ o → Cov (c.accepting A L) ρ o) →
    MayOut (c.widening A L) π o → Cov (c.accepting A L) π o
  | _, _, hg, IH, .step hA hr =>
    aStep_cov hS hA hr fun r hm o' ho' =>
      have h := hR.step hg hA hr r hm
      IH r h.2 h.1 o' ho'
  | _, _, hg, IH, .free h₁ hp _ => cov_of_mbp ((mayOut_cov hS hR hg IH h₁).mbp hp) _
  | _, _, hg, IH, .split h₁ h₂ hne hv => by
    rcases mayOut_cov hS hR hg IH h₁ with m₁ | ⟨hmb, -⟩
    · rcases mayOut_cov hS hR hg IH h₂ with m₂ | ⟨hmb, -⟩
      · exact Or.inl (MayOut.split m₁ m₂ hne hv)
      · exact cov_of_mbp hmb _
    · exact cov_of_mbp hmb _
  | _, _, _, _, .opened hb hD hm hs hv =>
    Or.inl (MayOut.opened (w := c.accepting A L) hb hD hm (unsettled_acc hS hs) hv)
  | _, _, _, _, .unknown he hv => Or.inl (MayOut.unknown he hv)
  | _, _, _, _, .element hk _ _ =>
    cov_of_all (fun _ hv => MayOut.unknown (isElement_of_bound hk) hv) _
  | _, _, hg, IH, .pick hx h₁ hp _ _ => by
    have h := hR.operand hg (Or.inr (Or.inl hx))
    obtain ⟨p, hp', hpp⟩ := (IH _ h.2 h.1 _ h₁).mbp hp
    exact cov_of_all (fun _ hv => MayOut.pickFree hx hp' hpp hv) _
  | _, _, hg, IH, .pickFree hx h₁ hp _ => by
    have h := hR.operand hg (Or.inr (Or.inl hx))
    obtain ⟨p, hp', hpp⟩ := (IH _ h.2 h.1 _ h₁).mbp hp
    exact cov_of_all (fun _ hv => MayOut.pickFree hx hp' hpp hv) _
  | _, _, hg, IH, .product h₁ hp ho => product_cov hR hg IH h₁ hp ho
  | _, _, hg, IH, .changing hb hc hv => changing_cov hS hR hg IH hb hc hv
termination_by structural _ _ _ _ h => h

/-- **Every outcome of a good place of the widening world is covered in the accepting world**: an
outcome there, or a value that is not rigid at a place that may have a `present` source there. -/
theorem cov (hS : Setup c A L) :
    ∀ π, GoodP (c.widening A L) A π → ∀ o, MayOut (c.widening A L) π o →
      Cov (c.accepting A L) π o := by
  have hR : RankedWorld (c.widening A L) A := ranked_widening hS (chOf c A L)
  intro π
  induction π using (InvImage.wf (μ (c.widening A L) A) wellFounded_lt).induction with
  | _ π IH =>
    intro hg o h
    exact mayOut_cov hS hR hg (fun ρ hlt hgρ o' h' => IH ρ hlt hgρ o' h') h

end PinCrossProof

/-! ## `PinCross` -/

open QueryDepthW.Fix PinCrossProof in
/-- **`PinCross`**: a good place that changes in neither the accepting world nor the widening world
of a setup has one list value in both; indeed a value it has in the widening world is its value in
the accepting world, whenever it does not change in the accepting world. -/
theorem pinCross {A : Annotations} : PinCross A := by
  rintro c L hS κ v v' ⟨hga, hnca, hva⟩ ⟨hgw, -, hvw⟩
  rcases cov hS κ hgw _ hvw with h | ⟨hmb, -⟩
  · have e := pin_accepting hS κ _ _ hga hnca hva h
    cases e
    rfl
  · exact absurd ((fix_good (fix_existsA hS)
      (good_of_with (w := c.acceptingCh A L (fun _ => False)) (Ch := chOfA c A L) hga)).mpr hmb)
      hnca

end OutcomeChain

end Lemma.Ir
