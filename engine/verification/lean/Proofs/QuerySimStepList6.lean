module
public import Proofs.QuerySimInherited
public import Proofs.QuerySimStepList5

/-! The rules of list operators followed in a target world, continued: an empty list for `first` and `last`; `find`; and `unique` and `index`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimStepList

open QuerySimStepBasic

/-! ## An empty list -/

theorem empty_case {w : World} {c : Ctx} {M : Memo} {Φ Ψ : Frame} {x l : Expr} {v : Value}
    (hΦ : FRel w Φ Ψ) (hne : ∀ k, x ≠ .binder k) (hxb : x.bodyOp? = none)
    (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some []) (hcov : HCov w M [⟨Φ, l⟩])
    (hE : ∀ M' v', M' ⟨Ψ, l⟩ = some (.val v') → v'.asList? = some [] →
      Step w.ctx M' ⟨Ψ, x⟩ [⟨Ψ, l⟩] (w.ctx.raise Ψ .listNotEmpty))
    (hN : ∀ M' o', M' ⟨Ψ, l⟩ = some o' → o'.NoValue → Step w.ctx M' ⟨Ψ, x⟩ [⟨Ψ, l⟩] o') :
    StepCov w ⟨Ψ, x⟩ [⟨Φ, l⟩] (c.raise Φ .listNotEmpty) := by
  have hcL := hcov _ (by simp) _ hl ⟨Ψ, l⟩ ⟨rfl, hΦ⟩
  obtain ⟨hcase, -⟩ := Covered.list hcL hv
  rcases hcase with ⟨v', hm', hvv⟩ | hp
  · obtain ⟨ts', hv', hts⟩ := vrel_asList hvv hv
    cases hts
    have hA := p5_stepN (hE _ _ (memo1_self _ _) hv') hne hxb
    have hr := memo1_hr hm' [⟨Ψ, l⟩]
    refine ⟨Or.inl ⟨_, MayOut.step hA hr, ?_⟩, fun r hr' => ?_⟩
    · unfold Ctx.raise
      exact .violation fun hp => absurd hp (raise_not_present (c := c) (Φ := Φ) (by simp))
    · simp only [List.mem_singleton] at hr'
      subst hr'
      exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, MayRead'.step hA hr (by simp)⟩
  · obtain ⟨hpx, hrd⟩ := pres_setup hp (x := x)
      (fun o' hn' => p5_stepN (hN _ _ (memo1_self _ _) hn') hne hxb)
    refine ⟨Covered.free hpx (fun v h => by simp [Ctx.raise] at h), fun r hr' => ?_⟩
    simp only [List.mem_singleton] at hr'
    subst hr'
    exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hrd⟩

/-! ## `find` -/

theorem take_get {α : Type} {ts : List α} {i n : Nat} {t : α} (h : ts[i]? = some t)
    (hi : i < n) : (ts.take n)[i]? = some t := by
  rw [List.getElem?_take]
  simp [hi, h]

theorem ep_take_sub {op e : Expr} {Ψ : Frame} {ts : List Thunk} {n : Nat} {r : Place}
    (h : r ∈ elementPlaces op Ψ (ts.take n) e) : r ∈ elementPlaces op Ψ ts e := by
  obtain ⟨j, t, ht, rfl⟩ := mem_elementPlaces h
  rw [List.getElem?_take] at ht
  split at ht
  · exact elementPlaces_mem ht
  · cases ht

theorem find_case {w : World} {c : Ctx} {M : Memo} {Φ Ψ : Frame} {l cond : Expr} {v : Value}
    {ts : List Thunk} {rs : List Place} {o : Outcome}
    (hΦ : FRel w Φ Ψ) (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts)
    (hf : Finds c M (.find l cond) Φ cond 1 ts rs o) (hcov : HCov w M (⟨Φ, l⟩ :: rs))
    (data : DataMemo w M (⟨Φ, l⟩ :: rs))
    (hfix : ∀ ρ, w.Changes ρ → MayBePresent w ρ) :
    StepCovData w ⟨Ψ, .find l cond⟩ (⟨Φ, l⟩ :: rs) o := by
  have hne : ∀ k, Expr.find l cond ≠ .binder k := by intro k h; cases h
  have hcL := hcov _ (by simp) _ hl ⟨Ψ, l⟩ ⟨rfl, hΦ⟩
  obtain ⟨hcase, hel⟩ := Covered.list hcL hv
  have hcases := finds_cases hf 0 rfl
  simp only [Nat.zero_add, eps_zero] at hcases
  rcases p5_split hfix hcase with ⟨hch, v', hm', hvv⟩ | hp
  · obtain ⟨ts', hv', hts⟩ := vrel_asList hvv hv
    have hcc : ∀ i t t' o, ts[i]? = some t → ts'[i]? = some t' →
        (⟨Φ.extend (.find l cond) t (i + 1), cond⟩ : Place) ∈ rs →
        M ⟨Φ.extend (.find l cond) t (i + 1), cond⟩ = some o →
        Covered w ⟨Ψ.extend (.find l cond) t' (i + 1), cond⟩ o :=
      fun i t t' o ht ht' hm hM => hcov _ (List.mem_cons_of_mem _ hm) _ hM _
        ⟨rfl, .keep hΦ (Lemma.Ir.AbsStep.idx_of_f2 hts i t t' ht ht')⟩
    have hM' : ∀ i t t' o, ts[i]? = some t → ts'[i]? = some t' →
        (⟨Φ.extend (.find l cond) t (i + 1), cond⟩ : Place) ∈ rs →
        M ⟨Φ.extend (.find l cond) t (i + 1), cond⟩ = some o →
        emem w Φ (.find l cond) ts (⟨Φ, l⟩ :: rs) M ⟨Ψ, l⟩ (.val v')
          ⟨Ψ.extend (.find l cond) t' (i + 1), cond⟩ =
          some (tgt w ⟨Ψ.extend (.find l cond) t' (i + 1), cond⟩ o) := by
      intro i t t' o ht _ hm hM
      rw [emem_at ht (List.mem_cons_of_mem _ hm), hM]
      rfl
    have hfalse : ∀ i t t', ts[i]? = some t → ts'[i]? = some t' →
        (⟨Φ.extend (.find l cond) t (i + 1), cond⟩ : Place) ∈ rs →
        M ⟨Φ.extend (.find l cond) t (i + 1), cond⟩ = some (.val (.bool false)) →
        emem w Φ (.find l cond) ts (⟨Φ, l⟩ :: rs) M ⟨Ψ, l⟩ (.val v')
          ⟨Ψ.extend (.find l cond) t' (i + 1), cond⟩ = some (.val (.bool false)) := by
      intro i t t' ht ht' hm hM
      rw [hM' i t t' _ ht ht' hm hM, tgt_view (hcc i t t' _ ht ht' hm hM) (by simp [view])]
    rcases hcases with ⟨rfl, rfl, hall⟩ | ⟨k, t, ht, rfl, hpre, hk, hn⟩ |
        ⟨k, t, rt, ht, rfl, hpre, hk, hF⟩
    · have hF' := finds_build_nil (c := w.ctx)
        (M := emem w Φ (.find l cond) ts (⟨Φ, l⟩ :: elementPlaces (.find l cond) Φ ts cond) M
          ⟨Ψ, l⟩ (.val v')) (op := .find l cond) (Ψ := Ψ) (cond := cond) ts' 0
        (fun i t' ht' => by
          obtain ⟨t, ht, -⟩ := Lemma.Link.forall₂_getElem?' hts ht'
          have hm := elementPlaces_mem (op := .find l cond) (Φ := Φ) (e := cond) ht
          simp only [Nat.zero_add]
          exact hfalse i t t' ht ht' hm (hall i t ht))
      rw [eps_zero] at hF'
      have hA := p5_step (Step.find (emem_L _ _ _ _ _ _ _ _) hv' hF') hne rfl hch
      have hr := emem_ok (op := .find l cond) (b := cond) (l := l) hΦ hts hcov hm' _
        (fun r hr => List.mem_cons.mp hr)
      refine ⟨Or.inl ⟨_, MayOut.step hA hr, ?_⟩, fun r hr' _ => ?_⟩
      · unfold Ctx.raise
        exact .violation fun hp => absurd hp (raise_not_present (c := c) (Φ := Φ) (by simp))
      · rcases List.mem_cons.mp hr' with rfl | hr'
        · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, MayRead'.step hA hr (by simp)⟩
        · obtain ⟨r', hr'', hpr⟩ := eps_rel hΦ hts r hr'
          exact ⟨r', hpr, MayRead'.step hA hr (List.mem_cons_of_mem _ hr'')⟩
    · obtain ⟨t', ht', -⟩ := Lemma.Ir.forall₂_getElem? hts ht
      have hmk := elementPlaces_mem (op := .find l cond) (Φ := Φ) (e := cond)
        (take_get ht (Nat.lt_succ_self k))
      have hck := hcc k t t' o ht ht' hmk hk
      have hor := (tgt_spec hck).2.orel (fun v h => absurd h (hn v))
      have hn' := (ORel.noValue hor).mp hn
      have hF' := finds_build_other (c := w.ctx)
        (M := emem w Φ (.find l cond) ts
          (⟨Φ, l⟩ :: elementPlaces (.find l cond) Φ (ts.take (k + 1)) cond) M ⟨Ψ, l⟩ (.val v'))
        (op := .find l cond) (Ψ := Ψ) (cond := cond) hn' ts' 0 k t' ht'
        (fun i t'' hi ht'' => by
          obtain ⟨t₀, ht₀, -⟩ := Lemma.Link.forall₂_getElem?' hts ht''
          have hm := elementPlaces_mem (op := .find l cond) (Φ := Φ) (e := cond)
            (take_get ht₀ (Nat.lt_succ_of_lt hi))
          simp only [Nat.zero_add]
          exact hfalse i t₀ t'' ht₀ ht'' hm (hpre i t₀ hi ht₀))
        (by simp only [Nat.zero_add]; exact hM' k t t' o ht ht' hmk hk)
      rw [eps_zero] at hF'
      have hA := p5_step (Step.find (emem_L _ _ _ _ _ _ _ _) hv' hF') hne rfl hch
      have hr := emem_ok (op := .find l cond) (b := cond) (l := l) hΦ hts hcov hm'
        (⟨Ψ, l⟩ :: elementPlaces (.find l cond) Ψ (ts'.take (k + 1)) cond)
        (fun r hr => (List.mem_cons.mp hr).imp_right ep_take_sub)
      refine ⟨Or.inl ⟨_, MayOut.step hA hr, hor⟩, fun r hr' _ => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, MayRead'.step hA hr (by simp)⟩
      · obtain ⟨r', hr'', hpr⟩ := eps_rel hΦ (List.forall₂_take (k + 1) hts) r hr'
        exact ⟨r', hpr, MayRead'.step hA hr (List.mem_cons_of_mem _ hr'')⟩
    · obtain ⟨t', ht', htr⟩ := Lemma.Ir.forall₂_getElem? hts ht
      have hmk := List.mem_append_left rt (elementPlaces_mem (op := .find l cond) (Φ := Φ)
        (e := cond) (take_get ht (Nat.lt_succ_self k)))
      have hc' := exact_bool (hcc k t t' _ ht ht' hmk hk)
      have hf' : ∀ k' t'', k' < k → ts'[k']? = some t'' →
          MayOut w ⟨Ψ.extend (.find l cond) t'' (k' + 1), cond⟩ (.val (.bool false)) := by
        intro i t'' hi ht''
        obtain ⟨t₀, ht₀, -⟩ := Lemma.Link.forall₂_getElem?' hts ht''
        have hm := List.mem_append_left rt (elementPlaces_mem (op := .find l cond) (Φ := Φ)
          (e := cond) (take_get ht₀ (Nat.lt_succ_of_lt hi)))
        exact exact_bool (hcc i t₀ t'' _ ht₀ ht'' hm (hpre i t₀ hi ht₀))
      obtain ⟨hcv, hrds, hpre'⟩ := forced_rel
        (pre := ⟨Ψ, l⟩ :: elementPlaces (.find l cond) Ψ (ts'.take (k + 1)) cond) htr hF
        (hcov.sub fun r hr => by simp [hr])
        (fun e Ψt he o' ho' t₀ ht₀ => by
          subst he
          exact ElemFrom.found hm' hv' ht' hf' hc' hch ho' ht₀)
        (fun M' rt' o' hF' => AStep.found hm' hv' ht' hf' hc' hF' hch)
      refine ⟨hcv, fun r hr' _ => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hpre' _ (by simp)⟩
      · rcases List.mem_append.mp hr' with hr' | hr'
        · obtain ⟨r', hr'', hpr⟩ := eps_rel hΦ (List.forall₂_take (k + 1) hts) r hr'
          exact ⟨r', hpr, hpre' _ (List.mem_cons_of_mem _ hr'')⟩
        · exact hrds r hr'
  · obtain ⟨hpx, hrd⟩ := pres_setupC hp (x := .find l cond) (b := cond) rfl
      (fun hch o' hn' => p5_step (Step.findNone (memo1_self _ _) hn') hne rfl hch)
    have hel' : ∀ n, ∀ t ∈ ts.take n, ElemCov w ⟨Ψ, l⟩ t :=
      fun n t ht => hel t (List.mem_of_mem_take ht)
    have hLr : ∃ r', PRel w ⟨Φ, l⟩ r' ∧ MayRead' w ⟨Ψ, .find l cond⟩ r' :=
      ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hrd⟩
    rcases hcases with ⟨rfl, rfl, -⟩ | ⟨k, t, ht, rfl, -, -, hn⟩ |
        ⟨k, t, rt, ht, rfl, -, -, hF⟩
    · refine ⟨Covered.free hpx (fun v h => by simp [Ctx.raise] at h), fun r hr' _ => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hLr
      · exact body_reads hΦ rfl hp hel r hr'
    · refine ⟨Covered.free hpx (fun v h => absurd h (hn v)), fun r hr' _ => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hLr
      · exact body_reads hΦ rfl hp (hel' (k + 1)) r hr'
    · obtain ⟨hcv, hrds⟩ := pick_forced (x := .find l cond) rfl hp (hel t (List.mem_of_getElem? ht)) hF
        (hcov.sub fun r hr => by simp [hr]) (data.sub fun r hr => by simp [hr])
      refine ⟨hcv, fun r hr' hn => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hLr
      · rcases List.mem_append.mp hr' with hr' | hr'
        · exact body_reads hΦ rfl hp (hel' (k + 1)) r hr'
        · exact hrds r hr' hn

/-! ## `unique` and `index` -/

/-- A violation of sources is no value. -/
theorem p6_violationOf_val {S : List Source} {o : Outcome} (h : violationOf S = some o) (v : Value) :
    o ≠ .val v := by
  unfold violationOf at h
  split at h
  · simp at h
  · cases h
    simp

/-- Only `index` gives a table. -/
theorem p6_keyed_index {c : Ctx} {Φ : Frame} {bb : Bool} {vs : List Value}
    {rows : List (Instance × List Value)} (h : keyedOut c Φ bb vs = some (.val (.keyed rows))) :
    bb = true := by
  cases bb with
  | true => rfl
  | false =>
    exfalso
    unfold keyedOut at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨rs, -, h⟩ := h
    split at h
    · exact p6_violationOf_val h _ rfl
    · split at h <;> simp at h

theorem keyed_out_cov {w : World} {c : Ctx} {π L : Place} {M : Memo} {Φ : Frame} {bb : Bool}
    {ts : List Thunk} {rs : List Place} {os : List Outcome} {o : Outcome} {vs : List Value}
    (hK : Keys c M ts rs os) (hvs : os.mapM Outcome.value? = some vs)
    (hfv : keyedOut c Φ bb vs = some o) (hp : MayBePresent w π) (hr : MayRead' w π L)
    (hf : bb = true → Place.Flows π L)
    (hel : ∀ t ∈ ts, ElemCov w L t) (hcov : HCov w M rs)
    (data : DataMemo w M rs) : Covered w π o := by
  rcases keyedOut_cases hfv with ⟨S, hS, rfl⟩ | ⟨y, rfl⟩ | ⟨rows, hrows, rfl⟩
  · exact Covered.free hp viol_free
  · exact Covered.free hp (fun v h => by cases h; exact .scalar (by simp [view]))
  · exact keyed_cov hK hvs hrows hp hr (hf (p6_keyed_index hfv)) hel hcov data

theorem keys_case {w₁ w : World} {M : Memo} {Φ Ψ : Frame} {x l : Expr} {bb : Bool} {v : Value}
    {ts : List Thunk} {rs : List Place} {os : List Outcome} {o : Outcome}
    (hprog : w₁.ctx.prog = w.ctx.prog) (hΦ : FRel w Φ Ψ)
    (hx : (x = .unique l ∧ bb = false) ∨ (x = .index l ∧ bb = true))
    (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts)
    (hK : Keys w₁.ctx M ts rs os) (ho : strict os (keyedOut w₁.ctx Φ bb) = some o)
    (hcov : HCov w M (⟨Φ, l⟩ :: rs))
    (data : DataMemo w M (⟨Φ, l⟩ :: rs))
    (hN : ∀ M' o', M' ⟨Ψ, l⟩ = some o' → o'.NoValue → Step w.ctx M' ⟨Ψ, x⟩ [⟨Ψ, l⟩] o') :
    StepCovData w ⟨Ψ, x⟩ (⟨Φ, l⟩ :: rs) o := by
  have hxb : x.bodyOp? = none := by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have hfl : bb = true → Place.Flows ⟨Ψ, x⟩ ⟨Ψ, l⟩ := by
    rintro rfl
    rcases hx with ⟨-, h⟩ | ⟨rfl, -⟩
    · cases h
    · rfl
  have hne : ∀ k, x ≠ .binder k := by
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> intro k h <;> cases h
  have hx' : x = .unique l ∨ x = .index l := hx.imp (·.1) (·.1)
  have hcL := hcov _ (by simp) _ hl ⟨Ψ, l⟩ ⟨rfl, hΦ⟩
  obtain ⟨hcase, hel⟩ := Covered.list hcL hv
  have drs : DataMemo w M rs := data.sub fun r hr => List.mem_cons_of_mem _ hr
  have hcrs : HCov w M rs := hcov.sub fun r hr => List.mem_cons_of_mem _ hr
  rcases hcase with ⟨v', hm', hvv⟩ | hp
  · obtain ⟨ts', hv', hts⟩ := vrel_asList hvv hv
    obtain ⟨rs', os', hKW, hrr, hR⟩ := keysW_sim hprog hK hts hcrs
    obtain ⟨o', ho', hor⟩ := strict_sim hR ho
      (fun vs vs' _ hvv' hfv => keyedOut_sim (Ψ := Ψ) hprog hvv' hfv)
    have hA := AStep.keys (M := fun _ => none) hx hm' hv' hKW ho'
    have hr : ∀ r ∈ (⟨Ψ, l⟩ :: rs'), ∀ y, (fun _ => none : Memo) r = some y → MayOut w r y := by
      intro r _ y hy; cases hy
    have hmo := MayOut.step hA hr
    have hrdL : MayRead' w ⟨Ψ, x⟩ ⟨Ψ, l⟩ := MayRead'.step hA hr (by simp)
    refine ⟨?_, fun r hr' _ => ?_⟩
    · rcases hor with hor | ⟨hp', vs, hvs, hfv⟩
      · exact Or.inl ⟨o', hmo, hor⟩
      · exact keyed_out_cov hK hvs hfv ⟨o', hmo, hp'⟩ hrdL hfl hel hcrs drs
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hrdL⟩
      · obtain ⟨r', hr'', hpr⟩ := hrr r hr'
        exact ⟨r', hpr, MayRead'.step hA hr (List.mem_cons_of_mem _ hr'')⟩
  · obtain ⟨hpx, hrd⟩ := pres_setup hp (x := x)
      (fun o' hn' => p5_stepN (hN _ _ (memo1_self _ _) hn') hne hxb)
    obtain ⟨o₁, h₁, hp₁⟩ := hp
    refine ⟨?_, fun r hr' hn => ?_⟩
    · rcases strict_cases ho with ⟨vs, hvs, hfv⟩ | ⟨S, hS, rfl⟩
      · exact keyed_out_cov hK hvs hfv hpx hrd hfl hel hcrs drs
      · exact Covered.free hpx viol_free
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hrd⟩
      · obtain ⟨t, htm, rt, o', hF, hsub, hcase⟩ := keys_reads hK r hr'
        rcases hcase with hrt | ⟨j, ps, rfl, hk, hps⟩
        · have hrt' := forces_reads hF
          subst hrt'
          cases hel t htm with
          | @pending _ e Φt Ψt hEF hΦt =>
            simp only [Thunk.reads, List.mem_singleton] at hrt
            subst hrt
            exact ⟨⟨Ψt, e⟩, ⟨rfl, hΦt⟩, MayRead'.keyElem hx' h₁ hp₁ hEF⟩
          | ordinary hw he ht =>
            simp only [Thunk.reads, List.mem_singleton] at hrt
            subst hrt
            exact absurd ⟨_, .elem _, he, ht⟩ (hn hw)
          | scalar _ => simp [Thunk.reads] at hrt
          | ready _ _ _ => simp [Thunk.reads] at hrt
        · obtain ⟨t'', j', hEF, hFo, hIj⟩ := forced_inst (hel t htm) hF (drs.sub hsub) (hcrs.sub hsub)
          obtain ⟨ps', hk', hf⟩ := keyPlaces_rel hIj hk
          rw [hprog] at hk'
          obtain ⟨r', hr'', hpr⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hf hps
          exact ⟨r', hpr, MayRead'.keyPlace hx' h₁ hp₁ hEF hFo hk' hr''⟩

end QuerySimStepList

end Lemma.Ir
