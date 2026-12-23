module
public import Proofs.QuerySimInherited
public import Proofs.QuerySim1

/-! The simulation of one world in another, part 2: the world rules that read a
value through a value they read (`AStep.head`, `tail`, `found`, `keys`), from what the list may be
in the target. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySim

open QuerySimStepBasic QuerySimStepList

/-! ## `first` and `last` -/

/-- A pick of one element of a list whose place covers the source list. -/
theorem pickW_case {w : World} {M : Memo} {Φ Ψ : Frame} {x l : Expr} {v : Value}
    {ts : List Thunk} {t : Thunk} {rt : List Place} {o : Outcome}
    (hΦ : FRel w Φ Ψ) (hne : ∀ k, x ≠ .binder k) (hx : x.picksFrom? = some l)
    (hxb : x.bodyOp? = none)
    (hL : Covered w ⟨Ψ, l⟩ (.val v)) (hv : v.asList? = some ts) (htm : t ∈ ts)
    (hF : Forces M t rt o) (hcov : HCov w M rt) (data : DataMemo w M rt)
    (hsel : ∀ v' ts', MayOut w ⟨Ψ, l⟩ (.val v') → v'.asList? = some ts' →
      List.Forall₂ (TRel w) ts ts' → ∃ t', TRel w t t' ∧ t' ∈ ts' ∧
        (∀ M' rt' o', Forces M' t' rt' o' →
          AStep w M' ⟨Ψ, x⟩ ([⟨Ψ, l⟩] ++ rt') o') ∧
        ∀ e Ψt, t' = .pending e Ψt → ∀ o', MayOut w ⟨Ψt, e⟩ o' →
          ∀ t₀, ElemFrom w ⟨Ψt, e⟩ t₀ → ElemFrom w ⟨Ψ, x⟩ t₀)
    (hN : ∀ M' o', M' ⟨Ψ, l⟩ = some o' → o'.NoValue → Step w.ctx M' ⟨Ψ, x⟩ [⟨Ψ, l⟩] o') :
    StepCovData w ⟨Ψ, x⟩ (⟨Φ, l⟩ :: rt) o := by
  obtain ⟨hcase, hel⟩ := Covered.list hL hv
  rcases hcase with ⟨v', hm', hvv⟩ | hp
  · obtain ⟨ts', hv', hts⟩ := vrel_asList hvv hv
    obtain ⟨t', htr, htm', hA, hft⟩ := hsel v' ts' hm' hv' hts
    have hEF : ElemFrom w ⟨Ψ, l⟩ t' := ElemFrom.list hm' hv' htm'
    obtain ⟨hcv, hrds, hpre⟩ := forced_rel htr hF hcov hft hA
    refine ⟨hcv, fun r hr' _ => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hpre _ (by simp)⟩
    · exact hrds r hr'
  · obtain ⟨-, hrd⟩ := pres_setup hp (x := x)
      (fun o' hn' => p5_stepN (hN _ _ (memo1_self _ _) hn') hne hxb)
    obtain ⟨hcv, hrds⟩ := pick_forced hx hp (hel t htm) hF hcov data
    refine ⟨hcv, fun r hr' hn => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hrd⟩
    · exact hrds r hr' hn

/-- `AStep.head`. -/
theorem head_cov {w : World} {M : Memo} {Φ Ψ : Frame} {l : Expr} {v : Value} {t : Thunk}
    {ts : List Thunk} {rt : List Place} {o : Outcome} (hΦ : FRel w Φ Ψ)
    (hL : Covered w ⟨Ψ, l⟩ (.val v)) (hv : v.asList? = some (t :: ts)) (hF : Forces M t rt o)
    (hcov : HCov w M rt) (data : DataMemo w M rt) :
    StepCovData w ⟨Ψ, .first l⟩ (⟨Φ, l⟩ :: rt) o :=
  pickW_case hΦ (fun _ h => by cases h) rfl rfl hL hv List.mem_cons_self hF hcov data
    (fun v' ts' hm' hv' hts => by
      cases hts with
      | cons htr _ =>
        exact ⟨_, htr, List.mem_cons_self, fun _ _ _ hF' => AStep.head hm' hv' hF',
          fun e Ψt he o' ho' t₀ ht₀ => by
            subst he
            exact ElemFrom.head hm' hv' ho' ht₀⟩)
    (fun _ _ hm hn => Step.firstNone hm hn)

/-- `AStep.tail`. -/
theorem tail_cov {w : World} {M : Memo} {Φ Ψ : Frame} {l : Expr} {v : Value} {t : Thunk}
    {ts : List Thunk} {rt : List Place} {o : Outcome} (hΦ : FRel w Φ Ψ)
    (hL : Covered w ⟨Ψ, l⟩ (.val v)) (hv : v.asList? = some ts) (ht : ts.getLast? = some t)
    (hF : Forces M t rt o) (hcov : HCov w M rt) (data : DataMemo w M rt) :
    StepCovData w ⟨Ψ, .last l⟩ (⟨Φ, l⟩ :: rt) o :=
  pickW_case hΦ (fun _ h => by cases h) rfl rfl hL hv (List.mem_of_getLast? ht) hF hcov data
    (fun v' ts' hm' hv' hts => by
      obtain ⟨t', ht', htr⟩ := forall₂_getLast hts ht
      exact ⟨t', htr, List.mem_of_getLast? ht', fun _ _ _ hF' => AStep.tail hm' hv' ht' hF',
        fun e Ψt he o' ho' t₀ ht₀ => by
          subst he
          exact ElemFrom.tail hm' hv' ht' ho' ht₀⟩)
    (fun _ _ hm hn => Step.lastNone hm hn)

/-! ## `find` -/

/-- `AStep.found`. -/
theorem found_cov {w : World} {M : Memo} {Φ Ψ : Frame} {l cond : Expr} {v : Value}
    {ts : List Thunk} {k : Nat} {t : Thunk} {rt : List Place} {o : Outcome}
    (hΦ : FRel w Φ Ψ) (hL : Covered w ⟨Ψ, l⟩ (.val v)) (hv : v.asList? = some ts)
    (ht : ts[k]? = some t)
    (hf : ∀ k' t', k' < k → ts[k']? = some t' → ∀ Ψ',
      FRel w (Φ.extend (.find l cond) t' (k' + 1)) Ψ' → Covered w ⟨Ψ', cond⟩ (.val (.bool false)))
    (hc : ∀ Ψ', FRel w (Φ.extend (.find l cond) t (k + 1)) Ψ' →
      Covered w ⟨Ψ', cond⟩ (.val (.bool true)))
    (hF : Forces M t rt o) (hcov : HCov w M rt) (data : DataMemo w M rt)
    (hfix : ∀ ρ, w.Changes ρ → MayBePresent w ρ) :
    StepCovData w ⟨Ψ, .find l cond⟩
      ((⟨Φ, l⟩ :: elementPlaces (.find l cond) Φ (ts.take (k + 1)) cond) ++ rt) o := by
  obtain ⟨hcase, hel⟩ := Covered.list hL hv
  rcases p5_split hfix hcase with ⟨hch, v', hm', hvv⟩ | hp
  · obtain ⟨ts', hv', hts⟩ := vrel_asList hvv hv
    obtain ⟨t', ht', htr⟩ := Lemma.Ir.forall₂_getElem? hts ht
    have hf' : ∀ k' t₂, k' < k → ts'[k']? = some t₂ →
        MayOut w ⟨Ψ.extend (.find l cond) t₂ (k' + 1), cond⟩ (.val (.bool false)) := by
      intro k' t₂ hk h₂
      obtain ⟨t₁, h₁, htr₁⟩ := Lemma.Link.forall₂_getElem?' hts h₂
      exact exact_bool (hf k' t₁ hk h₁ _ (.keep hΦ htr₁))
    have hc' : MayOut w ⟨Ψ.extend (.find l cond) t' (k + 1), cond⟩ (.val (.bool true)) :=
      exact_bool (hc _ (.keep hΦ htr))
    have hEF : ElemFrom w ⟨Ψ, l⟩ t' := ElemFrom.list hm' hv' (List.mem_of_getElem? ht')
    obtain ⟨hcv, hrds, hpre⟩ := forced_rel htr hF hcov
      (pre := ⟨Ψ, l⟩ :: elementPlaces (.find l cond) Ψ (ts'.take (k + 1)) cond)
      (fun e Ψt he o' ho' t₀ ht₀ => by
        subst he
        exact ElemFrom.found hm' hv' ht' hf' hc' hch ho' ht₀)
      (fun _ _ _ hF' => AStep.found hm' hv' ht' hf' hc' hF' hch)
    refine ⟨hcv, fun r hr' _ => ?_⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hpre _ (by simp)⟩
      · obtain ⟨r', hr'', hpr⟩ := eps_rel hΦ (List.forall₂_take (k + 1) hts) r hr'
        exact ⟨r', hpr, hpre _ (List.mem_cons_of_mem _ hr'')⟩
    · exact hrds r hr'
  · obtain ⟨-, hrd⟩ := pres_setupC hp (x := .find l cond) rfl
      (fun hch o' hn' => p5_step (Step.findNone (memo1_self _ _) hn') (by intro k h; cases h) rfl
        hch)
    obtain ⟨hcv, hrds⟩ := pick_forced (x := .find l cond) rfl hp
      (hel t (List.mem_of_getElem? ht)) hF hcov data
    refine ⟨hcv, fun r hr' hn => ?_⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hrd⟩
      · exact body_reads hΦ rfl hp (fun t' ht' => hel t' (List.mem_of_mem_take ht')) r hr'
    · exact hrds r hr' hn

/-! ## `unique` and `index` -/

/-- What `unique` and `index` read in the source (`KeysW`), with what forcing every element gives
covered by every related target thunk and every member of a key covered at every related target
place. -/
inductive KeysC (w₁ w₂ : World) : List Thunk → List Place → List Outcome → Prop where
  | nil : KeysC w₁ w₂ [] [] []
  | cons {t : Thunk} {rest : List Thunk} {j : Instance} {ps rr : List Place}
      {oks os : List Outcome} (h1 : ForceOut w₁ t (.val (.inst j)))
      (h : ForceCov w₂ t (.val (.inst j))) (hp : keyPlaces w₁.ctx.prog j = some ps)
      (hl : oks.length = ps.length)
      (hk : ∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x → ∀ p', PRel w₂ p p' →
        Covered w₂ p' x)
      (hr : KeysC w₁ w₂ rest rr os) :
      KeysC w₁ w₂ (t :: rest) (t.reads ++ ps ++ rr) (.val (.inst j) :: (oks ++ os))
  | none {t : Thunk} {rest : List Thunk} {o : Outcome} {rr : List Place} {os : List Outcome}
      (h1 : ForceOut w₁ t o) (h : ForceCov w₂ t o) (hn : o.NoValue) (hr : KeysC w₁ w₂ rest rr os) :
      KeysC w₁ w₂ (t :: rest) (t.reads ++ rr) (o :: os)

theorem treads_rel {w : World} {t t' : Thunk} (h : TRel w t t') :
    ∀ r ∈ t.reads, ∃ r' ∈ t'.reads, PRel w r r' := by
  intro r hr
  cases h with
  | same => exact ⟨r, hr, PRel.refl w r⟩
  | ready => simp [Thunk.reads] at hr
  | pending hΦ =>
    simp only [Thunk.reads, List.mem_singleton] at hr
    subst hr
    exact ⟨_, List.mem_singleton_self _, ⟨rfl, hΦ⟩⟩

/-- Covered members of a key: outcomes that the related places may have, related by `JRel`. -/
theorem covs_tgt {w : World} : ∀ {ps ps' : List Place} {oks : List Outcome},
    List.Forall₂ (PRel w) ps ps' → oks.length = ps.length →
    (∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x → ∀ p', PRel w p p' →
      Covered w p' x) →
    ∃ oks', oks'.length = ps'.length ∧
      (∀ (n : Nat) p x, ps'[n]? = some p → oks'[n]? = some x → MayOut w p x) ∧
      List.Forall₂ (JRel w) oks oks'
  | _, _, [], .nil, _, _ => ⟨[], rfl, by simp, .nil⟩
  | _, _, _ :: _, .nil, hl, _ => by simp at hl
  | _, _, [], .cons _ _, hl, _ => by simp at hl
  | p :: ps, p' :: ps', x :: oks, .cons hR hrest, hl, hk => by
    have hc := hk 0 p x rfl rfl p' hR
    obtain ⟨oks', hl', hm', hf⟩ := covs_tgt hrest (by simpa using hl)
      (fun n q y hq hy => hk (n + 1) q y hq hy)
    refine ⟨tgt w p' x :: oks', by simp [hl'], fun n q y hq hy => ?_,
      .cons (JRel.of_tgt (tgt_spec hc).2) hf⟩
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq hy
      subst hq hy
      exact (tgt_spec hc).1
    | succ n => exact hm' n q y hq hy

/-- `KeysC` over related elements gives what the target reads (`KeysW`). -/
theorem keysC_rel {w₁ w₂ : World} {O₁ O₂ : Key → Prop} (hW : SimWorlds w₁ w₂ O₁ O₂) :
    ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome}, KeysC w₁ w₂ ts rs os →
      ∀ {ts' : List Thunk}, List.Forall₂ (TRel w₂) ts ts' →
      ∃ rs' os', KeysW w₂ ts' rs' os' ∧ (∀ r ∈ rs, ∃ r' ∈ rs', PRel w₂ r r') ∧
        List.Forall₂ (JRel w₂) os os'
  | _, _, _, .nil, _, .nil => ⟨[], [], .nil, by simp, .nil⟩
  | _, _, _, .cons (t := t) (ps := ps) _ hF hpk hl hk hr, _ :: _, .cons (b := t') htr hts => by
    obtain ⟨j', hFo, hIj⟩ : ∃ j', ForceOut w₂ t' (.val (.inst j')) ∧ IRel w₂ _ j' := by
      rcases hF _ htr with ⟨o', hFo, hor⟩ | ⟨e, Ψ', rfl, hc⟩
      · cases hor with
        | val hvv =>
          obtain ⟨j', rfl, hI⟩ := VRel.inst_left hvv
          exact ⟨j', hFo, hI⟩
      · obtain ⟨j', hj', hI⟩ := Covered.inst hc
        exact ⟨j', .pending hj', hI⟩
    obtain ⟨ps', hps', hfp⟩ := keyPlaces_rel hIj hpk
    rw [hW.prog] at hps'
    obtain ⟨oks', hlk, hmk, hfk⟩ := covs_tgt hfp hl hk
    obtain ⟨rr', os', hK, hrr, hfr⟩ := keysC_rel hW hr hts
    refine ⟨_, _, .cons hFo hps' hlk hmk hK, fun r hm => ?_,
      .cons (Or.inl (.val (.inst hIj))) (forall₂_append hfk hfr)⟩
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨r', hr', hpr⟩ := treads_rel htr r hm
        exact ⟨r', by simp [hr'], hpr⟩
      · obtain ⟨r', hr', hpr⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hfp hm
        exact ⟨r', by simp [hr'], hpr⟩
    · obtain ⟨r', hr', hpr⟩ := hrr r hm
      exact ⟨r', by simp [hr'], hpr⟩
  | _, _, _, .none _ hF hn hr, _ :: _, .cons (b := t') htr hts => by
    obtain ⟨o', hFo, hor⟩ : ∃ o', ForceOut w₂ t' o' ∧ ORel w₂ _ o' := by
      rcases hF _ htr with ⟨o', hFo, hor⟩ | ⟨e, Ψ', rfl, hc⟩
      · exact ⟨o', hFo, hor⟩
      · obtain ⟨o', ho', hor⟩ := hc.exact (fun v hv => absurd hv (hn v))
        exact ⟨o', .pending ho', hor⟩
    obtain ⟨rr', os', hK, hrr, hfr⟩ := keysC_rel hW hr hts
    refine ⟨_, _, .none hFo ((ORel.noValue hor).mp hn) hK, fun r hm => ?_, .cons (Or.inl hor) hfr⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨r', hr', hpr⟩ := treads_rel htr r hm
      exact ⟨r', by simp [hr'], hpr⟩
    · obtain ⟨r', hr', hpr⟩ := hrr r hm
      exact ⟨r', by simp [hr'], hpr⟩

/-- The rows that `index` makes of what `KeysC` reads are instances of elements. -/
theorem keysC_rows {w₁ w₂ : World} :
    ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome}, KeysC w₁ w₂ ts rs os →
      ∀ {vs : List Value}, os.mapM Outcome.value? = some vs → ∀ (fuel : Nat)
        {rows : List (Instance × List Value)}, w₁.ctx.prog.parseRows fuel vs = some rows →
        ∀ r ∈ rows, ∃ t ∈ ts, ForceOut w₁ t (.val (.inst r.1)) ∧
          ForceCov w₂ t (.val (.inst r.1))
  | _, _, _, .nil, vs, hvs, fuel, rows, hrows => by
    simp at hvs; subst hvs
    cases fuel <;> simp [Program.parseRows] at hrows <;> subst hrows <;> simp
  | _, _, _, .cons (t := t) (j := j) (ps := ps) (oks := oks) (os := os) h1 hF hp hl _ hr,
      vs, hvs, fuel, rows, hrows => by
    obtain ⟨D, hD, hpl⟩ := keyPlaces_length hp
    obtain ⟨vks, vrs, hvks, hvrs, hvsplit⟩ : ∃ vks vrs, oks.mapM Outcome.value? = some vks ∧
        os.mapM Outcome.value? = some vrs ∧ vs = .inst j :: (vks ++ vrs) := by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Outcome.value?] at hvs
      obtain ⟨-, rfl, us, hus, rfl⟩ := hvs
      obtain ⟨vks, vrs, h1, h2, rfl⟩ := Lemma.Ir.ListKeysProof.mapM_append_some hus
      exact ⟨vks, vrs, h1, h2, rfl⟩
    have hlen : vks.length = D.key.length := by
      rw [Lemma.Ir.FKeyed.mapM_length hvks, hl, hpl]
    subst hvsplit
    cases fuel with
    | zero => simp [Program.parseRows] at hrows
    | succ fuel =>
      simp only [Program.parseRows, Program.keyLen, hD, Option.map_some, Option.bind_some] at hrows
      have hnlt : ¬ (vks ++ vrs).length < D.key.length := by simp [hlen]
      simp only [hnlt, ↓reduceIte, Option.map_eq_some_iff] at hrows
      obtain ⟨rest, hrest, rfl⟩ := hrows
      rw [show (vks ++ vrs).drop D.key.length = vrs by rw [← hlen]; simp] at hrest
      intro r hrm
      rcases List.mem_cons.mp hrm with rfl | hrm
      · exact ⟨t, List.mem_cons_self, h1, hF⟩
      · obtain ⟨t', ht', h1', hF'⟩ := keysC_rows hr hvrs fuel hrest r hrm
        exact ⟨t', List.mem_cons_of_mem _ ht', h1', hF'⟩
  | _, _, _, .none (o := o) _ _ hn _, vs, hvs, _, _, _ => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvs
    obtain ⟨v, hv, -⟩ := hvs
    cases o with
    | val x => exact absurd rfl (hn x)
    | violation _ _ => simp [Outcome.value?] at hv

/-- What `KeysC` reads: places of elements, and the members of the keys of the elements that are
instances. -/
theorem keysC_reads {w₁ w₂ : World} :
    ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome}, KeysC w₁ w₂ ts rs os →
      ∀ r ∈ rs, ∃ t ∈ ts, r ∈ t.reads ∨ ∃ j ps, ForceOut w₁ t (.val (.inst j)) ∧
        ForceCov w₂ t (.val (.inst j)) ∧ keyPlaces w₁.ctx.prog j = some ps ∧ r ∈ ps
  | _, _, _, .nil => by simp
  | _, _, _, .cons (t := t) (ps := ps) h1 hF hp _ _ hr => by
    intro r hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact ⟨t, List.mem_cons_self, Or.inl hm⟩
      · exact ⟨t, List.mem_cons_self, Or.inr ⟨_, ps, h1, hF, hp, hm⟩⟩
    · obtain ⟨t', ht', hcase⟩ := keysC_reads hr r hm
      exact ⟨t', List.mem_cons_of_mem _ ht', hcase⟩
  | _, _, _, .none (t := t) _ _ _ hr => by
    intro r hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ⟨t, List.mem_cons_self, Or.inl hm⟩
    · obtain ⟨t', ht', hcase⟩ := keysC_reads hr r hm
      exact ⟨t', List.mem_cons_of_mem _ ht', hcase⟩

/-- The outcome of `unique` and `index` at a place that may have a `present` source and reads the
list. -/
theorem keyedC_cov {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) {π L : Place} {Φ : Frame} {bb : Bool}
    {ts : List Thunk} {rs : List Place} {os : List Outcome} {o : Outcome} {vs : List Value}
    (hK : KeysC w₁ w₂ ts rs os) (hvs : os.mapM Outcome.value? = some vs)
    (hfv : keyedOut w₁.ctx Φ bb vs = some o) (hp : MayBePresent w₂ π) (hr : MayRead' w₂ π L)
    (hf : bb = true → Place.Flows π L)
    (hel : ∀ t ∈ ts, ElemCov w₂ L t) : Covered w₂ π o := by
  rcases keyedOut_cases hfv with ⟨S, hS, rfl⟩ | ⟨y, rfl⟩ | ⟨rows, hrows, rfl⟩
  · exact Covered.free hp viol_free
  · exact Covered.free hp (fun v h => by cases h; exact .scalar (by simp [view]))
  · refine Covered.of_present_list hp rfl fun t ht => ?_
    obtain ⟨r, hrm, rfl⟩ := List.mem_map.mp ht
    obtain ⟨t₀, ht₀, h1, hF⟩ := keysC_rows hK hvs _ hrows r hrm
    obtain ⟨t'', j', hEF, hFo, hIj, -⟩ := elem_inst hW (hel t₀ ht₀) h1 hF
    exact ElemCov.ready (ElemFrom.pass hr (hf (p6_keyed_index hfv)) hEF) hFo (.val (.inst hIj))

/-- `AStep.keys`. -/
theorem keys_cov {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) {Φ Ψ : Frame} {x l : Expr} {bb : Bool}
    {v : Value} {ts : List Thunk} {rs : List Place} {os : List Outcome} {o : Outcome}
    (hΦ : FRel w₂ Φ Ψ) (hx : (x = .unique l ∧ bb = false) ∨ (x = .index l ∧ bb = true))
    (hL : Covered w₂ ⟨Ψ, l⟩ (.val v)) (hv : v.asList? = some ts)
    (hK : KeysC w₁ w₂ ts rs os) (ho : strict os (keyedOut w₁.ctx Φ bb) = some o) :
    StepCovData w₂ ⟨Ψ, x⟩ (⟨Φ, l⟩ :: rs) o := by
  have hne : ∀ k, x ≠ .binder k := by
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> intro k h <;> cases h
  have hx' : x = .unique l ∨ x = .index l := hx.imp (·.1) (·.1)
  have hxb : x.bodyOp? = none := by rcases hx' with rfl | rfl <;> rfl
  have hfL : bb = true → Place.Flows ⟨Ψ, x⟩ ⟨Ψ, l⟩ := by
    intro hb
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
    · cases hb
    · rfl
  obtain ⟨hcase, hel⟩ := Covered.list hL hv
  rcases hcase with ⟨v', hm', hvv⟩ | hp
  · obtain ⟨ts', hv', hts⟩ := vrel_asList hvv hv
    obtain ⟨rs', os', hKW, hrr, hR⟩ := keysC_rel hW hK hts
    obtain ⟨o', ho', hor⟩ := strict_sim hR ho
      (fun vs vs' _ hvv' hfv => keyedOut_sim (Ψ := Ψ) hW.prog hvv' hfv)
    have hA := AStep.keys (M := fun _ => none) hx hm' hv' hKW ho'
    have hr : ∀ r ∈ (⟨Ψ, l⟩ :: rs'), ∀ y, (fun _ => none : Memo) r = some y → MayOut w₂ r y := by
      intro r _ y hy; cases hy
    have hmo := MayOut.step hA hr
    have hrdL : MayRead' w₂ ⟨Ψ, x⟩ ⟨Ψ, l⟩ := MayRead'.step hA hr (by simp)
    refine ⟨?_, fun r hr' _ => ?_⟩
    · rcases hor with hor | ⟨hp', vs, hvs, hfv⟩
      · exact Or.inl ⟨o', hmo, hor⟩
      · exact keyedC_cov hW hK hvs hfv ⟨o', hmo, hp'⟩ hrdL hfL hel
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hrdL⟩
      · obtain ⟨r', hr'', hpr⟩ := hrr r hr'
        exact ⟨r', hpr, MayRead'.step hA hr (List.mem_cons_of_mem _ hr'')⟩
  · have hN : ∀ M' o', M' ⟨Ψ, l⟩ = some o' → o'.NoValue →
        Step w₂.ctx M' ⟨Ψ, x⟩ [⟨Ψ, l⟩] o' := by
      intro M' o' hm hn
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Step.uniqueNone hm hn
      · exact Step.indexNone hm hn
    obtain ⟨hpx, hrd⟩ := pres_setup hp (x := x)
      (fun o' hn' => p5_stepN (hN _ _ (memo1_self _ _) hn') hne hxb)
    obtain ⟨o₁, h₁, hp₁⟩ := hp
    refine ⟨?_, fun r hr' hn => ?_⟩
    · rcases QuerySimStepList.strict_cases ho with ⟨vs, hvs, hfv⟩ | ⟨S, hS, rfl⟩
      · exact keyedC_cov hW hK hvs hfv hpx hrd hfL hel
      · exact Covered.free hpx viol_free
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨⟨Ψ, l⟩, ⟨rfl, hΦ⟩, hrd⟩
      · obtain ⟨t, htm, hcase⟩ := keysC_reads hK r hr'
        rcases hcase with hrt | ⟨j, ps, h1, hF, hk, hps⟩
        · cases hel t htm with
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
        · obtain ⟨t'', j', hEF, hFo, hIj, -⟩ := elem_inst hW (hel t htm) h1 hF
          obtain ⟨ps', hk', hf⟩ := keyPlaces_rel hIj hk
          rw [hW.prog] at hk'
          obtain ⟨r', hr'', hpr⟩ := Lemma.Link.QuerySearch.forall₂_mem_left hf hps
          exact ⟨r', hpr, MayRead'.keyPlace hx' h₁ hp₁ hEF hFo hk' hr''⟩

end QuerySim

end Lemma.Ir
