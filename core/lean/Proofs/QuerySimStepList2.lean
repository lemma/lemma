module
public import Proofs.QuerySimStepList1

/-! Helpers of `find`, `unique` and `index`, followed from a source world into a target world (P4
of the simulation, RFC-violations §7): the cases of `Finds` and the target `Finds` that follows
them; the elements of `Keys`, their reads and the instances of their rows; the target `KeysW` of
related elements; and `keyedOut` under related values. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimStepList

open QuerySimStepBasic

/-! ## The conditions of `find` -/

/-- The places of the conditions of the elements of a list, from the position `s + 1`. -/
def eps (op : Expr) (Φ : Frame) (s : Nat) (ts : List Thunk) (e : Expr) : List Place :=
  ts.mapIdx fun j t => ⟨Φ.extend op t (s + j + 1), e⟩

theorem eps_nil (op : Expr) (Φ : Frame) (s : Nat) (e : Expr) : eps op Φ s [] e = [] := rfl

theorem eps_cons (op : Expr) (Φ : Frame) (s : Nat) (t : Thunk) (ts : List Thunk) (e : Expr) :
    eps op Φ s (t :: ts) e = ⟨Φ.extend op t (s + 1), e⟩ :: eps op Φ (s + 1) ts e := by
  simp only [eps, List.mapIdx_cons, Nat.add_zero]
  congr 1
  congr 1
  funext i x
  rw [show s + (i + 1) + 1 = s + 1 + i + 1 by omega]

theorem eps_zero (op : Expr) (Φ : Frame) (ts : List Thunk) (e : Expr) :
    eps op Φ 0 ts e = elementPlaces op Φ ts e := by
  simp [eps, elementPlaces]

/-- What a `find` from the position `s + 1` reads and gives: no condition is true; or the first
condition that is not false has no value; or the first condition that is not false is true, and
the element is forced. -/
theorem finds_cases {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame} {cond : Expr} :
    ∀ {k : Nat} {ts : List Thunk} {rs : List Place} {o : Outcome},
      Finds c M op Φ cond k ts rs o → ∀ s, k = s + 1 →
      (o = c.raise Φ (.match_ []) ∧ rs = eps op Φ s ts cond ∧
        ∀ i t, ts[i]? = some t → M ⟨Φ.extend op t (s + i + 1), cond⟩ = some (.val (.bool false))) ∨
      (∃ k t, ts[k]? = some t ∧ rs = eps op Φ s (ts.take (k + 1)) cond ∧
        (∀ i t', i < k → ts[i]? = some t' →
          M ⟨Φ.extend op t' (s + i + 1), cond⟩ = some (.val (.bool false))) ∧
        M ⟨Φ.extend op t (s + k + 1), cond⟩ = some o ∧ o.NoValue) ∨
      (∃ k t rt, ts[k]? = some t ∧ rs = eps op Φ s (ts.take (k + 1)) cond ++ rt ∧
        (∀ i t', i < k → ts[i]? = some t' →
          M ⟨Φ.extend op t' (s + i + 1), cond⟩ = some (.val (.bool false))) ∧
        M ⟨Φ.extend op t (s + k + 1), cond⟩ = some (.val (.bool true)) ∧ Forces M t rt o)
  | _, _, _, _, .nil, s, _ => Or.inl ⟨rfl, rfl, fun i t h => by simp at h⟩
  | _, _, _, _, .isTrue (t := t) hc hF, s, hk => by
    subst hk
    exact Or.inr (Or.inr ⟨0, t, _, rfl, by simp [eps, List.take_succ_cons],
      fun i t' hi => absurd hi (Nat.not_lt_zero _), by simpa using hc, hF⟩)
  | _, _, _, _, .other (t := t) hc hn, s, hk => by
    subst hk
    exact Or.inr (Or.inl ⟨0, t, rfl, by simp [eps, List.take_succ_cons],
      fun i t' hi => absurd hi (Nat.not_lt_zero _), by simpa using hc, hn⟩)
  | _, _, _, _, .isFalse (t := t) hc hr, s, hk => by
    subst hk
    have hc' : M ⟨Φ.extend op t (s + 0 + 1), cond⟩ = some (.val (.bool false)) := by simpa using hc
    rcases finds_cases hr (s + 1) rfl with ⟨ho, hrs, hall⟩ | ⟨k, t₁, ht, hrs, hpre, hk, hn⟩ |
        ⟨k, t₁, rt, ht, hrs, hpre, hk, hF⟩
    · refine Or.inl ⟨ho, by rw [eps_cons, hrs], fun i t' hi => ?_⟩
      cases i with
      | zero => simp at hi; subst hi; exact hc'
      | succ i =>
        rw [show s + (i + 1) + 1 = s + 1 + i + 1 by omega]
        exact hall i t' (by simpa using hi)
    · refine Or.inr (Or.inl ⟨k + 1, t₁, by simpa using ht, ?_, fun i t' hi hti => ?_, ?_, hn⟩)
      · rw [List.take_succ_cons, eps_cons, hrs]
      · cases i with
        | zero => simp at hti; subst hti; exact hc'
        | succ i =>
          rw [show s + (i + 1) + 1 = s + 1 + i + 1 by omega]
          exact hpre i t' (by omega) (by simpa using hti)
      · rw [show s + (k + 1) + 1 = s + 1 + k + 1 by omega]; exact hk
    · refine Or.inr (Or.inr ⟨k + 1, t₁, rt, by simpa using ht, ?_, fun i t' hi hti => ?_, ?_, hF⟩)
      · rw [List.take_succ_cons, eps_cons, hrs]; rfl
      · cases i with
        | zero => simp at hti; subst hti; exact hc'
        | succ i =>
          rw [show s + (i + 1) + 1 = s + 1 + i + 1 by omega]
          exact hpre i t' (by omega) (by simpa using hti)
      · rw [show s + (k + 1) + 1 = s + 1 + k + 1 by omega]; exact hk

/-- A target `find` all of whose conditions are false. -/
theorem finds_build_nil {c : Ctx} {M : Memo} {op : Expr} {Ψ : Frame} {cond : Expr} :
    ∀ (ts : List Thunk) (s : Nat),
      (∀ i t, ts[i]? = some t → M ⟨Ψ.extend op t (s + i + 1), cond⟩ = some (.val (.bool false))) →
      Finds c M op Ψ cond (s + 1) ts (eps op Ψ s ts cond) (c.raise Ψ (.match_ []))
  | [], s, _ => by rw [eps_nil]; exact .nil
  | t :: ts, s, h => by
    rw [eps_cons]
    refine .isFalse (by simpa using h 0 t rfl) (finds_build_nil ts (s + 1) fun i t' hi => ?_)
    rw [show s + 1 + i + 1 = s + (i + 1) + 1 by omega]
    exact h (i + 1) t' (by simpa using hi)

/-- A target `find` whose first condition that is not false has no value. -/
theorem finds_build_other {c : Ctx} {M : Memo} {op : Expr} {Ψ : Frame} {cond : Expr}
    {o : Outcome} (hn : o.NoValue) :
    ∀ (ts : List Thunk) (s k : Nat) (t : Thunk), ts[k]? = some t →
      (∀ i t', i < k → ts[i]? = some t' →
        M ⟨Ψ.extend op t' (s + i + 1), cond⟩ = some (.val (.bool false))) →
      M ⟨Ψ.extend op t (s + k + 1), cond⟩ = some o →
      Finds c M op Ψ cond (s + 1) ts (eps op Ψ s (ts.take (k + 1)) cond) o
  | [], _, _, _, ht, _, _ => by simp at ht
  | t₀ :: ts, s, 0, t, ht, _, hk => by
    simp at ht; subst ht
    simp only [List.take_succ_cons, List.take_zero, eps_cons, eps_nil]
    exact .other (by simpa using hk) hn
  | t₀ :: ts, s, k + 1, t, ht, hpre, hk => by
    rw [List.take_succ_cons, eps_cons]
    refine .isFalse (by simpa using hpre 0 t₀ (by omega) rfl)
      (finds_build_other hn ts (s + 1) k t (by simpa using ht) (fun i t' hi hti => ?_) ?_)
    · rw [show s + 1 + i + 1 = s + (i + 1) + 1 by omega]
      exact hpre (i + 1) t' (by omega) (by simpa using hti)
    · rw [show s + 1 + k + 1 = s + (k + 1) + 1 by omega]; exact hk

/-! ## Forcing related thunks -/

/-- Forcing a related thunk to an instance gives a related instance, reading related places. -/
theorem force_inst_tr {w : World} {M : Memo} {t t' : Thunk} {rt : List Place} {j : Instance}
    (htr : TRel w t t') (hF : Forces M t rt (.val (.inst j)))
    (hcov : ∀ r ∈ rt, ∀ o, M r = some o → ∀ r', PRel w r r' → Covered w r' o) :
    ∃ j', ForceOut w t' (.val (.inst j')) ∧ IRel w j j' ∧ ∀ r ∈ rt, ∃ r' ∈ t'.reads, PRel w r r' := by
  cases hF with
  | ready =>
    cases htr with
    | same => exact ⟨j, .ready, .same, by simp⟩
    | ready hv =>
      obtain ⟨j', rfl, hj⟩ := VRel.inst_left hv
      exact ⟨j', .ready, hj, by simp⟩
  | @pending e Φt _ hM =>
    obtain ⟨Ψt, rfl, hΦt⟩ : ∃ Ψt, t' = .pending e Ψt ∧ FRel w Φt Ψt := by
      cases htr with
      | same => exact ⟨_, rfl, .same⟩
      | pending h => exact ⟨_, rfl, h⟩
    have hc := hcov _ (by simp) _ hM ⟨Ψt, e⟩ ⟨rfl, hΦt⟩
    obtain ⟨j', hj', hIj⟩ := Covered.inst hc
    refine ⟨j', .pending hj', hIj, fun r hr => ?_⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨⟨Ψt, e⟩, by simp [Thunk.reads], ⟨rfl, hΦt⟩⟩

/-- Forcing a related thunk to an outcome with no value gives one, reading related places. -/
theorem force_none_tr {w : World} {M : Memo} {t t' : Thunk} {rt : List Place} {o : Outcome}
    (htr : TRel w t t') (hF : Forces M t rt o) (hn : o.NoValue)
    (hcov : ∀ r ∈ rt, ∀ o, M r = some o → ∀ r', PRel w r r' → Covered w r' o) :
    ∃ o', ForceOut w t' o' ∧ ORel w o o' ∧ o'.NoValue ∧
      ∀ r ∈ rt, ∃ r' ∈ t'.reads, PRel w r r' := by
  cases hF with
  | ready => exact absurd rfl (hn _)
  | @pending e Φt _ hM =>
    obtain ⟨Ψt, rfl, hΦt⟩ : ∃ Ψt, t' = .pending e Ψt ∧ FRel w Φt Ψt := by
      cases htr with
      | same => exact ⟨_, rfl, .same⟩
      | pending h => exact ⟨_, rfl, h⟩
    have hc := hcov _ (by simp) _ hM ⟨Ψt, e⟩ ⟨rfl, hΦt⟩
    obtain ⟨o', ho', hor⟩ := hc.exact (fun v hv => absurd hv (hn v))
    refine ⟨o', .pending ho', hor, (ORel.noValue hor).mp hn, fun r hr => ?_⟩
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨⟨Ψt, e⟩, by simp [Thunk.reads], ⟨rfl, hΦt⟩⟩

/-- An element covered at a list place, forced to an instance: an element that the list place
may hold may be a related instance. -/
theorem forced_inst {w : World} {L' : Place} {M : Memo} {t : Thunk} {rt : List Place}
    {j : Instance} (hel : ElemCov w L' t) (hF : Forces M t rt (.val (.inst j)))
    (hcov : ∀ r ∈ rt, ∀ o, M r = some o → ∀ r', PRel w r r' → Covered w r' o) :
    ∃ t'' j', ElemFrom w L' t'' ∧ ForceOut w t'' (.val (.inst j')) ∧ IRel w j j' := by
  cases hel with
  | @pending _ e Φt Ψt hEF hΦt =>
    cases hF with
    | pending hM =>
      have hc := hcov _ (by simp) _ hM ⟨Ψt, e⟩ ⟨rfl, hΦt⟩
      obtain ⟨j', hj', hIj⟩ := Covered.inst hc
      exact ⟨_, j', hEF, .pending hj', hIj⟩
  | scalar hv =>
    cases hF with
    | ready => exact absurd rfl (hv.ne_inst j)
  | ready hEF hFo hor =>
    cases hF with
    | ready =>
      cases hor with
      | val hvv =>
        obtain ⟨j', rfl, hIj⟩ := VRel.inst_left hvv
        exact ⟨_, j', hEF, hFo, hIj⟩

/-! ## The elements of `unique` and `index` -/

theorem forces_reads {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M t rt o) : rt = t.reads := by
  cases h <;> rfl

/-- What `Keys` reads: places of forced elements, and the members of the keys of the elements that
are instances. -/
theorem keys_reads {c : Ctx} {M : Memo} : ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome},
    Keys c M ts rs os → ∀ r ∈ rs, ∃ t ∈ ts, ∃ rt o, Forces M t rt o ∧ (∀ x ∈ rt, x ∈ rs) ∧
      (r ∈ rt ∨ ∃ j ps, o = .val (.inst j) ∧ keyPlaces c.prog j = some ps ∧ r ∈ ps)
  | _, _, _, .nil => by simp
  | _, _, _, .cons (t := t) (rt := rt) (ps := ps) (rr := rr) hF hp _ hr => by
    intro r hm
    have hsub : ∀ x ∈ rt, x ∈ rt ++ ps ++ rr := fun x hx => by simp [hx]
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact ⟨t, List.mem_cons_self, rt, _, hF, hsub, Or.inl hm⟩
      · exact ⟨t, List.mem_cons_self, rt, _, hF, hsub, Or.inr ⟨_, ps, rfl, hp, hm⟩⟩
    · obtain ⟨t', ht', rt', o', hF', hsub', hcase⟩ := keys_reads hr r hm
      exact ⟨t', List.mem_cons_of_mem _ ht', rt', o', hF', fun x hx => by simp [hsub' x hx],
        hcase⟩
  | _, _, _, .none (t := t) (rt := rt) hF _ hr => by
    intro r hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ⟨t, List.mem_cons_self, rt, _, hF, fun x hx => by simp [hx], Or.inl hm⟩
    · obtain ⟨t', ht', rt', o', hF', hsub', hcase⟩ := keys_reads hr r hm
      exact ⟨t', List.mem_cons_of_mem _ ht', rt', o', hF', fun x hx => by simp [hsub' x hx],
        hcase⟩

theorem mapM_opt_length {α β : Type} {f : α → Option β} : ∀ {l : List α} {ps : List β},
    l.mapM f = some ps → ps.length = l.length
  | [], ps, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | x :: xs, ps, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨y, -, ys, hys, rfl⟩ := h
    simp [mapM_opt_length hys]

theorem mapM_opt_append {α β : Type} {f : α → Option β} : ∀ {a b : List α} {ps : List β},
    (a ++ b).mapM f = some ps →
      ∃ pa pb, a.mapM f = some pa ∧ b.mapM f = some pb ∧ ps = pa ++ pb
  | [], b, ps, h => ⟨[], ps, rfl, by simpa using h, rfl⟩
  | x :: xs, b, ps, h => by
    simp only [List.cons_append, List.mapM_cons, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    obtain ⟨pa, pb, ha, hb, rfl⟩ := mapM_opt_append hys
    exact ⟨y :: pa, pb, by simp [List.mapM_cons, hy, ha], hb, rfl⟩

theorem keyPlaces_length {P : Program} {j : Instance} {ps : List Place}
    (h : keyPlaces P j = some ps) :
    ∃ D, P.definitions[j.definition]? = some D ∧ ps.length = D.key.length := by
  unfold keyPlaces at h
  obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨D, hD, mapM_opt_length h⟩

theorem gets_length {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    os.length = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The rows that `index` makes of what `Keys` reads are instances of forced elements. -/
theorem keys_rows {c : Ctx} {M : Memo} :
    ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome}, Keys c M ts rs os →
      ∀ {vs : List Value}, os.mapM Outcome.value? = some vs → ∀ (fuel : Nat)
        {rows : List (Instance × List Value)}, c.prog.parseRows fuel vs = some rows →
        ∀ r ∈ rows, ∃ t ∈ ts, ∃ rt, Forces M t rt (.val (.inst r.1)) ∧ ∀ x ∈ rt, x ∈ rs
  | _, _, _, .nil, vs, hvs, fuel, rows, hrows => by
    simp at hvs; subst hvs
    cases fuel <;> simp [Program.parseRows] at hrows <;> subst hrows <;> simp
  | _, _, _, .cons (t := t) (j := j) (rt := rt) (ps := ps) (oks := oks) (os := os) hF hp hk hr,
      vs, hvs,
      fuel, rows, hrows => by
    have hv := mapM_value_val hvs
    obtain ⟨D, hD, hpl⟩ := keyPlaces_length hp
    have hlk := gets_length hk
    -- split the values: the instance, the key parts, the rest
    obtain ⟨vks, vrs, hvks, hvrs, hvsplit⟩ : ∃ vks vrs, oks.mapM Outcome.value? = some vks ∧
        os.mapM Outcome.value? = some vrs ∧ vs = .inst j :: (vks ++ vrs) := by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Outcome.value?] at hvs
      obtain ⟨-, rfl, us, hus, rfl⟩ := hvs
      obtain ⟨vks, vrs, h1, h2, rfl⟩ := mapM_opt_append hus
      exact ⟨vks, vrs, h1, h2, rfl⟩
    have hlen : vks.length = D.key.length := by
      rw [mapM_opt_length hvks, hlk, hpl]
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
      · exact ⟨t, List.mem_cons_self, rt, hF, fun x hx => by simp [hx]⟩
      · obtain ⟨t', ht', rt', hF', hsub⟩ := keys_rows hr hvrs fuel hrest r hrm
        exact ⟨t', List.mem_cons_of_mem _ ht', rt', hF', fun x hx => by simp [hsub x hx]⟩
  | _, _, _, .none (o := o) hF hn _, vs, hvs, _, _, _ => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvs
    obtain ⟨v, hv, -⟩ := hvs
    cases o with
    | val x => exact absurd rfl (hn x)
    | violation _ _ => simp [Outcome.value?] at hv

/-- The members of the keys of related instances. -/
theorem keyPlaces_rel {w : World} {P : Program} {j j' : Instance} (hj : IRel w j j')
    {ps : List Place} (h : keyPlaces P j = some ps) :
    ∃ ps', keyPlaces P j' = some ps' ∧ List.Forall₂ (PRel w) ps ps' := by
  unfold keyPlaces at h ⊢
  rw [IRel.definition hj]
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨D, hD, h⟩ := h
  rw [hD, Option.bind_some]
  clear hD
  generalize D.key = ks at h ⊢
  induction ks generalizing ps with
  | nil => simp at h; subst h; exact ⟨[], rfl, .nil⟩
  | cons l ks ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Option.map_eq_some_iff] at h
    obtain ⟨p, ⟨m, hm, rfl⟩, qs, hqs, rfl⟩ := h
    obtain ⟨qs', hqs', hf⟩ := ih hqs
    refine ⟨⟨j'.frame l, m.expr⟩ :: qs', ?_, .cons ⟨rfl, FRel.ofInstance hj (some l)⟩ hf⟩
    simp [List.mapM_cons, hm, hqs']

/-- Places read in the source, related to target places: target outcomes that those may have,
related by `TgtRel`. -/
theorem gets_prel {w : World} {M : Memo} :
    ∀ {ps ps' : List Place} {os : List Outcome}, Gets M ps os → List.Forall₂ (PRel w) ps ps' →
      (∀ p ∈ ps, ∀ o, M p = some o → ∀ p', PRel w p p' → Covered w p' o) →
      ∃ os', os'.length = ps'.length ∧
        (∀ (n : Nat) p x, ps'[n]? = some p → os'[n]? = some x → MayOut w p x) ∧
        List.Forall₂ (fun o o' => ∃ p' ∈ ps', TgtRel w p' o o') os os'
  | _, _, _, .nil, .nil, _ => ⟨[], rfl, by simp, .nil⟩
  | _, _, _, .cons hm hg, .cons (b := p') hR hrest, hcov => by
    have hc := hcov _ List.mem_cons_self _ hm p' hR
    obtain ⟨os', hl, hmo, hf⟩ := gets_prel hg hrest
      (fun p hp o ho p'' hpr => hcov p (List.mem_cons_of_mem _ hp) o ho p'' hpr)
    refine ⟨tgt w p' _ :: os', by simp [hl], fun n p x hp hx => ?_, .cons
      ⟨p', List.mem_cons_self, (tgt_spec hc).2⟩
      (hf.imp fun a b ⟨q, hq, h⟩ => ⟨q, List.mem_cons_of_mem _ hq, h⟩)⟩
    cases n with
    | zero => simp at hp hx; subst hp; subst hx; exact (tgt_spec hc).1
    | succ n => exact hmo n p x (by simpa using hp) (by simpa using hx)

/-- `Keys` of related elements: the target reads every element and the members of its key on
their own (`KeysW`), reading related places, with outcomes related by `JRel`. -/
theorem keysW_sim {w : World} {c : Ctx} {M : Memo} (hp : c.prog = w.ctx.prog) :
    ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome}, Keys c M ts rs os →
      ∀ {ts' : List Thunk}, List.Forall₂ (TRel w) ts ts' →
      (∀ r ∈ rs, ∀ o, M r = some o → ∀ r', PRel w r r' → Covered w r' o) →
      ∃ rs' os', KeysW w ts' rs' os' ∧ (∀ r ∈ rs, ∃ r' ∈ rs', PRel w r r') ∧
        List.Forall₂ (JRel w) os os'
  | _, _, _, .nil, _, .nil, _ => ⟨[], [], .nil, by simp, .nil⟩
  | _, _, _, .cons (rt := rt) (ps := ps) hF hpk hk hr, _ :: _, .cons htr hts, hcov => by
    obtain ⟨j', hFo, hIj, hrt⟩ := force_inst_tr htr hF
      (fun r hr' => hcov r (by simp [hr']))
    obtain ⟨ps', hps', hfp⟩ := keyPlaces_rel hIj hpk
    rw [hp] at hps'
    obtain ⟨oks', hlk, hmk, hfk⟩ := gets_prel hk hfp
      (fun p hp' => hcov p (by simp [hp']))
    obtain ⟨rr', os', hK, hrr, hfr⟩ := keysW_sim hp hr hts
      (fun r hr' => hcov r (by simp [hr']))
    refine ⟨_, _, .cons hFo hps' hlk hmk hK, fun r hm => ?_,
      .cons (Or.inl (.val (.inst hIj))) (forall₂_append (hfk.imp fun a b h => jrel_of_ex h) hfr)⟩
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨r', hr', hpr⟩ := hrt r hm
        exact ⟨r', by simp [hr'], hpr⟩
      · obtain ⟨r', hr', hpr⟩ := forall₂_mem_left hfp hm
        exact ⟨r', by simp [hr'], hpr⟩
    · obtain ⟨r', hr', hpr⟩ := hrr r hm
      exact ⟨r', by simp [hr'], hpr⟩
  | _, _, _, .none hF hn hr, _ :: _, .cons htr hts, hcov => by
    obtain ⟨o', hFo, hor, hn', hrt⟩ := force_none_tr htr hF hn
      (fun r hr' => hcov r (by simp [hr']))
    obtain ⟨rr', os', hK, hrr, hfr⟩ := keysW_sim hp hr hts
      (fun r hr' => hcov r (by simp [hr']))
    refine ⟨_, _, .none hFo hn' hK, fun r hm => ?_, .cons (Or.inl hor) hfr⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨r', hr', hpr⟩ := hrt r hm
      exact ⟨r', by simp [hr'], hpr⟩
    · obtain ⟨r', hr', hpr⟩ := hrr r hm
      exact ⟨r', by simp [hr'], hpr⟩

/-! ## `keyedOut` under related values -/

/-- Related rows: related instances and related key parts. -/
def RowRel (w : World) (r r' : Instance × List Value) : Prop :=
  IRel w r.1 r'.1 ∧ List.Forall₂ (VRel w) r.2 r'.2

theorem parseRows_sim {w : World} (P : Program) :
    ∀ (fuel : Nat) {vs vs' : List Value}, List.Forall₂ (VRel w) vs vs' →
      ∀ {rows : List (Instance × List Value)}, P.parseRows fuel vs = some rows →
      ∃ rows', P.parseRows fuel vs' = some rows' ∧ List.Forall₂ (RowRel w) rows rows'
  | 0, _, _, .nil, rows, h => by
    simp [Program.parseRows] at h; subst h; exact ⟨[], by simp [Program.parseRows], .nil⟩
  | 0, _, _, .cons _ _, rows, h => by simp [Program.parseRows] at h
  | fuel + 1, _, _, .nil, rows, h => by
    simp [Program.parseRows] at h; subst h; exact ⟨[], by simp [Program.parseRows], .nil⟩
  | fuel + 1, x :: xs, x' :: xs', .cons hx hxs, rows, h => by
    cases x with
    | inst j =>
      obtain ⟨j', rfl, hIj⟩ := VRel.inst_left hx
      simp only [Program.parseRows] at h ⊢
      rw [show P.keyLen j'.definition = P.keyLen j.definition by rw [IRel.definition hIj]]
      obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.mp h
      rw [hn, Option.bind_some]
      have hl := hxs.length_eq
      by_cases hlt : xs.length < n
      · simp [hlt] at h
      · simp only [hlt, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨rest, hrest, rfl⟩ := h
        obtain ⟨rest', hrest', hf⟩ := parseRows_sim P fuel (List.forall₂_drop n hxs) hrest
        rw [← hl]
        simp only [hlt, ↓reduceIte, hrest', Option.map_some]
        exact ⟨_, rfl, .cons ⟨hIj, List.forall₂_take n hxs⟩ hf⟩
    | bool _ => simp [Program.parseRows] at h
    | num _ => simp [Program.parseRows] at h
    | amt _ _ => simp [Program.parseRows] at h
    | text _ => simp [Program.parseRows] at h
    | range _ _ => simp [Program.parseRows] at h
    | list _ => simp [Program.parseRows] at h
    | keyed _ => simp [Program.parseRows] at h

theorem emptyPart_rel {w : World} {a a' : Value} (h : VRel w a a') :
    EmptyPart a ↔ EmptyPart a' := by
  cases h with
  | same => exact Iff.rfl
  | range ha hb => simp only [EmptyPart, scOf_rel ha, scOf_rel hb]
  | list _ _ => simp [EmptyPart]
  | inst _ => simp [EmptyPart]
  | keyed _ _ _ _ _ => simp [EmptyPart]

theorem partMatches_rel {w : World} {a a' : Value} (h : VRel w a a') (x : Sc) :
    partMatches a x ↔ partMatches a' x := by
  cases h with
  | same => exact Iff.rfl
  | range ha hb => simp only [partMatches, scOf_rel ha, scOf_rel hb]
  | list _ _ => simp [partMatches, scOf, view]
  | inst _ => simp [partMatches, scOf, view]
  | keyed _ _ _ _ _ => simp [partMatches, scOf, view]

theorem forall₂_partMatches {w : World} :
    ∀ {a a' : List Value}, List.Forall₂ (VRel w) a a' → ∀ {xs : List Sc},
      List.Forall₂ partMatches a xs ↔ List.Forall₂ partMatches a' xs
  | [], [], .nil, xs => Iff.rfl
  | _ :: _, _ :: _, .cons hx hxs, xs => by
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.forall₂_cons]
      rw [partMatches_rel hx, forall₂_partMatches hxs]

theorem conflict_rel {w : World} {a a' b b' : List Value} (ha : List.Forall₂ (VRel w) a a')
    (hb : List.Forall₂ (VRel w) b b') : Conflict a b ↔ Conflict a' b' := by
  unfold Conflict
  constructor
  · rintro ⟨xs, h1, h2⟩
    exact ⟨xs, (forall₂_partMatches ha).mp h1, (forall₂_partMatches hb).mp h2⟩
  · rintro ⟨xs, h1, h2⟩
    exact ⟨xs, (forall₂_partMatches ha).mpr h1, (forall₂_partMatches hb).mpr h2⟩

theorem distinct_rel {w : World} :
    ∀ {rows rows' : List (Instance × List Value)}, List.Forall₂ (RowRel w) rows rows' →
      (Distinct rows ↔ Distinct rows')
  | [], [], .nil => Iff.rfl
  | r :: rs, r' :: rs', .cons hr hrs => by
    unfold Distinct at *
    simp only [List.pairwise_cons]
    have ih := distinct_rel hrs
    unfold Distinct at ih
    rw [ih]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun s' hs' => ?_, h2⟩
      obtain ⟨s, hs, hss⟩ := forall₂_mem_right hrs hs'
      exact fun hc => h1 s hs ((conflict_rel hr.2 hss.2).mpr hc)
    · rintro ⟨h1, h2⟩
      refine ⟨fun s hs => ?_, h2⟩
      obtain ⟨s', hs', hss⟩ := forall₂_mem_left hrs hs
      exact fun hc => h1 s' hs' ((conflict_rel hr.2 hss.2).mp hc)

theorem filter_rel {α β : Type} {R : α → β → Prop} {p : α → Bool} {p' : β → Bool}
    (hp : ∀ a b, R a b → p a = p' b) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
      List.Forall₂ R (l.filter p) (l'.filter p')
  | [], [], .nil => .nil
  | a :: l, b :: l', .cons hab h => by
    simp only [List.filter_cons, hp a b hab]
    split
    · exact .cons hab (filter_rel hp h)
    · exact filter_rel hp h

theorem flatMap_rel {w : World} :
    ∀ {rows rows' : List (Instance × List Value)}, List.Forall₂ (RowRel w) rows rows' →
      List.Forall₂ (VRel w) (rows.flatMap (·.2)) (rows'.flatMap (·.2))
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hr hrs => by
    simp only [List.flatMap_cons]
    exact forall₂_append hr.2 (flatMap_rel hrs)

theorem emptyParts_rel {w : World} {rows rows' : List (Instance × List Value)}
    (h : List.Forall₂ (RowRel w) rows rows') :
    List.Forall₂ (VRel w) (emptyParts rows) (emptyParts rows') := by
  unfold emptyParts
  exact filter_rel (fun a b hab => by simp [emptyPart_rel hab]) (flatMap_rel h)

theorem raiseAll_some_iff {c : Ctx} {Φ : Frame} {rs : List Requirement} :
    (∃ o, c.raiseAll Φ rs = some o) ↔ rs ≠ [] := by
  unfold Ctx.raiseAll violationOf
  constructor
  · rintro ⟨o, ho⟩ hrs
    subst hrs
    simp [Sources.dedup] at ho
  · intro hrs
    have hne : Sources.dedup (rs.map fun r => (⟨c.subject Φ, r⟩ : Source)) ≠ [] := by
      intro hd
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hrs
      have := (Sources.mem_dedup (ss := rs.map fun r => (⟨c.subject Φ, r⟩ : Source))
        (x := ⟨c.subject Φ, x⟩)).mpr (List.mem_map_of_mem hx)
      rw [hd] at this
      simp at this
    exact ⟨_, dite_eq_right_of_eq_false (eq_false hne)⟩

theorem raiseAll_eq {c : Ctx} {Φ : Frame} {rs : List Requirement} {o : Outcome}
    (h : c.raiseAll Φ rs = some o) : ∃ S hS, o = .violation S hS := by
  unfold Ctx.raiseAll violationOf at h
  split at h
  · cases h
  · cases h; exact ⟨_, _, rfl⟩

theorem raiseAll_violation {c : Ctx} {Φ : Frame} {rs : List Requirement} {o : Outcome}
    (h : c.raiseAll Φ rs = some o) (hn : ∀ r ∈ rs, r ≠ .present) :
    (∃ S hS, o = .violation S hS) ∧ ¬ o.HasPresent := by
  unfold Ctx.raiseAll violationOf at h
  split at h
  · cases h
  · cases h
    refine ⟨⟨_, _, rfl⟩, ?_⟩
    rintro ⟨s, hs, hp⟩
    simp only [Outcome.sources] at hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (Sources.mem_dedup.mp hs)
    exact hn r hr hp

/-- `unique` and `index` under related values. -/
theorem keyedOut_sim {w : World} {c c' : Ctx} (hp : c.prog = c'.prog) {Φ Ψ : Frame} {b : Bool}
    {vs vs' : List Value} (hvs : List.Forall₂ (VRel w) vs vs') {o : Outcome}
    (h : keyedOut c Φ b vs = some o) : ∃ o', keyedOut c' Ψ b vs' = some o' ∧ ORel w o o' := by
  unfold keyedOut at h ⊢
  obtain ⟨rows, hrows, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rows', hrows', hf⟩ := parseRows_sim c.prog vs.length hvs hrows
  rw [← hp, ← hvs.length_eq, hrows', Option.bind_some]
  have hE := emptyParts_rel hf
  have hEe : emptyParts rows = [] ↔ emptyParts rows' = [] := by
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, hE.length_eq]
  have hD := distinct_rel hf
  have hcond : (emptyParts rows ≠ [] ∨ (b = true ∧ ¬ Distinct rows)) ↔
      (emptyParts rows' ≠ [] ∨ (b = true ∧ ¬ Distinct rows')) := by
    simp only [ne_eq, hEe, hD]
  by_cases hc : emptyParts rows ≠ [] ∨ (b = true ∧ ¬ Distinct rows)
  · have hc' := hcond.mp hc
    simp only [hc, ↓reduceIte] at h
    simp only [hc', ↓reduceIte]
    obtain ⟨o', ho'⟩ : ∃ o', c'.raiseAll Ψ ((emptyParts rows').map Requirement.keyContainsValue ++
        (if b = true then (conflictKeys rows').map Requirement.keysDistinct
          else [])) = some o' := by
      refine raiseAll_some_iff.mpr fun he => ?_
      simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at he
      rcases hc' with h1 | ⟨h1, h2⟩
      · exact h1 he.1
      · simp only [h1, ↓reduceIte, List.map_eq_nil_iff] at he
        exact ProgressKeyed.conflictKeys_ne rows' h2 he.2
    have hnp : ∀ (rows : List (Instance × List Value)), ∀ r ∈
        ((emptyParts rows).map Requirement.keyContainsValue ++
          (if b = true then (conflictKeys rows).map Requirement.keysDistinct
            else [])), r ≠ .present := by
      intro rows r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr; simp
      · split at hr
        · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr; simp
        · simp at hr
    obtain ⟨⟨S, hS, rfl⟩, hnS⟩ := raiseAll_violation h (hnp rows)
    obtain ⟨⟨S', hS', rfl⟩, -⟩ := raiseAll_violation ho' (hnp rows')
    exact ⟨_, ho', .violation fun hpr => absurd hpr hnS⟩
  · have hc' : ¬ (emptyParts rows' ≠ [] ∨ (b = true ∧ ¬ Distinct rows')) := fun h' => hc (hcond.mpr h')
    simp only [hc, ↓reduceIte] at h
    simp only [hc', ↓reduceIte]
    by_cases hd : Distinct rows
    · have hd' := hD.mp hd
      simp only [hd, ↓reduceIte, Option.some.injEq] at h
      simp only [hd', ↓reduceIte]
      subst h
      refine ⟨_, rfl, ?_⟩
      cases b with
      | false => exact .val .same
      | true =>
        refine .val (.keyed hf.length_eq (fun k r r' h1 h2 => (forall₂_idx hf k r r' h1 h2).1)
          (fun k r r' h1 h2 => (forall₂_idx hf k r r' h1 h2).2.length_eq)
          (fun k r r' n x x' h1 h2 h3 h4 => forall₂_idx (forall₂_idx hf k r r' h1 h2).2 n x x' h3 h4)
          hd)
    · have hd' : ¬ Distinct rows' := fun h' => hd (hD.mpr h')
      simp only [hd, ↓reduceIte, Option.some.injEq] at h
      simp only [hd', ↓reduceIte]
      subst h
      exact ⟨_, rfl, .val .same⟩

/-- What `keyedOut` gives: a violation, a boolean, or the rows of the values. -/
theorem keyedOut_cases {c : Ctx} {Φ : Frame} {b : Bool} {vs : List Value} {o : Outcome}
    (h : keyedOut c Φ b vs = some o) :
    (∃ S hS, o = .violation S hS) ∨ (∃ x, o = .val (.bool x)) ∨
      ∃ rows, c.prog.parseRows vs.length vs = some rows ∧ o = .val (.keyed rows) := by
  unfold keyedOut at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨rows, hrows, h⟩ := h
  by_cases hc : emptyParts rows ≠ [] ∨ (b = true ∧ ¬ Distinct rows)
  · simp only [hc, ↓reduceIte] at h
    exact Or.inl (raiseAll_eq h)
  · simp only [hc, ↓reduceIte] at h
    by_cases hd : Distinct rows
    · simp only [hd, ↓reduceIte, Option.some.injEq] at h
      subst h
      cases b
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inr (Or.inr ⟨rows, hrows, rfl⟩)
    · simp only [hd, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact Or.inr (Or.inl ⟨_, rfl⟩)

end QuerySimStepList

end Lemma.Ir
