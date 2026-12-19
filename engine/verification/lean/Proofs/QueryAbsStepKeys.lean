module

public import Proofs.QueryAbsStepLists
public import Proofs.ProgressKeyed
public import Proofs.Fails

/-! `unique` and `index`, the rep
forms of `find`, and `lookup` over a concrete table with a `Top` key place, against the world.

- `unique`, `index` over the one list `v` of the list place (`hpin`): every run is a run of `KeysW`
  with `strict` (`keys_inv`, `keys_outcomes`, `keys_reads`). A run exists exactly when every element
  may be keyed (`KeyOK`: a violation, or an instance whose key places all have an outcome); it then
  reads the list and every place `KeyReadAt` an element; it may give a `present` source exactly when
  such a place may (`keys_present`); a violation exactly when such a place may be one or the rows may
  give one (`keys_noValue`); and the values of `keyedOut` over one row per element (`KeyRow`,
  `keys_values`). `keyedOut` always has an outcome on a run (`keysW_strict_some`: the Rust's panic
  `no rule applies: a table of rows` is unreachable).
- The rep forms (`keys_rep`): `keysEvery`, `keysAnyTop`, `keysAnyViolation`, `elemInsts` and
  `ARep.values` decide these over exact reps of the places the Rust looks up (`KeyLook`).
- `unique`, `index` of a `Top` list: a run reads the list alone and passes its `present` source on
  (`keys_top`); every run is `Top` and reads `KeyRead` (`FamilyUnobserved.keys`).
- `find` (`find_outcomes_rep`): `Earlier` is `(reps.take j).all (mayBool false)`; the Rust's
  prefix of conditions and its `forced` list give `findReads` and `foundAt` of the full reps
  (`findReads_prefix`, `foundAt_prefix`), and its test `none_matches`
  (`m = n ∧ (n = 0 ∨ mayBool false reps[n-1])`) holds exactly when every condition may be `false`
  (`noneMatches_iff`).
- `lookup` over a table pinned to distinct rows with a `Top` key place (`lookup_key_top`): a run
  exactly when every key place has an outcome, reading the table and every key; a `present` source
  then; its values are instances, those of `lookupRow` (`lookup_exact`). The
  Rust's distinct key places (`lookupKeys`) meet the premises of `lookup_exact`. -/

@[expose] public section

namespace Lemma.Ir

/-! ## Rep functions of `astep/lists.rs` -/

/-- `Rep::is_top`. -/
def ARep.isTop : ARep → Bool
  | .top _ => true
  | _ => false

/-- `has_values`: the set may be a value and is not `Top`. -/
def ARep.hasValues : ARep → Bool
  | .single _ => true
  | .plain _ p => !p.isEmpty
  | .top _ => false

/-- `values_of`: the values of a set that is not `Top` (none for `Top`, where the Rust does not ask). -/
def ARep.values : ARep → List Value
  | .single r => [r]
  | .plain _ p => p.lists ++ p.insts.map .inst ++ p.other
  | .top _ => []

/-- The instances an element of `unique` or `index` may be (`element_keys`): a ready thunk its
value when it is one, a pending one the instances of the set of its place. -/
def elemInsts (R : Place → ARep) : Thunk → List Instance
  | .ready (.inst j) => [j]
  | .ready _ => []
  | .pending e Ψ => (R ⟨Ψ, e⟩).parts.insts

/-- An element may be a violation (`element_keys`: `violation`). -/
def elemViolation (R : Place → ARep) : Thunk → Bool
  | .ready _ => false
  | .pending e Ψ => (R ⟨Ψ, e⟩).mayViolation

/-- The place of an element is `Top` (`element_keys`: `any_top`). -/
def elemTop (R : Place → ARep) : Thunk → Bool
  | .ready _ => false
  | .pending e Ψ => (R ⟨Ψ, e⟩).isTop

/-- `choice_of` for the instance `j`: its key places, all with an outcome (`complete`), and `k` of
their sets. -/
def keyChoice (P : Program) (R : Place → ARep) (j : Instance) (k : List ARep → Bool) : Bool :=
  match keyPlaces P j with
  | some ps => (ps.all fun p => !(R p).isEmptyB) && k (ps.map R)
  | none => false

/-- `run.every`: every element may be a violation or has a complete choice. -/
def keysEvery (P : Program) (R : Place → ARep) (ts : List Thunk) : Bool :=
  ts.all fun t => elemViolation R t || (elemInsts R t).any fun j => keyChoice P R j fun _ => true

/-- `run.any_top`: the place of an element, or a key place of a complete choice, is `Top`. -/
def keysAnyTop (P : Program) (R : Place → ARep) (ts : List Thunk) : Bool :=
  ts.any fun t => elemTop R t || (elemInsts R t).any fun j => keyChoice P R j (·.any ARep.isTop)

/-- `run.any_violation`: an element, or a key place of a complete choice, may be a violation. -/
def keysAnyViolation (P : Program) (R : Place → ARep) (ts : List Thunk) : Bool :=
  ts.any fun t => elemViolation R t ||
    (elemInsts R t).any fun j => keyChoice P R j (·.any ARep.mayViolation)

/-- The conditions that `find` of `astep/lists.rs` looks at (its `reps`): each while every earlier
one may be `false`. -/
def findPrefix : List ARep → List ARep
  | [] => []
  | r :: rs => r :: (if r.mayBool false then findPrefix rs else [])

/-- The Rust's `forced` over the conditions looked at: the condition may be `true` and its element
may be forced. -/
def findForced : List ARep → List Bool → List Bool
  | r :: rs, f :: fs => (r.mayBool true && f) :: findForced rs fs
  | _, _ => []

/-- The Rust's `none_matches`: `m == n && (n == 0 || may_bool(false, reps[n - 1]))`, with
`m = find_reads(reps, forced)` over the conditions looked at. -/
def noneMatches (reps : List ARep) (fs : List Bool) : Bool :=
  findReads (findPrefix reps) (findForced (findPrefix reps) fs) == reps.length &&
    (reps.length == 0 || match (findPrefix reps)[reps.length - 1]? with
      | some r => r.mayBool false
      | none => false)

namespace AbsStep

open Classical
open QueryDepthW Family Decide

variable {w : Late.World}

/-! ## Index-wise lists -/

theorem f2_of_idx {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {u : List β},
    l.length = u.length → (∀ (n : Nat) a b, l[n]? = some a → u[n]? = some b → R a b) → List.Forall₂ R l u
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: u, h, hR =>
    .cons (hR 0 a b rfl rfl) (f2_of_idx (by simpa using h)
      (fun n a' b' h1 h2 => hR (n + 1) a' b' (by simpa using h1) (by simpa using h2)))

theorem idx_of_f2 {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {u : List β},
    List.Forall₂ R l u → ∀ (n : Nat) a b, l[n]? = some a → u[n]? = some b → R a b
  | _, _, .nil, n, _, _, h, _ => by simp at h
  | _, _, .cons h0 hr, 0, _, _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    exact h0
  | _, _, .cons _ hr, n + 1, _, _, h1, h2 => idx_of_f2 hr n _ _ (by simpa using h1) (by simpa using h2)

/-! ## `unique` and `index`: `KeysW` -/

/-- An element of `unique` or `index` may be read by a run of `KeysW` (`element_keys`,
`choice_of`): it may have an outcome with no value, or be an instance whose key places all have an
outcome. -/
def KeyOK (w : Late.World) (t : Thunk) : Prop :=
  (∃ o, Late.ForceOut w t o ∧ o.NoValue) ∨
    ∃ j ps, Late.ForceOut w t (.val (.inst j)) ∧ keyPlaces w.ctx.prog j = some ps ∧
      ∀ p ∈ ps, ∃ x, Late.MayOut w p x

/-- A place that a run of `KeysW` reads for the element `t`: the place of `t`, or a key place of an
instance that `t` may be whose key places all have an outcome (`run.reads`). -/
def KeyReadAt (w : Late.World) (t : Thunk) (r : Place) : Prop :=
  r ∈ t.reads ∨ ∃ j ps, Late.ForceOut w t (.val (.inst j)) ∧ keyPlaces w.ctx.prog j = some ps ∧
    (∀ p ∈ ps, ∃ x, Late.MayOut w p x) ∧ r ∈ ps

/-- A row that an element may give: an instance it may be, and a value for each key place, one that
the place may have. -/
def KeyRow (w : Late.World) (t : Thunk) (r : Instance × List Value) : Prop :=
  Late.ForceOut w t (.val (.inst r.1)) ∧ ∃ ps, keyPlaces w.ctx.prog r.1 = some ps ∧
    List.Forall₂ (fun p v => Late.MayOut w p (.val v)) ps r.2

theorem key_outs {ps : List Place} (h : ∀ p ∈ ps, ∃ x, Late.MayOut w p x) :
    ∃ oks : List Outcome, oks.length = ps.length ∧
      ∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x → Late.MayOut w p x := by
  induction ps with
  | nil => exact ⟨[], rfl, fun n p x hp _ => by simp at hp⟩
  | cons q ps ih =>
    obtain ⟨y, hy⟩ := h q List.mem_cons_self
    obtain ⟨oks, hl, hk⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    refine ⟨y :: oks, by simp [hl], fun n p x hp hx => ?_⟩
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hx
      subst hp hx
      exact hy
    | succ n => exact hk n p x (by simpa using hp) (by simpa using hx)

theorem key_outs_all {ps : List Place} {oks : List Outcome} (hl : oks.length = ps.length)
    (hk : ∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x → Late.MayOut w p x) :
    ∀ p ∈ ps, ∃ x, Late.MayOut w p x := by
  intro p hp
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hp
  have hlt : n < oks.length := hl ▸ (List.getElem?_eq_some_iff.mp hn).1
  exact ⟨_, hk n p _ hn (List.getElem?_eq_getElem hlt)⟩

theorem key_outs_mem {ps : List Place} {oks : List Outcome} (hl : oks.length = ps.length)
    (hk : ∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x → Late.MayOut w p x) {x : Outcome}
    (hx : x ∈ oks) : ∃ p ∈ ps, Late.MayOut w p x := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hx
  have hlt : n < ps.length := hl ▸ (List.getElem?_eq_some_iff.mp hn).1
  exact ⟨ps[n], List.getElem_mem hlt, hk n _ x (List.getElem?_eq_getElem hlt) hn⟩

/-- **A run of `KeysW` exists** exactly when every element may be keyed (`run.every`). -/
theorem keysW_exists : ∀ ts : List Thunk, (∃ rs os, Late.KeysW w ts rs os) ↔ ∀ t ∈ ts, KeyOK w t
  | [] => ⟨fun _ _ h => by simp at h, fun _ => ⟨[], [], .nil⟩⟩
  | t :: ts => by
    rw [List.forall_mem_cons, ← keysW_exists ts]
    constructor
    · rintro ⟨rs, os, hK⟩
      cases hK with
      | cons hf hp hl hk hr => exact ⟨Or.inr ⟨_, _, hf, hp, key_outs_all hl hk⟩, _, _, hr⟩
      | none hf hn hr => exact ⟨Or.inl ⟨_, hf, hn⟩, _, _, hr⟩
    · rintro ⟨⟨o, hf, hn⟩ | ⟨j, ps, hf, hp, hall⟩, rs, os, hr⟩
      · exact ⟨_, _, .none hf hn hr⟩
      · obtain ⟨oks, hl, hk⟩ := key_outs hall
        exact ⟨_, _, .cons hf hp hl hk hr⟩

/-- A keyed element before a run of the rest: a run that reads the place of the element and all
that the rest read. -/
theorem keysW_cons_of {t : Thunk} {ts : List Thunk} {rr : List Place} {os : List Outcome}
    (h : KeyOK w t) (hr : Late.KeysW w ts rr os) :
    ∃ rs os', Late.KeysW w (t :: ts) rs os' ∧ (∀ x ∈ t.reads, x ∈ rs) ∧ ∀ x ∈ rr, x ∈ rs := by
  rcases h with ⟨o, hf, hn⟩ | ⟨j, ps, hf, hp, hall⟩
  · exact ⟨_, _, .none hf hn hr, fun x hx => List.mem_append_left _ hx,
      fun x hx => List.mem_append_right _ hx⟩
  · obtain ⟨oks, hl, hk⟩ := key_outs hall
    exact ⟨_, _, .cons hf hp hl hk hr,
      fun x hx => List.mem_append_left _ (List.mem_append_left _ hx),
      fun x hx => List.mem_append_right _ hx⟩

/-- **The places a run of `KeysW` may read**: when every element may be keyed, the places
`KeyReadAt` an element. -/
theorem keysW_reads : ∀ (ts : List Thunk) (r : Place),
    (∃ rs os, Late.KeysW w ts rs os ∧ r ∈ rs) ↔ (∀ t ∈ ts, KeyOK w t) ∧ ∃ t ∈ ts, KeyReadAt w t r
  | [], r => by
    constructor
    · rintro ⟨rs, os, hK, hr⟩
      cases hK
      simp at hr
    · rintro ⟨-, t, ht, -⟩
      simp at ht
  | t :: ts, r => by
    constructor
    · rintro ⟨rs, os, hK, hr⟩
      refine ⟨(keysW_exists _).mp ⟨_, _, hK⟩, ?_⟩
      cases hK with
      | cons hf hp hl hk hrest =>
        rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · exact ⟨t, List.mem_cons_self, Or.inl hr⟩
          · exact ⟨t, List.mem_cons_self, Or.inr ⟨_, _, hf, hp, key_outs_all hl hk, hr⟩⟩
        · obtain ⟨-, t', ht', hra⟩ := (keysW_reads ts r).mp ⟨_, _, hrest, hr⟩
          exact ⟨t', List.mem_cons_of_mem _ ht', hra⟩
      | none hf hn hrest =>
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨t, List.mem_cons_self, Or.inl hr⟩
        · obtain ⟨-, t', ht', hra⟩ := (keysW_reads ts r).mp ⟨_, _, hrest, hr⟩
          exact ⟨t', List.mem_cons_of_mem _ ht', hra⟩
    · rintro ⟨hall, t', ht', hra⟩
      have hrest : ∀ t ∈ ts, KeyOK w t := fun t h => hall t (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp ht' with rfl | ht'
      · obtain ⟨rr, os, hr⟩ := (keysW_exists ts).mpr hrest
        rcases hra with hra | ⟨j, ps, hf, hp, hk, hra⟩
        · obtain ⟨rs, os', hK, h1, -⟩ := keysW_cons_of (hall t' List.mem_cons_self) hr
          exact ⟨rs, os', hK, h1 r hra⟩
        · obtain ⟨oks, hl, hk'⟩ := key_outs hk
          exact ⟨_, _, .cons hf hp hl hk' hr, List.mem_append_left _ (List.mem_append_right _ hra)⟩
      · obtain ⟨rr, os, hr, hm⟩ := (keysW_reads ts r).mpr ⟨hrest, t', ht', hra⟩
        obtain ⟨rs, os', hK, -, h2⟩ := keysW_cons_of (hall t List.mem_cons_self) hr
        exact ⟨rs, os', hK, h2 r hm⟩

/-- An outcome with no value that a run of `KeysW` reads is one of a place it reads. -/
theorem keysW_mem_noValue : ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome},
    Late.KeysW w ts rs os → ∀ x ∈ os, x.NoValue → ∃ t ∈ ts, ∃ r, KeyReadAt w t r ∧ Late.MayOut w r x
  | _, _, _, .nil, x, hx, _ => by simp at hx
  | t :: ts, _, _, .cons hf hp hl hk hr, x, hx, hn => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd rfl (hn _)
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨p, hp', hpx⟩ := key_outs_mem hl hk hx
      exact ⟨t, List.mem_cons_self, p, Or.inr ⟨_, _, hf, hp, key_outs_all hl hk, hp'⟩, hpx⟩
    · obtain ⟨t', ht', r, hra, hrx⟩ := keysW_mem_noValue hr x hx hn
      exact ⟨t', List.mem_cons_of_mem _ ht', r, hra, hrx⟩
  | t :: ts, _, _, .none hf hn' hr, x, hx, hn => by
    rcases List.mem_cons.mp hx with rfl | hx
    · cases hf with
      | ready => exact absurd rfl (hn _)
      | @pending e Ψ _ hm =>
        exact ⟨_, List.mem_cons_self, ⟨Ψ, e⟩, Or.inl (List.mem_singleton_self _), hm⟩
    · obtain ⟨t', ht', r, hra, hrx⟩ := keysW_mem_noValue hr x hx hn
      exact ⟨t', List.mem_cons_of_mem _ ht', r, hra, hrx⟩

/-- **The outcomes with no value that a run of `KeysW` may read**, of a kind `P` (any violation, or
one with a `present` source): when every element may be keyed, those of the places `KeyReadAt` an
element. -/
theorem keysW_noValue_iff (P : Outcome → Prop) (hP : ∀ y, P y → y.NoValue) (ts : List Thunk) :
    (∃ rs os, Late.KeysW w ts rs os ∧ ∃ x ∈ os, P x) ↔
      (∀ t ∈ ts, KeyOK w t) ∧ ∃ t ∈ ts, ∃ r, KeyReadAt w t r ∧ ∃ y, Late.MayOut w r y ∧ P y := by
  constructor
  · rintro ⟨rs, os, hK, x, hx, hPx⟩
    obtain ⟨t, ht, r, hra, hrx⟩ := keysW_mem_noValue hK x hx (hP x hPx)
    exact ⟨(keysW_exists _).mp ⟨_, _, hK⟩, t, ht, r, hra, x, hrx, hPx⟩
  · rintro ⟨hall, t, ht, r, hra, y, hy, hPy⟩
    obtain ⟨rs, os, hK, hr⟩ := (keysW_reads ts r).mpr ⟨hall, t, ht, hra⟩
    obtain ⟨rs', os', hK', hm⟩ := keysW_upd hy (hP y hPy) ts hK hr
    exact ⟨rs', os', hK', y, hm, hPy⟩

/-- The values a run of `KeysW` reads, when all are values, are the flat rows of a row per
element. -/
theorem keysW_vals : ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome}, Late.KeysW w ts rs os →
    ∀ vs : List Value, os = vs.map .val →
      ∃ rows, List.Forall₂ (KeyRow w) ts rows ∧ vs = FKeyed.flat rows
  | _, _, _, .nil, vs, h => by
    cases vs with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons => simp at h
  | _, _, _, .cons (j := j) (ps := ps) (oks := oks) hf hp hl hk hr, vs, h => by
    cases vs with
    | nil => simp at h
    | cons v0 vs =>
      simp only [List.map_cons, List.cons.injEq, Outcome.val.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨a, b', rfl, ha, hb⟩ := List.map_eq_append_iff.mp h.symm
      obtain ⟨rows, hrows, rfl⟩ := keysW_vals hr b' hb.symm
      refine ⟨(j, a) :: rows, .cons ⟨hf, ps, hp, ?_⟩ hrows, by simp [FKeyed.flat]⟩
      subst ha
      refine f2_of_idx (by simpa using hl.symm) (fun n p v h1 h2 => hk n p _ h1 ?_)
      simp [h2]
  | _, _, _, .none hf hn hr, vs, h => by
    cases vs with
    | nil => simp at h
    | cons v0 vs =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact (hn v0 h.1).elim

/-- A row per element gives a run of `KeysW` whose outcomes are the flat rows. -/
theorem keysW_of_rows : ∀ {ts : List Thunk} {rows : List (Instance × List Value)},
    List.Forall₂ (KeyRow w) ts rows → ∃ rs, Late.KeysW w ts rs ((FKeyed.flat rows).map .val)
  | _, _, .nil => ⟨[], by simpa [FKeyed.flat] using Late.KeysW.nil⟩
  | _, (j, a) :: rows, .cons ⟨hf, ps, hp, hF⟩ hr => by
    obtain ⟨rr, hK⟩ := keysW_of_rows hr
    have hK' := Late.KeysW.cons (oks := a.map Outcome.val) hf hp (by simpa using hF.length_eq.symm)
      (fun n p x h1 h2 => by
        simp only [List.getElem?_map, Option.map_eq_some_iff] at h2
        obtain ⟨v, hv, rfl⟩ := h2
        exact idx_of_f2 hF n p v h1 hv) hK
    have he : (FKeyed.flat ((j, a) :: rows)).map Outcome.val =
        .val (.inst j) :: (a.map .val ++ (FKeyed.flat rows).map .val) := by
      simp [FKeyed.flat]
    rw [he]
    exact ⟨_, hK'⟩

theorem keyLen_of {P : Program} {j : Instance} {ps : List Place}
    (hp : keyPlaces P j = some ps) : P.keyLen j.definition = some ps.length := by
  unfold keyPlaces at hp
  obtain ⟨D, hD, hm⟩ := Option.bind_eq_some_iff.mp hp
  simp [Program.keyLen, hD, FKeyed.mapM_length hm]

/-- **`keyedOut` has an outcome on every run** of `KeysW`: the rows parse. -/
theorem keysW_strict_some {Φ : Frame} {b : Bool} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (hK : Late.KeysW w ts rs os) : ∃ o, strict os (keyedOut w.ctx Φ b) = some o := by
  by_cases hall : os.all Outcome.IsVal = true
  · obtain ⟨vs, rfl⟩ := all_val (fun x hx => by
      have := List.all_eq_true.mp hall x hx
      cases x with
      | val v => exact ⟨v, rfl⟩
      | violation => simp [Outcome.IsVal] at this)
    rw [(strictLike_strict [] _).vals]
    obtain ⟨rows, hrows, rfl⟩ := keysW_vals hK vs rfl
    refine ProgressKeyed.keyedOut_isSome (FKeyed.parseRows_flat _ rows _ (FKeyed.length_flat rows)
      (fun r hr => ?_))
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hr
    have hlt : n < ts.length := by rw [hrows.length_eq]; exact (List.getElem?_eq_some_iff.mp hn).1
    obtain ⟨-, ps, hp, hF⟩ := idx_of_f2 hrows n _ _ (List.getElem?_eq_getElem hlt) hn
    rw [keyLen_of hp, hF.length_eq]
  · obtain ⟨o, ho, -⟩ := combined_some hall
    refine ⟨o, ?_⟩
    unfold strict
    rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
    exact ho

/-- **`keyedOut` gives no `present` source.** -/
theorem keyedOut_notPresent {c : Ctx} {Φ : Frame} {b : Bool} {vs : List Value} {o : Outcome}
    (h : keyedOut c Φ b vs = some o) : ¬ o.HasPresent := by
  rintro ⟨s, hs, hp⟩
  obtain ⟨-, rows, -, hr⟩ := keyedOut_fails h hs
  rw [hp] at hr
  rcases hr with ⟨v, hv, -⟩ | ⟨-, k, hk, -⟩
  · cases hv
  · cases hk

/-- A Keys run of a memo of the world is a run of `KeysW`. -/
theorem keysW_of_keys {M : Memo} : ∀ {ts : List Thunk} {rs : List Place} {os : List Outcome},
    Keys w.ctx M ts rs os → Valid w M rs → Late.KeysW w ts rs os
  | _, _, _, .nil, _ => .nil
  | _, _, _, .cons hf hp hk hr, hV => by
    have hrt := forces_reads hf
    subst hrt
    refine .cons (forceOut_of_forces hf (Decide.valid_sub hV fun x hx => by simp [hx]))
      hp (gets_len hk) (fun n p x h1 h2 => ?_)
      (keysW_of_keys hr (Decide.valid_sub hV fun x hx => by simp [hx]))
    have hM := idx_of_f2 (gets_iff.mp hk) n p x h1 h2
    exact hV p (by simp [List.mem_of_getElem? h1]) x hM
  | _, _, _, .none hf hn hr, hV => by
    have hrt := forces_reads hf
    subst hrt
    exact .none (forceOut_of_forces hf (Decide.valid_sub hV fun x hx => by simp [hx])) hn
      (keysW_of_keys hr (Decide.valid_sub hV fun x hx => by simp [hx]))

/-! ## Strict outcomes -/

theorem all_val_of {os : List Outcome} (hall : os.all Outcome.IsVal = true) :
    ∃ vs : List Value, os = vs.map .val :=
  all_val (fun x hx => by
    have := List.all_eq_true.mp hall x hx
    cases x with
    | val v => exact ⟨v, rfl⟩
    | violation => simp [Outcome.IsVal] at this)

theorem strict_noVal {os : List Outcome} {f : List Value → Option Outcome}
    (hall : ¬ os.all Outcome.IsVal = true) :
    ∃ o, strict os f = some o ∧ o.NoValue ∧ (o.HasPresent ↔ ∃ x ∈ os, x.HasPresent) := by
  obtain ⟨o, ho, hn, hp⟩ := combined_some hall
  refine ⟨o, ?_, hn, hp⟩
  unfold strict
  rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
  exact ho

/-- What `strict` gives: `f` of the values, or a violation of operands when one has no value, with
a `present` source exactly when one has one. -/
theorem strict_split {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (ho : strict os f = some o) :
    (∃ vs, os = vs.map .val ∧ f vs = some o) ∨
      (o.NoValue ∧ (∃ x ∈ os, x.NoValue) ∧ (o.HasPresent ↔ ∃ x ∈ os, x.HasPresent)) := by
  by_cases hall : os.all Outcome.IsVal = true
  · obtain ⟨vs, rfl⟩ := all_val_of hall
    rw [(strictLike_strict [] f).vals] at ho
    exact Or.inl ⟨vs, rfl, ho⟩
  · obtain ⟨o', ho', hn, hp⟩ := strict_noVal (f := f) hall
    rw [ho] at ho'
    cases ho'
    exact Or.inr ⟨hn, not_all_val hall, hp⟩

/-! ## `unique` and `index` over the one list of a place that is not `Top` -/

section Keys

variable {Φ : Frame} {x l : Expr} {b : Bool} {v : Value} {ts : List Thunk}

theorem valid_none (rs : List Place) : Valid w (fun _ => none) rs := fun _ _ _ h => by cases h

/-- Every run of `unique` or `index` over the one list `v` of its list place: a run of `KeysW`
(a run of `Keys` with a memo of the world is one) with `strict`. -/
theorem keys_inv (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hcut : ¬ w.CutAt Φ l) (hv : v.asList? = some ts)
    {M : Memo} {rs : List Place} {o : Outcome} (hA : Late.AStep w M ⟨Φ, x⟩ rs o) (hV : Valid w M rs) :
    ∃ rk os, Late.KeysW w ts rk os ∧ strict os (keyedOut w.ctx Φ b) = some o ∧ rs = ⟨Φ, l⟩ :: rk := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hA with
    | step hs =>
      cases hs with
      | unique hl hv' hK ho =>
        cases pin_list hpin hV hl
        rw [hv] at hv'
        cases hv'
        exact ⟨_, _, keysW_of_keys hK (valid_tail hV), ho, rfl⟩
      | uniqueNone hl hn => exact (pin_none hpin hV hl hn).elim
    | keys hx' hl hv' hK ho =>
      rcases hx' with ⟨h1, rfl⟩ | ⟨h1, -⟩
      · cases h1
        cases (hpin _).mp hl
        rw [hv] at hv'
        cases hv'
        exact ⟨_, _, hK, ho, rfl⟩
      · cases h1
  · cases hA with
    | step hs =>
      cases hs with
      | index hl hv' hK ho =>
        cases pin_list hpin hV hl
        rw [hv] at hv'
        cases hv'
        exact ⟨_, _, keysW_of_keys hK (valid_tail hV), ho, rfl⟩
      | indexNone hl hn => exact (pin_none hpin hV hl hn).elim
    | keys hx' hl hv' hK ho =>
      rcases hx' with ⟨h1, -⟩ | ⟨h1, rfl⟩
      · cases h1
      · cases h1
        cases (hpin _).mp hl
        rw [hv] at hv'
        cases hv'
        exact ⟨_, _, hK, ho, rfl⟩

/-- A run of `KeysW` with `strict` is a run (`AStep.keys`). -/
theorem keys_run (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hcut : ¬ w.CutAt Φ l) (hv : v.asList? = some ts) {rk : List Place}
    {os : List Outcome} {o : Outcome} (hK : Late.KeysW w ts rk os)
    (ho : strict os (keyedOut w.ctx Φ b) = some o) :
    ∃ M, Late.AStep w M ⟨Φ, x⟩ (⟨Φ, l⟩ :: rk) o ∧ Valid w M (⟨Φ, l⟩ :: rk) :=
  ⟨_, Late.AStep.keys hx ((hpin _).mpr rfl) hv hK ho, valid_set (valid_none rk) ((hpin _).mpr rfl)⟩

/-- **The outcomes of `unique` and `index`** over the one list `v`: those of `KeysW` with `strict`. -/
theorem keys_outcomes (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hcut : ¬ w.CutAt Φ l) (hv : v.asList? = some ts) (o : Outcome) :
    (∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ↔
      ∃ rk os, Late.KeysW w ts rk os ∧ strict os (keyedOut w.ctx Φ b) = some o := by
  constructor
  · rintro ⟨M, rs, hA, hV⟩
    obtain ⟨rk, os, hK, ho, -⟩ := keys_inv hx hpin hcut hv hA hV
    exact ⟨rk, os, hK, ho⟩
  · rintro ⟨rk, os, hK, ho⟩
    obtain ⟨M, hA, hV⟩ := keys_run hx hpin hcut hv hK ho
    exact ⟨M, _, hA, hV⟩

/-- **The places `unique` and `index` read** over the one list `v`: when every element may be keyed
(`run.every`), the list and the places `KeyReadAt` an element (`run.reads`). -/
theorem keys_reads (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hcut : ¬ w.CutAt Φ l) (hv : v.asList? = some ts) (r : Place) :
    (∃ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs ∧ r ∈ rs) ↔
      (∀ t ∈ ts, KeyOK w t) ∧ (r = ⟨Φ, l⟩ ∨ ∃ t ∈ ts, KeyReadAt w t r) := by
  constructor
  · rintro ⟨M, rs, o, hA, hV, hr⟩
    obtain ⟨rk, os, hK, -, rfl⟩ := keys_inv hx hpin hcut hv hA hV
    refine ⟨(keysW_exists ts).mp ⟨_, _, hK⟩, ?_⟩
    rcases List.mem_cons.mp hr with h | h
    · exact Or.inl h
    · exact Or.inr ((keysW_reads ts r).mp ⟨_, _, hK, h⟩).2
  · rintro ⟨hall, h⟩
    obtain ⟨rk, os, hK, hm⟩ : ∃ rk os, Late.KeysW w ts rk os ∧ r ∈ (⟨Φ, l⟩ :: rk : List Place) := by
      rcases h with h | h
      · obtain ⟨rk, os, hK⟩ := (keysW_exists ts).mpr hall
        exact ⟨rk, os, hK, h ▸ List.mem_cons_self⟩
      · obtain ⟨rk, os, hK, hm⟩ := (keysW_reads ts r).mpr ⟨hall, h⟩
        exact ⟨rk, os, hK, List.mem_cons_of_mem _ hm⟩
    obtain ⟨o, ho⟩ := keysW_strict_some (Φ := Φ) (b := b) hK
    obtain ⟨M, hA, hV⟩ := keys_run hx hpin hcut hv hK ho
    exact ⟨M, _, o, hA, hV, hm⟩

/-- **A `present` source** (`run.any_top`): exactly when every element may be keyed and a place
`KeyReadAt` an element may have one. -/
theorem keys_present (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hcut : ¬ w.CutAt Φ l) (hv : v.asList? = some ts) :
    (∃ o, (∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ∧ o.HasPresent) ↔
      (∀ t ∈ ts, KeyOK w t) ∧ ∃ t ∈ ts, ∃ r, KeyReadAt w t r ∧ Late.MayBePresent w r := by
  have hP := keysW_noValue_iff (w := w) Outcome.HasPresent (fun y hy => present_noValue hy) ts
  constructor
  · rintro ⟨o, hrun, hp⟩
    obtain ⟨rk, os, hK, ho⟩ := (keys_outcomes hx hpin hcut hv o).mp hrun
    rcases strict_split ho with ⟨vs, -, hf⟩ | ⟨-, -, hpres⟩
    · exact absurd hp (keyedOut_notPresent hf)
    · obtain ⟨y, hy, hyp⟩ := hpres.mp hp
      exact hP.mp ⟨rk, os, hK, y, hy, hyp⟩
  · intro h
    obtain ⟨rk, os, hK, y, hy, hyp⟩ := hP.mpr h
    obtain ⟨o, ho, hop⟩ := strict_present hy hyp (keyedOut w.ctx Φ b)
    exact ⟨o, (keys_outcomes hx hpin hcut hv o).mpr ⟨rk, os, hK, ho⟩, hop⟩

/-- **Violations** (`run.any_violation`, and the violations `keyedOut` gives): exactly when every
element may be keyed and a place `KeyReadAt` an element may be a violation, or the rows of a row per
element give one. -/
theorem keys_noValue (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hcut : ¬ w.CutAt Φ l) (hv : v.asList? = some ts) :
    (∃ o, (∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ∧ o.NoValue) ↔
      ((∀ t ∈ ts, KeyOK w t) ∧ ∃ t ∈ ts, ∃ r, KeyReadAt w t r ∧ ∃ y, Late.MayOut w r y ∧ y.NoValue) ∨
      ∃ rows o, List.Forall₂ (KeyRow w) ts rows ∧
        keyedOut w.ctx Φ b (FKeyed.flat rows) = some o ∧ o.NoValue := by
  have hP := keysW_noValue_iff (w := w) Outcome.NoValue (fun y hy => hy) ts
  constructor
  · rintro ⟨o, hrun, hn⟩
    obtain ⟨rk, os, hK, ho⟩ := (keys_outcomes hx hpin hcut hv o).mp hrun
    rcases strict_split ho with ⟨vs, rfl, hf⟩ | ⟨-, ⟨y, hy, hyn⟩, -⟩
    · obtain ⟨rows, hrows, rfl⟩ := keysW_vals hK vs rfl
      exact Or.inr ⟨rows, o, hrows, hf, hn⟩
    · exact Or.inl (hP.mp ⟨rk, os, hK, y, hy, hyn⟩)
  · rintro (h | ⟨rows, o, hrows, hf, hn⟩)
    · obtain ⟨rk, os, hK, y, hy, hyn⟩ := hP.mpr h
      have hall : ¬ os.all Outcome.IsVal = true := by
        intro hall
        have := List.all_eq_true.mp hall y hy
        cases y with
        | val u => exact hyn u rfl
        | violation => simp [Outcome.IsVal] at this
      obtain ⟨o, ho, hn, -⟩ := strict_noVal (f := keyedOut w.ctx Φ b) hall
      exact ⟨o, (keys_outcomes hx hpin hcut hv o).mpr ⟨rk, os, hK, ho⟩, hn⟩
    · obtain ⟨rk, hK⟩ := keysW_of_rows hrows
      refine ⟨o, (keys_outcomes hx hpin hcut hv o).mpr ⟨rk, _, hK, ?_⟩, hn⟩
      rw [(strictLike_strict [] _).vals]
      exact hf

/-- **The values** (`keyed_values`): those of `keyedOut` over the flat rows of a row per element. -/
theorem keys_values (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hcut : ¬ w.CutAt Φ l) (hv : v.asList? = some ts) (u : Value) :
    (∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs (.val u) ∧ Valid w M rs) ↔
      ∃ rows, List.Forall₂ (KeyRow w) ts rows ∧
        keyedOut w.ctx Φ b (FKeyed.flat rows) = some (.val u) := by
  rw [keys_outcomes hx hpin hcut hv]
  constructor
  · rintro ⟨rk, os, hK, ho⟩
    rcases strict_split ho with ⟨vs, rfl, hf⟩ | ⟨hn, -, -⟩
    · obtain ⟨rows, hrows, rfl⟩ := keysW_vals hK vs rfl
      exact ⟨rows, hrows, hf⟩
    · exact absurd rfl (hn u)
  · rintro ⟨rows, hrows, hf⟩
    obtain ⟨rk, hK⟩ := keysW_of_rows hrows
    refine ⟨rk, _, hK, ?_⟩
    rw [(strictLike_strict [] _).vals]
    exact hf

end Keys

/-! ## `unique` and `index` of a `Top` list -/

/-- **`unique` and `index` of a list place that may have a `present` source** (`keyed` over a `Top`
list): a run reads the list alone and passes the `present` source on; every run is at a place that
may have one, reads `KeyRead` of the list, and `unique` gives rigid values (`FamilyUnobserved.keys`;
a place read that may have a `present` source makes the place `Top`: `keysRead`). -/
theorem keys_top {A : Annotations} (F : FamilyUnobserved w A) {Φ : Frame} {x l : Expr}
    (hx : x = .unique l ∨ x = .index l) (hm : Late.MayBePresent w ⟨Φ, l⟩) :
    (∃ M o, Late.AStep w M ⟨Φ, x⟩ [⟨Φ, l⟩] o ∧ Valid w M [⟨Φ, l⟩] ∧ o.HasPresent ∧
      Late.MayOut w ⟨Φ, l⟩ o) ∧
    ∀ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o → Valid w M rs →
      Late.MayBePresent w ⟨Φ, x⟩ ∧ (∀ r ∈ rs, KeyRead w ⟨Φ, l⟩ r) ∧
        (x = .unique l → ∀ v, o = .val v → v.Rigid) := by
  refine ⟨?_, F.keys Φ x l hx hm⟩
  obtain ⟨p, hp, hpp⟩ := hm
  have hlx : listOf? x = some l := by rcases hx with rfl | rfl <;> rfl
  refine ⟨setM (fun _ => none) ⟨Φ, l⟩ p, p, ?_, valid_set (valid_nil _) hp, hpp, hp⟩
  refine Late.AStep.step (step_none hlx (setM_at _ _ _) (present_noValue hpp)) (listOp_notElement hlx)
    ?_ (short_none hlx (present_noValue hpp))
  intro l' b' hb
  rcases hx with rfl | rfl <;> simp [Expr.bodyOp?] at hb

/-! ## The rep forms of `unique` and `index` -/

section KeysRep

/-- The places whose sets `keyed` looks up for the element `t`: its place, and the key places of
every instance it may be (`element_keys`, `choice_of`). -/
def KeyLook (w : Late.World) (t : Thunk) (r : Place) : Prop :=
  r ∈ t.reads ∨ ∃ j ps, Late.ForceOut w t (.val (.inst j)) ∧ keyPlaces w.ctx.prog j = some ps ∧ r ∈ ps

/-- The sets of a table of records. -/
abbrev repOf (A : Place → ARec) : Place → ARep := fun r => (A r).rep

variable {A : Place → ARec}

theorem forceOut_ready_iff {u : Value} {o : Outcome} : Late.ForceOut w (.ready u) o ↔ o = .val u :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .ready⟩

theorem forceOut_pending_iff {e : Expr} {Ψ : Frame} {o : Outcome} :
    Late.ForceOut w (.pending e Ψ) o ↔ Late.MayOut w ⟨Ψ, e⟩ o :=
  ⟨fun h => by cases h with | pending h => exact h, .pending⟩

theorem forceOut_noValue_iff (t : Thunk) :
    (∃ o, Late.ForceOut w t o ∧ o.NoValue) ↔ ∃ r ∈ t.reads, ∃ y, Late.MayOut w r y ∧ y.NoValue := by
  cases t with
  | ready u =>
    simp only [forceOut_ready_iff, Thunk.reads, List.not_mem_nil, false_and, exists_false,
      iff_false, not_exists, not_and]
    rintro o rfl hn
    exact hn u rfl
  | pending e Ψ => simp [forceOut_pending_iff, Thunk.reads]

theorem rep_isTop {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) :
    a.rep.isTop = true ↔ Late.MayBePresent w ρ := by
  rw [← h.top]
  rcases hr : a.rep with p | r | ⟨f, p⟩ <;> simp [ARep.isTop]

/-- **`values_of`** gives the values of a place whose set is not `Top`. -/
theorem rep_values {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) (hnt : a.rep.isTop = false)
    (u : Value) : u ∈ a.rep.values ↔ Late.MayOut w ρ (.val u) := by
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · rw [hr] at hnt
    cases hnt
  · simp only [ARep.values, List.mem_singleton]
    rw [(h.single r hr).2]
    constructor
    · rintro rfl
      rfl
    · intro h'
      cases h'
      rfl
  · have hpar : a.rep.parts = p := by rw [hr]; rfl
    simp only [ARep.values, List.mem_append, List.mem_map]
    constructor
    · rintro ((hl | ⟨j, hj, rfl⟩) | ho)
      · have hll := h.listsLike u (by rw [hpar]; exact hl)
        exact (h.lists u hll).mpr (by rw [hr]; exact hl)
      · exact (h.insts j).mpr (by rw [hpar]; exact hj)
      · have hk := h.otherKind u (by rw [hpar]; exact ho)
        exact (h.other u hk.1 hk.2.1 hk.2.2).mpr (by rw [hpar]; exact ho)
    · intro ho
      have hv : ¬ u.Rigid := fun hv => (h.plain f p hr).1 u hv ho
      rcases rep_value_part h hv ho with ⟨-, hl⟩ | ⟨j, rfl, hj⟩ | ho'
      · rw [hr] at hl
        exact Or.inl (Or.inl hl)
      · rw [hpar] at hj
        exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
      · rw [hpar] at ho'
        exact Or.inr ho'

theorem values_notTop {r : ARep} {u : Value} (h : u ∈ r.values) : r.isTop = false := by
  cases r with
  | top => simp [ARep.values] at h
  | _ => rfl

/-- **`has_values`**: the place is not `Top` and may be a value. -/
theorem rep_hasValues {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) :
    a.rep.hasValues = true ↔ a.rep.isTop = false ∧ ∃ u, Late.MayOut w ρ (.val u) := by
  rcases hr : a.rep with p | r | ⟨f, p⟩
  · simp [ARep.hasValues, ARep.isTop]
  · simp only [ARep.hasValues, ARep.isTop, true_and, true_iff]
    exact ⟨r, ((h.single r hr).2 _).mpr rfl⟩
  · simp only [ARep.hasValues, ARep.isTop, true_and, Bool.not_eq_true']
    constructor
    · intro hp
      obtain ⟨u, ho, -⟩ := rep_plain_parts h hr hp
      exact ⟨u, ho⟩
    · rintro ⟨u, ho⟩
      exact rep_plain_value h hr ho

section Elem

variable {t : Thunk} (hRt : ∀ r, KeyLook w t r → Late.ARec.Rep w r (A r))
include hRt

theorem elemInsts_iff (j : Instance) :
    j ∈ elemInsts (repOf A) t ↔ Late.ForceOut w t (.val (.inst j)) := by
  cases t with
  | ready u =>
    rw [forceOut_ready_iff]
    cases u <;> simp [elemInsts]
  | pending e Ψ =>
    rw [forceOut_pending_iff]
    exact ((hRt _ (Or.inl (List.mem_singleton_self _))).insts j).symm

theorem elemViolation_iff :
    elemViolation (repOf A) t = true ↔ ∃ o, Late.ForceOut w t o ∧ o.NoValue := by
  cases t with
  | ready u =>
    simp only [elemViolation, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro o ho hn
    rw [forceOut_ready_iff] at ho
    exact hn u ho
  | pending e Ψ =>
    simp only [elemViolation, forceOut_pending_iff]
    exact rep_mayViolation (hRt _ (Or.inl (List.mem_singleton_self _)))

theorem elemTop_iff : elemTop (repOf A) t = true ↔ ∃ r ∈ t.reads, Late.MayBePresent w r := by
  cases t with
  | ready u => simp [elemTop, Thunk.reads]
  | pending e Ψ =>
    simp only [elemTop, Thunk.reads, List.mem_singleton, exists_eq_left]
    exact rep_isTop (hRt _ (Or.inl (List.mem_singleton_self _)))

theorem keyChoice_iff {j : Instance} (hj : Late.ForceOut w t (.val (.inst j))) (k : List ARep → Bool) :
    keyChoice w.ctx.prog (repOf A) j k = true ↔ ∃ ps, keyPlaces w.ctx.prog j = some ps ∧
      (∀ p ∈ ps, ∃ x, Late.MayOut w p x) ∧ k (ps.map (repOf A)) = true := by
  unfold keyChoice
  split
  · next ps hk =>
    have hall : (∀ p ∈ ps, (!(repOf A p).isEmptyB) = true) ↔ ∀ p ∈ ps, ∃ x, Late.MayOut w p x := by
      refine forall₂_congr fun p hp => ?_
      have := rep_isEmpty (hRt p (Or.inr ⟨j, ps, hj, hk, hp⟩))
      cases hb : (repOf A p).isEmptyB <;> simp_all
    rw [Bool.and_eq_true, List.all_eq_true, hall]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨ps, hk, h1, h2⟩
    · rintro ⟨ps', hps', h1, h2⟩
      rw [hk] at hps'
      cases hps'
      exact ⟨h1, h2⟩
  · next hk =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro ps hps
    rw [hk] at hps
    cases hps

end Elem

theorem any_isTop {ps : List Place} (hR : ∀ p ∈ ps, Late.ARec.Rep w p (A p)) :
    (ps.map (repOf A)).any ARep.isTop = true ↔ ∃ p ∈ ps, Late.MayBePresent w p := by
  simp only [List.any_map, List.any_eq_true, Function.comp_apply]
  exact exists_congr fun p => and_congr_right fun hp => rep_isTop (hR p hp)

theorem any_mayViolation {ps : List Place} (hR : ∀ p ∈ ps, Late.ARec.Rep w p (A p)) :
    (ps.map (repOf A)).any ARep.mayViolation = true ↔
      ∃ p ∈ ps, ∃ y, Late.MayOut w p y ∧ y.NoValue := by
  simp only [List.any_map, List.any_eq_true, Function.comp_apply]
  exact exists_congr fun p => and_congr_right fun hp => rep_mayViolation (hR p hp)

theorem f2_imp_mem {α β : Type} {R S : α → β → Prop} : ∀ {l : List α} {u : List β},
    List.Forall₂ R l u → (∀ a ∈ l, ∀ b, R a b → S a b) → List.Forall₂ S l u
  | _, _, .nil, _ => .nil
  | _, _, .cons h hr, hS =>
    .cons (hS _ List.mem_cons_self _ h) (f2_imp_mem hr fun a ha => hS a (List.mem_cons_of_mem _ ha))

variable {ts : List Thunk} (hR : ∀ t ∈ ts, ∀ r, KeyLook w t r → Late.ARec.Rep w r (A r))
include hR

/-- **`run.every`**: every element may be keyed. -/
theorem keysEvery_iff : keysEvery w.ctx.prog (repOf A) ts = true ↔ ∀ t ∈ ts, KeyOK w t := by
  unfold keysEvery
  rw [List.all_eq_true]
  refine forall₂_congr fun t ht => ?_
  have hRt := hR t ht
  rw [Bool.or_eq_true, elemViolation_iff hRt, List.any_eq_true]
  unfold KeyOK
  apply or_congr_right
  constructor
  · rintro ⟨j, hj, hc⟩
    have hf := (elemInsts_iff hRt j).mp hj
    obtain ⟨ps, hp, hall, -⟩ := (keyChoice_iff hRt hf _).mp hc
    exact ⟨j, ps, hf, hp, hall⟩
  · rintro ⟨j, ps, hf, hp, hall⟩
    exact ⟨j, (elemInsts_iff hRt j).mpr hf, (keyChoice_iff hRt hf _).mpr ⟨ps, hp, hall, rfl⟩⟩

/-- **`run.any_top`**: a place `KeyReadAt` an element may have a `present` source. -/
theorem keysAnyTop_iff : keysAnyTop w.ctx.prog (repOf A) ts = true ↔
    ∃ t ∈ ts, ∃ r, KeyReadAt w t r ∧ Late.MayBePresent w r := by
  unfold keysAnyTop
  rw [List.any_eq_true]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  have hRt := hR t ht
  rw [Bool.or_eq_true, elemTop_iff hRt, List.any_eq_true]
  constructor
  · rintro (⟨r, hr, hm⟩ | ⟨j, hj, hc⟩)
    · exact ⟨r, Or.inl hr, hm⟩
    · have hf := (elemInsts_iff hRt j).mp hj
      obtain ⟨ps, hp, hall, hk⟩ := (keyChoice_iff hRt hf _).mp hc
      obtain ⟨p, hp', hm⟩ := (any_isTop (fun p hp' => hRt p (Or.inr ⟨j, ps, hf, hp, hp'⟩))).mp hk
      exact ⟨p, Or.inr ⟨j, ps, hf, hp, hall, hp'⟩, hm⟩
  · rintro ⟨r, hr | ⟨j, ps, hf, hp, hall, hr⟩, hm⟩
    · exact Or.inl ⟨r, hr, hm⟩
    · refine Or.inr ⟨j, (elemInsts_iff hRt j).mpr hf, (keyChoice_iff hRt hf _).mpr ⟨ps, hp, hall, ?_⟩⟩
      exact (any_isTop (fun p hp' => hRt p (Or.inr ⟨j, ps, hf, hp, hp'⟩))).mpr ⟨r, hr, hm⟩

/-- **`run.any_violation`**: a place `KeyReadAt` an element may be a violation. -/
theorem keysAnyViolation_iff : keysAnyViolation w.ctx.prog (repOf A) ts = true ↔
    ∃ t ∈ ts, ∃ r, KeyReadAt w t r ∧ ∃ y, Late.MayOut w r y ∧ y.NoValue := by
  unfold keysAnyViolation
  rw [List.any_eq_true]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  have hRt := hR t ht
  rw [Bool.or_eq_true, elemViolation_iff hRt, forceOut_noValue_iff, List.any_eq_true]
  constructor
  · rintro (⟨r, hr, hm⟩ | ⟨j, hj, hc⟩)
    · exact ⟨r, Or.inl hr, hm⟩
    · have hf := (elemInsts_iff hRt j).mp hj
      obtain ⟨ps, hp, hall, hk⟩ := (keyChoice_iff hRt hf _).mp hc
      obtain ⟨p, hp', hm⟩ :=
        (any_mayViolation (fun p hp' => hRt p (Or.inr ⟨j, ps, hf, hp, hp'⟩))).mp hk
      exact ⟨p, Or.inr ⟨j, ps, hf, hp, hall, hp'⟩, hm⟩
  · rintro ⟨r, hr | ⟨j, ps, hf, hp, hall, hr⟩, hm⟩
    · exact Or.inl ⟨r, hr, hm⟩
    · refine Or.inr ⟨j, (elemInsts_iff hRt j).mpr hf, (keyChoice_iff hRt hf _).mpr ⟨ps, hp, hall, ?_⟩⟩
      exact (any_mayViolation (fun p hp' => hRt p (Or.inr ⟨j, ps, hf, hp, hp'⟩))).mpr ⟨r, hr, hm⟩

/-- **A row by the sets** (`spans`, `values_of`): with no `Top` place read, a row of an element is an
instance of its set and a value of the set of each key place. -/
theorem keyRow_rep (htop : keysAnyTop w.ctx.prog (repOf A) ts = false) {t : Thunk} (ht : t ∈ ts)
    (r : Instance × List Value) :
    KeyRow w t r ↔ r.1 ∈ elemInsts (repOf A) t ∧ ∃ ps, keyPlaces w.ctx.prog r.1 = some ps ∧
      List.Forall₂ (fun p u => u ∈ (repOf A p).values) ps r.2 := by
  have hRt := hR t ht
  constructor
  · rintro ⟨hf, ps, hp, hF⟩
    refine ⟨(elemInsts_iff hRt _).mpr hf, ps, hp, f2_imp_mem hF fun p hp' u hu => ?_⟩
    have hRp := hRt p (Or.inr ⟨_, ps, hf, hp, hp'⟩)
    have hnt : (A p).rep.isTop = false := by
      cases hb : (A p).rep.isTop
      · rfl
      · have hall : ∀ q ∈ ps, ∃ x, Late.MayOut w q x := fun q hq => by
          obtain ⟨u', hu'⟩ := f2_left hF q hq
          exact ⟨_, hu'⟩
        have := (keysAnyTop_iff hR).mpr
          ⟨t, ht, p, Or.inr ⟨_, ps, hf, hp, hall, hp'⟩, (rep_isTop hRp).mp hb⟩
        rw [htop] at this
        cases this
    exact (rep_values hRp hnt u).mpr hu
  · rintro ⟨hj, ps, hp, hF⟩
    have hf := (elemInsts_iff hRt _).mp hj
    refine ⟨hf, ps, hp, f2_imp_mem hF fun p hp' u hu => ?_⟩
    exact (rep_values (hRt p (Or.inr ⟨_, ps, hf, hp, hp'⟩)) (values_notTop hu) u).mp hu

end KeysRep

/-- **`unique` and `index` by the sets** (`keyed`, `keys_of_list` of `astep/lists.rs`), over the one
list `v` of the list place, with exact records for the places the Rust looks up: a run exactly when
`run.every`; a `present` source exactly when also `run.any_top`; and when not `run.any_top`, a
violation read exactly when `run.any_violation`, and the outcomes of `keyedOut` over the rows that
`keyed_values` enumerates (an instance of each element's set, a value of each key place's
`values_of`). -/
theorem keys_rep {Φ : Frame} {x l : Expr} {b : Bool} {v : Value} {ts : List Thunk}
    {A : Place → ARec} (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v)
    (hcut : ¬ w.CutAt Φ l) (hv : v.asList? = some ts)
    (hR : ∀ t ∈ ts, ∀ r, KeyLook w t r → Late.ARec.Rep w r (A r)) :
    ((∃ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ↔
      keysEvery w.ctx.prog (repOf A) ts = true) ∧
    ((∃ o, (∃ M rs, Late.AStep w M ⟨Φ, x⟩ rs o ∧ Valid w M rs) ∧ o.HasPresent) ↔
      keysEvery w.ctx.prog (repOf A) ts = true ∧ keysAnyTop w.ctx.prog (repOf A) ts = true) ∧
    (keysAnyTop w.ctx.prog (repOf A) ts = false →
      ((∃ rk os, Late.KeysW w ts rk os ∧ ∃ y ∈ os, y.NoValue) ↔
        keysEvery w.ctx.prog (repOf A) ts = true ∧
          keysAnyViolation w.ctx.prog (repOf A) ts = true) ∧
      ∀ o, (∃ rows, List.Forall₂ (KeyRow w) ts rows ∧ keyedOut w.ctx Φ b (FKeyed.flat rows) = some o) ↔
        ∃ rows, List.Forall₂ (fun t (r : Instance × List Value) =>
            r.1 ∈ elemInsts (repOf A) t ∧ ∃ ps, keyPlaces w.ctx.prog r.1 = some ps ∧
              List.Forall₂ (fun p u => u ∈ (repOf A p).values) ps r.2) ts rows ∧
          keyedOut w.ctx Φ b (FKeyed.flat rows) = some o) := by
  refine ⟨?_, ?_, fun htop => ⟨?_, fun o => ?_⟩⟩
  · rw [keysEvery_iff hR, ← keysW_exists]
    constructor
    · rintro ⟨M, rs, o, hA, hV⟩
      obtain ⟨rk, os, hK, -⟩ := keys_inv hx hpin hcut hv hA hV
      exact ⟨rk, os, hK⟩
    · rintro ⟨rk, os, hK⟩
      obtain ⟨o, ho⟩ := keysW_strict_some (Φ := Φ) (b := b) hK
      obtain ⟨M, hA, hV⟩ := keys_run hx hpin hcut hv hK ho
      exact ⟨M, _, o, hA, hV⟩
  · rw [keys_present hx hpin hcut hv, keysEvery_iff hR, keysAnyTop_iff hR]
  · rw [keysW_noValue_iff Outcome.NoValue (fun y hy => hy), keysEvery_iff hR,
      keysAnyViolation_iff hR]
  · constructor
    · rintro ⟨rows, hrows, ho⟩
      exact ⟨rows, f2_imp_mem hrows fun t ht r h => (keyRow_rep hR htop ht r).mp h, ho⟩
    · rintro ⟨rows, hrows, ho⟩
      exact ⟨rows, f2_imp_mem hrows fun t ht r h => (keyRow_rep hR htop ht r).mpr h, ho⟩

/-! ## `find` by the sets -/

section FindRep

theorem findCompletes_prefix : ∀ (rs : List ARep) (fs : List Bool), rs.length = fs.length →
    findCompletes (findPrefix rs) (findForced (findPrefix rs) fs) = findCompletes rs fs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | r :: rs, f :: fs, h => by
    have ih := findCompletes_prefix rs fs (by simpa using h)
    cases hb : r.mayBool false
    · simp [findPrefix, findForced, findCompletes, hb]
    · simp only [findPrefix, hb, ↓reduceIte, findForced, findCompletes, ih]
      cases r.mayBool true <;> simp

theorem findReads_prefix : ∀ (rs : List ARep) (fs : List Bool), rs.length = fs.length →
    findReads (findPrefix rs) (findForced (findPrefix rs) fs) = findReads rs fs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | r :: rs, f :: fs, h => by
    have ih := findReads_prefix rs fs (by simpa using h)
    have hc := findCompletes_prefix (r :: rs) (f :: fs) h
    simp only [findPrefix] at hc
    cases hb : r.mayBool false
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc
      simp only [findPrefix, hb, Bool.false_eq_true, ↓reduceIte, findForced] at hc ⊢
      unfold findReads
      rw [hc]
      simp [hb]
    · simp only [hb, ↓reduceIte] at hc
      simp only [findPrefix, hb, ↓reduceIte, findForced] at hc ⊢
      unfold findReads
      simp [hc, ih, hb]

theorem foundAt_prefix : ∀ (rs : List ARep) (fs : List Bool), rs.length = fs.length → ∀ k,
    foundAt (findPrefix rs) (findForced (findPrefix rs) fs) k = foundAt rs fs k
  | [], [], _, k => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | r :: rs, f :: fs, h, 0 => by
    simp only [findPrefix, findForced, foundAt_zero]
    cases r.mayBool true <;> simp
  | r :: rs, f :: fs, h, k + 1 => by
    simp only [findPrefix, findForced, foundAt_succ]
    cases hb : r.mayBool false
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      exact foundAt_prefix rs fs (by simpa using h) k

theorem findPrefix_length_le : ∀ rs : List ARep, (findPrefix rs).length ≤ rs.length
  | [] => le_refl _
  | r :: rs => by
    have := findPrefix_length_le rs
    simp only [findPrefix, List.length_cons]
    split
    · simpa using Nat.succ_le_succ this
    · simp

theorem findReads_le : ∀ (rs : List ARep) (fs : List Bool), findReads rs fs ≤ rs.length
  | [], _ => by simp [findReads]
  | _ :: _, [] => by simp [findReads]
  | r :: rs, f :: fs => by
    have := findReads_le rs fs
    simp only [findReads, List.length_cons]
    split
    · split <;> omega
    · omega

theorem findPrefix_all : ∀ rs : List ARep, rs.all (ARep.mayBool false) = true → findPrefix rs = rs
  | [] => fun _ => rfl
  | r :: rs => fun h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [findPrefix, h.1, findPrefix_all rs h.2]

theorem findCompletes_all : ∀ (rs : List ARep) (fs : List Bool),
    rs.all (ARep.mayBool false) = true → findCompletes rs fs = true
  | [], _, _ => by simp [findCompletes]
  | _ :: _, [], _ => by simp [findCompletes]
  | r :: rs, f :: fs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [findCompletes, h.1, findCompletes_all rs fs h.2]

theorem findReads_all : ∀ (rs : List ARep) (fs : List Bool), rs.length ≤ fs.length →
    rs.all (ARep.mayBool false) = true → findReads rs fs = rs.length
  | [], _, _, _ => by simp [findReads]
  | _ :: _, [], h, _ => by simp at h
  | r :: rs, f :: fs, hl, h => by
    have hc := findCompletes_all (r :: rs) (f :: fs) h
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [findReads, hc, ↓reduceIte, h.1, List.length_cons,
      findReads_all rs fs (by simpa using hl) h.2]
    omega

theorem findForced_length : ∀ (rs : List ARep) (fs : List Bool), rs.length = fs.length →
    (findForced rs fs).length = rs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | r :: rs, f :: fs, h => by
    simp [findForced, findForced_length rs fs (by simpa using h)]

/-- A prefix as long as the list is the list, and every condition but the last may be `false`. -/
theorem findPrefix_full : ∀ rs : List ARep, (findPrefix rs).length = rs.length →
    findPrefix rs = rs ∧ ∀ (i : Nat) r, i + 1 < rs.length → rs[i]? = some r → r.mayBool false = true
  | [] => fun _ => ⟨rfl, fun i r hi => by simp at hi⟩
  | r :: rs => fun h => by
    cases hb : r.mayBool false
    · simp only [findPrefix, hb, Bool.false_eq_true, ↓reduceIte, List.length_cons,
        List.length_nil] at h
      have hrs : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hrs
      exact ⟨by simp [findPrefix], fun i r' hi => by simp at hi⟩
    · simp only [findPrefix, hb, ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff] at h
      obtain ⟨he, hall⟩ := findPrefix_full rs h
      refine ⟨by simp [findPrefix, hb, he], fun i r' hi hr' => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr'
        subst hr'
        exact hb
      | succ i => exact hall i r' (by simpa using hi) (by simpa using hr')

/-- **`none_matches`** of `astep/lists.rs` holds exactly when every condition may be `false`. -/
theorem noneMatches_iff (rs : List ARep) (fs : List Bool) (hl : rs.length = fs.length) :
    noneMatches rs fs = true ↔ rs.all (ARep.mayBool false) = true := by
  unfold noneMatches
  rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hm, hlast⟩
    have h1 := findReads_le (findPrefix rs) (findForced (findPrefix rs) fs)
    have h2 := findPrefix_length_le rs
    obtain ⟨he, hall⟩ := findPrefix_full rs (by omega)
    rw [List.all_eq_true]
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    by_cases hi1 : i + 1 < rs.length
    · exact hall i r hi1 hi
    · have hie : i = rs.length - 1 := by omega
      rcases hlast with h0 | hlast
      · omega
      · rw [he, ← hie, hi] at hlast
        exact hlast
  · intro hall
    have he := findPrefix_all rs hall
    rw [he, findReads_all rs _ (by rw [findForced_length rs fs hl]) hall]
    refine ⟨rfl, ?_⟩
    rcases Nat.eq_zero_or_pos rs.length with h0 | hpos
    · exact Or.inl h0
    · right
      have hlt : rs.length - 1 < rs.length := by omega
      rw [List.getElem?_eq_getElem hlt]
      exact List.all_eq_true.mp hall _ (List.getElem_mem hlt)

theorem findCompletes_viol : ∀ (rs : List ARep) (fs : List Bool) (j : Nat) (r : ARep),
    rs.length = fs.length → rs[j]? = some r → r.mayViolation = true →
    (rs.take j).all (ARep.mayBool false) = true → findCompletes rs fs = true
  | [], _, j, r, _, hr, _, _ => by simp at hr
  | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | r :: rs, f :: fs, 0, r', _, hr, hv, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    simp [findCompletes, hv]
  | r :: rs, f :: fs, j + 1, r', hl, hr, hv, ht => by
    simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true] at ht
    have := findCompletes_viol rs fs j r' (by simpa using hl) (by simpa using hr) hv ht.2
    simp [findCompletes, ht.1, this]

/-- A condition that may be a violation is read (below `findReads`) exactly when every earlier
condition may be `false`. -/
theorem lt_findReads_viol : ∀ (rs : List ARep) (fs : List Bool) (j : Nat) (r : ARep),
    rs.length = fs.length → rs[j]? = some r → r.mayViolation = true →
    (j < findReads rs fs ↔ (rs.take j).all (ARep.mayBool false) = true)
  | [], _, j, r, _, hr, _ => by simp at hr
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | r :: rs, f :: fs, 0, r', hl, hr, hv => by
    have hc := findCompletes_viol (r :: rs) (f :: fs) 0 r' hl hr hv (by simp)
    simp only [findReads, hc, ↓reduceIte, List.take_zero, List.all_nil, iff_true]
    omega
  | r :: rs, f :: fs, j + 1, r', hl, hr, hv => by
    have hl' : rs.length = fs.length := by simpa using hl
    have hr' : rs[j]? = some r' := by simpa using hr
    have ih := lt_findReads_viol rs fs j r' hl' hr' hv
    simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true]
    cases hb : r.mayBool false
    · simp only [Bool.false_eq_true, false_and, iff_false, not_lt]
      unfold findReads
      split <;> simp [hb]
    · simp only [true_and]
      rw [← ih]
      constructor
      · intro h
        unfold findReads at h
        rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at h
        split at h <;> omega
      · intro h
        have hc : findCompletes (r :: rs) (f :: fs) = true := by
          have := findCompletes_viol rs fs j r' hl' hr' hv (by
            exact (ih.mp h))
          simp [findCompletes, hb, this]
        unfold findReads
        simp only [hc, ↓reduceIte, hb]
        omega

section Find

variable {Φ : Frame} {l cond : Expr} {v : Value} {ts : List Thunk}

/-- **`Earlier` by the sets**: every condition before `j` may be `false`, as `foundAt` has it. -/
theorem earlier_rep {op : Expr} :
    ∀ (k : Nat) (ts : List Thunk) {ars : List ARec},
    List.Forall₂ (Late.ARec.Rep w) (condPlaces op Φ cond k ts) ars → ∀ j,
    (Earlier w op Φ cond k ts j ↔ ((ars.map (·.rep)).take j).all (ARep.mayBool false) = true)
  | k, [], ars, hr, j => by
    rw [List.forall₂_nil_left_iff.mp hr]
    simp only [List.map_nil, List.take_nil, List.all_nil, iff_true]
    intro j' t' _ ht'
    simp at ht'
  | k, t :: ts, ars, hr, j => by
    obtain ⟨a, ars', ha, hr', rfl⟩ := List.forall₂_cons_left_iff.mp hr
    cases j with
    | zero =>
      simp only [List.take_zero, List.all_nil, iff_true]
      intro j' t' hj'
      omega
    | succ j =>
      rw [List.map_cons, List.take_succ_cons, List.all_cons, Bool.and_eq_true, rep_mayBool ha false,
        ← earlier_rep (k + 1) ts hr' j]
      constructor
      · intro h
        refine ⟨by simpa using h 0 t (by omega) rfl, fun j' t' hj' ht' => ?_⟩
        have := h (j' + 1) t' (by omega) (by simpa using ht')
        rwa [← shift] at this
      · rintro ⟨h0, h⟩
        exact earlier_succ (by simpa using h0) h

/-- **`find` over the one list `v` of its list place, by the sets** (`find` of `astep/lists.rs`):
its outcomes are what forcing an element that `found_at` gives (over the Rust's prefix of
conditions and its `forced` list) gives; a violation of a condition below `find_reads`; and that
nothing matches when `none_matches`. -/
theorem find_outcomes_rep {ars : List ARec} {fs : List Bool}
    (hpin : ∀ o, Late.MayOut w ⟨Φ, l⟩ o ↔ o = .val v) (hv : v.asList? = some ts)
    (hch : ¬ w.Changes ⟨Φ, l⟩)
    (hr : List.Forall₂ (Late.ARec.Rep w) (elementPlaces (.find l cond) Φ ts cond) ars)
    (hf : List.Forall₂ (fun t f => f = true ↔ ∃ o, Late.ForceOut w t o) ts fs) (o : Outcome) :
    (∃ M rs, Late.AStep w M ⟨Φ, .find l cond⟩ rs o ∧ Valid w M rs) ↔
      (∃ j t, foundAt (findPrefix (ars.map (·.rep)))
          (findForced (findPrefix (ars.map (·.rep))) fs) j = true ∧
        ts[j]? = some t ∧ Late.ForceOut w t o) ∨
      (∃ j t, j < findReads (findPrefix (ars.map (·.rep)))
          (findForced (findPrefix (ars.map (·.rep))) fs) ∧ ts[j]? = some t ∧
        Late.MayOut w ⟨Φ.extend (.find l cond) t (j + 1), cond⟩ o ∧ o.NoValue) ∨
      (o = w.ctx.raise Φ (.match_ []) ∧ noneMatches (ars.map (·.rep)) fs = true) := by
  have hlen : (ars.map (·.rep)).length = fs.length := by
    rw [List.length_map, ← hr.length_eq, elementPlaces_eq, condPlaces_length, hf.length_eq]
  have hfa := foundAt_exact hr hf
  have hr1 := hr
  rw [elementPlaces_eq] at hr1
  have hE := earlier_rep (w := w) (op := .find l cond) (Φ := Φ) (cond := cond) 1 ts hr1
  rw [find_outcomes hpin hv hch o, findReads_prefix _ _ hlen, noneMatches_iff _ _ hlen]
  have hfp := foundAt_prefix _ _ hlen
  -- the place of the condition `j` and its rep
  have hrep : ∀ j t, ts[j]? = some t → ∃ a, ars[j]? = some a ∧
      Late.ARec.Rep w ⟨Φ.extend (.find l cond) t (j + 1), cond⟩ a := by
    intro j t ht
    have hjl : j < ars.length := by
      rw [← hr1.length_eq, condPlaces_length]
      exact (List.getElem?_eq_some_iff.mp ht).1
    refine ⟨ars[j], List.getElem?_eq_getElem hjl, ?_⟩
    have hq : (condPlaces (.find l cond) Φ cond 1 ts)[j]? =
        some ⟨Φ.extend (.find l cond) t (j + 1), cond⟩ := by
      rw [condPlaces_get, ht, Nat.add_comm]
      rfl
    exact idx_of_f2 hr1 j _ _ hq (List.getElem?_eq_getElem hjl)
  refine or_congr ?_ (or_congr ?_ ?_)
  · constructor
    · rintro ⟨j, t, ht, he, htr, hfo⟩
      refine ⟨j, t, ?_, ht, hfo⟩
      rw [hfp, hfa]
      exact ⟨t, ht, earlier_one.mp he, htr, o, hfo⟩
    · rintro ⟨j, t, hfd, ht, hfo⟩
      rw [hfp, hfa] at hfd
      obtain ⟨t', ht', he, htr, -⟩ := hfd
      rw [ht] at ht'
      cases ht'
      exact ⟨j, t, ht, earlier_one.mpr he, htr, hfo⟩
  · constructor
    · rintro ⟨j, t, ht, he, ho, hn⟩
      obtain ⟨a, ha, hRa⟩ := hrep j t ht
      have hmv := (rep_mayViolation hRa).mpr ⟨o, ho, hn⟩
      refine ⟨j, t, ?_, ht, ho, hn⟩
      exact (lt_findReads_viol _ _ j a.rep hlen (by simp [ha]) hmv).mpr ((hE j).mp he)
    · rintro ⟨j, t, hj, ht, ho, hn⟩
      obtain ⟨a, ha, hRa⟩ := hrep j t ht
      have hmv := (rep_mayViolation hRa).mpr ⟨o, ho, hn⟩
      exact ⟨j, t, ht, (hE j).mpr
        ((lt_findReads_viol _ _ j a.rep hlen (by simp [ha]) hmv).mp hj), ho, hn⟩
  · refine and_congr_right fun _ => ?_
    have hts : (ars.map (·.rep)).length = ts.length := by
      rw [List.length_map, ← hr1.length_eq, condPlaces_length]
    rw [← List.take_length (l := ars.map (·.rep)), hts, ← hE ts.length]
    constructor
    · intro h j' t' _ ht'
      have := h j' t' ht'
      rwa [Nat.add_comm 1 j']
    · intro h j' t' ht'
      have := h j' t' (List.getElem?_eq_some_iff.mp ht').1 ht'
      rwa [Nat.add_comm 1 j'] at this

end Find

end FindRep

/-! ## `lookup` over a concrete table with a `Top` key place -/

section Lookup

variable {Φ : Frame} {tb : Expr} {ks : List Expr}

theorem opRule_lookup (Φ : Frame) (tb : Expr) (ks : List Expr) (hcut : ¬ w.CutAt Φ tb) :
    OpRule w ⟨Φ, .lookup tb ks⟩ ((⟨Φ, tb⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩)
      (fun os => strict os (lookupOut w.ctx Φ)) := by
  intro M rs o
  constructor
  · intro hA
    cases hA with
    | step h _ _ =>
      cases h with
      | lookup hg ho => exact ⟨rfl, _, hg, ho⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · rintro ⟨rfl, os, hg, ho⟩
    exact Late.AStep.step (Step.lookup hg ho) (not_element_of (fun k h => by cases h))
      (no_bodyOp rfl) (fun x hx h => by cases hx; exact absurd h hcut)

/-- `lookupOut` gives an instance or the violation that no row matches. -/
theorem lookupOut_cases {c : Ctx} {vs : List Value} {o : Outcome} (h : lookupOut c Φ vs = some o) :
    (∃ i, o = .val (.inst i)) ∨ ∃ ks', o = c.raise Φ (.match_ ks') := by
  match vs, h with
  | .keyed rows :: vs', h =>
    simp only [lookupOut, Option.map_eq_some_iff] at h
    obtain ⟨xs, -, h⟩ := h
    split at h
    · exact Or.inl ⟨_, h.symm⟩
    · exact Or.inr ⟨_, h.symm⟩

theorem lookupOut_notPresent (c : Ctx) (vs : List Value) (o : Outcome)
    (h : lookupOut c Φ vs = some o) : ¬ o.HasPresent := by
  rcases lookupOut_cases h with ⟨i, rfl⟩ | ⟨ks', rfl⟩
  · exact val_notPresent _
  · exact raise_notPresent (by intro h; cases h)

/-- **`lookup` of a table that is not `Top` with a `Top` key place** (`lookup` of
`astep/lists.rs`, the case `!table.is_top() && any_top` is false): a run exactly when every key
place has an outcome (`any_empty`); every run reads the table and every key; then a run passes on
the `present` source of the key, so the place is `Top`; and its values are instances, those of the
rows that `lookupRow` keeps (`lookup_exact`, `lookup_rows`). -/
theorem lookup_key_top {rows : List (Instance × List Value)}
    (hpin : ∀ o, Late.MayOut w ⟨Φ, tb⟩ o ↔ o = .val (.keyed rows))
    (hcut : ¬ w.CutAt Φ tb) {κ : Expr} (hκ : κ ∈ ks)
    (htop : Late.MayBePresent w ⟨Φ, κ⟩) :
    ((∃ M rs o, Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs o ∧ Valid w M rs) ↔
      ∀ e ∈ ks, ∃ x, Late.MayOut w ⟨Φ, e⟩ x) ∧
    (∀ M rs o, Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs o →
      rs = (⟨Φ, tb⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩) ∧
    ((∀ e ∈ ks, ∃ x, Late.MayOut w ⟨Φ, e⟩ x) →
      ∃ o, (∃ M rs, Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs o ∧ Valid w M rs) ∧ o.HasPresent) ∧
    (∀ u, (∃ M rs, Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs (.val u) ∧ Valid w M rs) → ∃ i, u = .inst i) := by
  have hR := opRule_lookup (w := w) Φ tb ks hcut
  have hS := strictLike_strict ((⟨Φ, tb⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩) (lookupOut w.ctx Φ)
  have hne : (∀ e ∈ ks, ∃ x, Late.MayOut w ⟨Φ, e⟩ x) →
      ∀ ρ ∈ ((⟨Φ, tb⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩), ∃ x, Late.MayOut w ρ x := by
    intro hk ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact ⟨_, (hpin _).mpr rfl⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hρ
      exact hk e he
  have hpres : (∀ e ∈ ks, ∃ x, Late.MayOut w ⟨Φ, e⟩ x) →
      ∃ o, (∃ M rs, Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs o ∧ Valid w M rs) ∧ o.HasPresent := by
    intro hk
    obtain ⟨o, ho, hp⟩ := fold_top hS (hne hk)
      (List.mem_cons_of_mem _ (List.mem_map_of_mem hκ)) htop
    exact ⟨o, (out_iff hR o).mpr ho, hp⟩
  refine ⟨⟨?_, fun hk => ?_⟩, fun M rs o hA => ((hR M rs o).mp hA).1, hpres, ?_⟩
  · rintro ⟨M, rs, o, hA, hV⟩
    obtain ⟨rfl, os, hg, -⟩ := (hR M rs o).mp hA
    intro e he
    have hm : (⟨Φ, e⟩ : Place) ∈ ((⟨Φ, tb⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩) :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem he)
    obtain ⟨x, hx⟩ := gets_mem_left hg hm
    exact ⟨x, hV _ hm x hx⟩
  · obtain ⟨o, ⟨M, rs, hA, hV⟩, -⟩ := hpres hk
    exact ⟨M, rs, o, hA, hV⟩
  · rintro u ⟨M, rs, hA, -⟩
    obtain ⟨-, os, -, ho⟩ := (hR M rs _).mp hA
    obtain ⟨vs, -, hf⟩ := strict_val_of ho
    rcases lookupOut_cases hf with ⟨i, hi⟩ | ⟨ks', hk⟩
    · cases hi
      exact ⟨i, rfl⟩
    · simp [Ctx.raise] at hk

/-! ### The distinct key places of the Rust -/

/-- The index of the first expression of a list equal to `e` (`while d < distinct.len() &&
distinct[d].expr != ks[i]`). -/
noncomputable def firstIdx (e : Expr) : List Expr → Option Nat
  | [] => none
  | d :: ds => if d = e then some 0 else (firstIdx e ds).map (· + 1)

theorem firstIdx_some {e : Expr} : ∀ {ds : List Expr} {d : Nat}, firstIdx e ds = some d →
    ds[d]? = some e
  | [], _, h => by simp [firstIdx] at h
  | d0 :: ds, d, h => by
    unfold firstIdx at h
    split at h
    · next he =>
      cases h
      simp [he]
    · obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using firstIdx_some hd'

theorem firstIdx_none {e : Expr} : ∀ {ds : List Expr}, firstIdx e ds = none → e ∉ ds
  | [], _ => by simp
  | d0 :: ds, h => by
    unfold firstIdx at h
    split at h
    · cases h
    · next he =>
      simp only [Option.map_eq_none_iff] at h
      simp only [List.mem_cons, not_or]
      exact ⟨fun h' => he h'.symm, firstIdx_none h⟩

/-- One key of `lookup`: its place's index among the distinct ones, a new one if it is new. -/
noncomputable def lookupStep (acc : List Expr × List Nat) (e : Expr) : List Expr × List Nat :=
  match firstIdx e acc.1 with
  | some d => (acc.1, acc.2 ++ [d])
  | none => (acc.1 ++ [e], acc.2 ++ [acc.1.length])

/-- The distinct key expressions of `lookup` (`distinct`) and, per key, the index of its place among
them (`keys`), in the order of the Rust. -/
noncomputable def lookupKeys (ks : List Expr) : List Expr × List Nat := ks.foldl lookupStep ([], [])

/-- What the distinct keys are after a prefix of the keys. -/
def KeysInv (pre : List Expr) (acc : List Expr × List Nat) : Prop :=
  acc.1.Nodup ∧ List.Forall₂ (fun e g => acc.1[g]? = some e) pre acc.2 ∧
    ∀ g < acc.1.length, g ∈ acc.2

theorem f2_append_one {α β : Type} {R : α → β → Prop} {l : List α} {u : List β} {a : α} {b : β}
    (h : List.Forall₂ R l u) (hab : R a b) : List.Forall₂ R (l ++ [a]) (u ++ [b]) :=
  List.rel_append h (.cons hab .nil)

theorem keysInv_step {pre : List Expr} {acc : List Expr × List Nat} (h : KeysInv pre acc)
    (e : Expr) : KeysInv (pre ++ [e]) (lookupStep acc e) := by
  obtain ⟨hnd, hF, hcov⟩ := h
  unfold lookupStep
  split
  · next d hd =>
    exact ⟨hnd, f2_append_one hF (firstIdx_some hd),
      fun g hg => List.mem_append_left _ (hcov g hg)⟩
  · next hd =>
    have hn := firstIdx_none hd
    refine ⟨List.nodup_append.mpr ⟨hnd, List.nodup_singleton e, ?_⟩, ?_, ?_⟩
    · intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb hab
      exact hn ha
    · refine f2_append_one (hF.imp fun e' g h' => ?_) (by simp)
      have hlt := (List.getElem?_eq_some_iff.mp h').1
      rw [List.getElem?_append_left hlt]
      exact h'
    · intro g hg
      simp only [List.length_append, List.length_singleton] at hg
      by_cases hg' : g < acc.1.length
      · exact List.mem_append_left _ (hcov g hg')
      · have : g = acc.1.length := by omega
        subst this
        exact List.mem_append_right _ (List.mem_singleton_self _)

theorem keysInv_foldl : ∀ (ks pre : List Expr) (acc : List Expr × List Nat), KeysInv pre acc →
    KeysInv (pre ++ ks) (ks.foldl lookupStep acc)
  | [], pre, acc, h => by simpa using h
  | e :: ks, pre, acc, h => by
    have := keysInv_foldl ks (pre ++ [e]) (lookupStep acc e) (keysInv_step h e)
    simpa using this

/-- **The distinct key places of the Rust** meet the premises of `lookup_exact`: distinct places,
each key at the index of its place, and every index read by a key. -/
theorem lookupKeys_spec (Φ : Frame) (ks : List Expr) :
    ((lookupKeys ks).1.map fun e => (⟨Φ, e⟩ : Place)).Nodup ∧
    List.Forall₂ (fun e g => ((lookupKeys ks).1.map fun e => (⟨Φ, e⟩ : Place))[g]? =
      some (⟨Φ, e⟩ : Place)) ks (lookupKeys ks).2 ∧
    ∀ g < ((lookupKeys ks).1.map fun e => (⟨Φ, e⟩ : Place)).length, g ∈ (lookupKeys ks).2 := by
  have h := keysInv_foldl ks [] ([], []) ⟨List.nodup_nil, .nil, fun g hg => by simp at hg⟩
  rw [List.nil_append] at h
  obtain ⟨hnd, hF, hcov⟩ := h
  refine ⟨hnd.map (fun a b hab => by cases hab; rfl), hF.imp fun e g h' => ?_, ?_⟩
  · simp [lookupKeys, h']
  · intro g hg
    rw [List.length_map] at hg
    exact hcov g hg

/-- **`lookup` over a pinned table of distinct rows, by the distinct key places of the Rust**:
instance `i` exactly when a row of `i` passes `lookupRow` over the sets of the distinct key places
(`lookup_exact` with `lookupKeys`). -/
theorem lookup_rows {rows : List (Instance × List Value)}
    (hpin : ∀ o, Late.MayOut w ⟨Φ, tb⟩ o ↔ o = .val (.keyed rows))
    (hcut : ¬ w.CutAt Φ tb) (hD : Distinct rows) {A : Place → ARec}
    (hA : ∀ e ∈ (lookupKeys ks).1, Late.ARec.Rep w ⟨Φ, e⟩ (A ⟨Φ, e⟩)) (i : Instance) :
    (∃ M rs, Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs (.val (.inst i)) ∧ Valid w M rs) ↔
      ∃ key, (i, key) ∈ rows ∧
        lookupRow ((lookupKeys ks).1.map fun e => (A ⟨Φ, e⟩).rep) (lookupKeys ks).2 key = true := by
  obtain ⟨hnd, hks, hcov⟩ := lookupKeys_spec Φ ks
  have hr : List.Forall₂ (Late.ARec.Rep w) ((lookupKeys ks).1.map fun e => (⟨Φ, e⟩ : Place))
      (((lookupKeys ks).1.map fun e => (⟨Φ, e⟩ : Place)).map A) := by
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun q hq => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    exact hA e he
  have := lookup_exact hpin hcut hD hnd hr hks hcov i
  rw [this, List.map_map, List.map_map]
  rfl

end Lookup

end AbsStep

end Lemma.Ir
