import Specification.Guarantees

/-! The sources of vetoes and of open keys (`CORE.md` 12, theorems 4 and 7). -/

namespace Lemma.Meaning

namespace Sources

variable {P : Program} {σ : Request}

/-! ## What is passed on by a rule -/

/-- A veto of a demanded read, or keys of demanded reads that are missing data. -/
inductive Passed (rs : List Read) : Reason → Prop
  | one {r x} : x ∈ rs → x.demanded → x.analysis.outcome = .veto r → Passed rs r
  | missing {K} : (∃ x ∈ rs, x.demanded ∧ ∃ K', x.analysis.outcome = .veto (.missing K') ∧ K' ⊆ K) →
      (∀ k ∈ K, ∃ x ∈ rs, x.demanded ∧ ∃ K', x.analysis.outcome = .veto (.missing K') ∧ k ∈ K') →
      Passed rs (.missing K)

theorem Passed.mono {rs rs' : List Read} {r : Reason} (h : Passed rs r) (s : rs ⊆ rs') :
    Passed rs' r := by
  cases h with
  | one m d e => exact .one (s m) d e
  | missing m k =>
    obtain ⟨x, m, d⟩ := m
    refine .missing ⟨x, s m, d⟩ fun y hy => ?_
    obtain ⟨z, m', d'⟩ := k y hy
    exact ⟨z, s m', d'⟩

theorem mk_outcome (o : Outcome) (K A : Set Key) : (mk o K A).outcome = o := by
  cases o <;> rfl

theorem mk_opened (o : Outcome) (K A : Set Key) : (mk o K A).opened = K := by
  cases o <;> rfl

theorem walk_demanded {stops ends : Analysis → Prop} {w : Prop} {ss : List Site} {rs : List Read}
    (h : Walk stops ends w ss rs) : w → ∀ before x after, rs = before ++ x :: after →
      (∀ b ∈ before, ¬ ends b.analysis) → x.demanded := by
  induction h with
  | done => intro _ before x after e; cases before <;> cases e
  | stop _ =>
    intro hw before x after e _
    cases before with
    | nil => cases e; exact hw
    | cons y ys => cases ys <;> cases e
  | go _ _ ih =>
    intro hw before x after e hb
    cases before with
    | nil => cases e; exact hw
    | cons y ys =>
      cases e
      exact ih ⟨hw, hb _ List.mem_cons_self⟩ ys x after rfl
        fun b m => hb b (List.mem_cons_of_mem _ m)

theorem walk_all {stops ends : Analysis → Prop} {ss : List Site} {rs : List Read}
    (h : Walk stops ends True ss rs) (he : ∀ b ∈ rs, ¬ ends b.analysis) {x : Read} (m : x ∈ rs) :
    x.demanded := by
  obtain ⟨before, after, e⟩ := List.append_of_mem m
  exact walk_demanded h trivial before x after e fun b mb => he b (by rw [e]; simp [mb])

theorem walk_length {stops ends : Analysis → Prop} {w : Prop} {ss : List Site} {rs : List Read}
    (h : Walk stops ends w ss rs) : rs.length ≤ ss.length := by
  induction h with
  | done => simp
  | stop _ => simp
  | go _ _ ih => simpa using ih

theorem split_analyses {rs : List Read} {before : List Analysis} {a : Analysis}
    {after : List Analysis} (h : analyses rs = before ++ a :: after) :
    ∃ rs₁ x rs₂, rs = rs₁ ++ x :: rs₂ ∧ x.analysis = a ∧ analyses rs₁ = before := by
  obtain ⟨rs₁, rest, e, h₁, h₂⟩ := List.map_eq_append_iff.mp h
  obtain ⟨x, rs₂, e', h₃, _⟩ := List.map_eq_cons_iff.mp h₂
  exact ⟨rs₁, x, rs₂, by rw [e, e'], h₃, h₁⟩

theorem mem_analyses {rs : List Read} {x : Read} (m : x ∈ rs) : x.analysis ∈ analyses rs :=
  List.mem_map_of_mem m

theorem strictly {ss : List Site} {f : List Value → Option Outcome} {a : Analysis} {rs : List Read}
    {r : Reason} (h : Strictly ss f a rs) (e : a.outcome = .veto r) :
    Passed rs r ∨ ∃ vs, f vs = some (.veto r) := by
  cases h with
  | mk hw hs =>
    rw [strictOf, mk_outcome] at e
    subst e
    generalize hq : analyses rs = as at hs
    cases hs with
    | stop hb ho hr =>
      obtain ⟨rs₁, x, rs₂, rfl, rfl, rfl⟩ := split_analyses hq
      exact .inl (.one (by simp) (walk_demanded hw trivial rs₁ x rs₂ rfl
        fun b m => hb _ (mem_analyses m)) ho)
    | missing hb hm =>
      subst hq
      have dem : ∀ x ∈ rs, x.demanded := fun x m =>
        walk_all hw (fun b m => hb _ (mem_analyses m)) m
      refine .inl (.missing ?_ ?_)
      · obtain ⟨b, m, hv⟩ := hm
        obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
        refine ⟨x, mx, dem x mx, ?_⟩
        have hn := hb _ m
        cases ho : x.analysis.outcome with
        | value v => exact (hv ⟨v, ho⟩).elim
        | veto r =>
          cases r with
          | missing K' => exact ⟨K', rfl, fun k hk => ⟨_, m, K', ho, hk⟩⟩
          | _ => exact (hn ⟨_, ho, trivial⟩).elim
      · rintro k ⟨b, m, K', ho, hk⟩
        obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
        exact ⟨x, mx, dem x mx, K', ho, hk⟩
    | value _ hf => exact .inr ⟨_, hf⟩

theorem joined {β : Bool} {ss : List Site} {a : Analysis} {rs : List Read} {r : Reason}
    (h : Joined β ss a rs) (e : a.outcome = .veto r) : Passed rs r := by
  cases h with
  | mk hw hs =>
    rw [junctionOf] at e
    split at e
    · simp [settledValue] at e
    · rw [mk_outcome] at e
      subst e
      generalize hq : analyses rs = as at hs
      cases hs with
      | veto hb _ ho =>
        obtain ⟨rs₁, x, rs₂, rfl, rfl, rfl⟩ := split_analyses hq
        exact .one (by simp) (walk_demanded hw trivial rs₁ x rs₂ rfl
          fun b m => (hb _ (List.mem_append_left _ (mem_analyses m))).2) ho

theorem headed {s : Site} {rest : Value → Analysis → List Read → Prop} {a : Analysis}
    {rs : List Read} {r : Reason} (h : Headed s rest a rs) (e : a.outcome = .veto r) :
    Passed rs r ∨ ∃ v b rs', rest v b rs' ∧ b.outcome = .veto r ∧ rs' ⊆ rs := by
  cases h with
  | value _ hr =>
    rw [dependent, mk_outcome] at e
    exact .inr ⟨_, _, _, hr, e, fun _ m => List.mem_cons_of_mem _ m⟩
  | veto ho => exact .inl (.one List.mem_cons_self trivial e)

theorem chosen {last : Prop → Analysis → List Read → Prop} {w : Prop} {cs : List (Site × Site)}
    {a : Analysis} {rs : List Read} {r : Reason} (h : Chosen last w cs a rs) (hw : w)
    (e : a.outcome = .veto r) :
    Passed rs r ∨ ∃ w' b rs', last w' b rs' ∧ w' ∧ b.outcome = .veto r ∧ rs' ⊆ rs := by
  induction h with
  | last h => exact .inr ⟨_, _, _, h, hw, e, fun _ m => m⟩
  | yes _ _ => exact .inl (.one (List.mem_cons_of_mem _ List.mem_cons_self) hw e)
  | no _ _ _ ih =>
    rcases ih hw e with
      h | ⟨w', b, rs', h, h', h'', h₃⟩
    · exact .inl (h.mono fun _ m => List.mem_cons_of_mem _ m)
    · exact .inr ⟨w', b, rs', h, h', h'', fun _ m => List.mem_cons_of_mem _ (h₃ m)⟩
  | @fixed w c b cs a r' _ ho =>
    cases e
    exact .inl (.one List.mem_cons_self hw ho)
  | @unsettled w c b cs a e' d rs _ hb _ ih =>
    rw [branchOf, mk_outcome, branchOut] at e
    cases ho : a.outcome with
    | veto r' =>
      rw [ho] at e
      cases e
      exact .inl (.one List.mem_cons_self hw ho)
    | value v =>
      obtain ⟨q, rfl⟩ := hb v ho
      rw [ho] at e
      cases q with
      | true => exact .inl (.one (List.mem_cons_of_mem _ List.mem_cons_self) ⟨hw, rfl⟩ e)
      | false =>
        rcases ih ⟨hw, ho⟩ e with
          h | ⟨w', b, rs', h, h', h'', h₃⟩
        · exact .inl (h.mono fun _ m => by simp [m])
        · exact .inr ⟨w', b, rs', h, h', h'', fun _ m => by simp [h₃ m]⟩

theorem owned {Φ : Frame} {ω : Option Term} {rest : Option Instance → Analysis → List Read → Prop}
    {a : Analysis} {rs : List Read} {r : Reason} (h : Owned Φ ω rest a rs)
    (e : a.outcome = .veto r) :
    Passed rs r ∨ ∃ w b rs', rest w b rs' ∧ b.outcome = .veto r ∧ rs' ⊆ rs := by
  cases h with
  | nobody _ h => exact .inr ⟨_, _, _, h, e, fun _ m => m⟩
  | somebody _ h =>
    rcases headed h e with h | ⟨v, b, rs', ⟨w, _, h⟩, e', s⟩
    · exact .inl h
    · exact .inr ⟨_, b, rs', h, e', s⟩

theorem sized {F : Nat} {us : List Nat} {f : (Nat → ℚ) → Option Outcome} {w : Option Instance}
    {a : Analysis} {rs : List Read} {r : Reason} (h : Sized P F us f w a rs)
    (e : a.outcome = .veto r) : Passed rs r ∨ ∃ scale, f scale = some (.veto r) := by
  cases h with
  | literals h => cases e; exact .inr ⟨_, h⟩
  | scales h =>
    rcases strictly h e with h | ⟨vs, h⟩
    · exact .inl h
    · exact .inr ⟨_, h⟩

theorem forced {ℓ : Thunk} {a : Analysis} {rs : List Read} {r : Reason} (h : Forced ℓ a rs)
    (e : a.outcome = .veto r) : Passed rs r := by
  cases h with
  | ready => cases e
  | term => exact .one List.mem_cons_self trivial e

theorem checked_cases {refusal : Reason} {a : Analysis} {r : Reason}
    (h : (checked refusal a).outcome = .veto r) : a.outcome = .veto r ∨ r = refusal := by
  rw [checked] at h
  split at h
  · cases h; exact .inr rfl
  · exact .inl h

/-- The read and the predicate of a check. -/
theorem check_read {i : Instance} {refusal : Nat → Reason} {cs : List Predicate} {v : Value}
    {o : Analysis} {rs checks : List Read} (hl : checks.length = rs.length)
    (hc : ∀ (n : Nat) (c : Predicate) (r k : Read), cs[n]? = some c → rs[n]? = some r →
      checks[n]? = some k → k.site = r.site ∧ k.demanded = r.demanded ∧
      k.analysis = checked (refusal c.message) r.analysis)
    (hs : Strictly (cs.map fun c => .term (.mk i [.ready v]) c.condition)
      (fun _ => some (.value v)) o checks) {k : Read} (m : k ∈ checks) :
    ∃ c ∈ cs, ∃ x ∈ rs, x.demanded = k.demanded ∧
      k.analysis = checked (refusal c.message) x.analysis := by
  have hn : checks.length ≤ cs.length := by
    cases hs with
    | mk hw _ => simpa using walk_length hw
  obtain ⟨n, hk, e⟩ := List.getElem_of_mem m
  have h₁ : n < cs.length := by omega
  have h₂ : n < rs.length := by omega
  obtain ⟨_, hd, ha⟩ := hc n cs[n] rs[n] k (List.getElem?_eq_getElem h₁)
    (List.getElem?_eq_getElem h₂) (by rw [← e]; exact List.getElem?_eq_getElem hk)
  exact ⟨cs[n], List.getElem_mem h₁, rs[n], List.getElem_mem h₂, hd.symm, ha⟩

theorem refined {i : Instance} {refusal : Nat → Reason} {cs : List Predicate} {v : Value}
    {a : Analysis} {rs : List Read} {r : Reason} (hr : ∀ m, (refusal m).Hard)
    (h : Refined i refusal cs v a rs) (e : a.outcome = .veto r) :
    Passed rs r ∨ ∃ c ∈ cs, r = refusal c.message := by
  obtain ⟨checks, hl, hc, hs⟩ := h
  have lacks : ∀ k ∈ checks, k.demanded → ∀ K, k.analysis.outcome = .veto (.missing K) →
      ∃ x ∈ rs, x.demanded ∧ x.analysis.outcome = .veto (.missing K) := by
    intro k m d K ho
    obtain ⟨c, _, x, mx, hd, ha⟩ := check_read hl hc hs m
    rw [ha] at ho
    rcases checked_cases ho with h | h
    · exact ⟨x, mx, hd ▸ d, h⟩
    · exact (h ▸ hr c.message : Reason.Hard (.missing K)).elim
  rcases strictly hs e with h | ⟨_, h⟩
  · cases h with
    | one m d ho =>
      obtain ⟨c, mc, x, mx, hd, ha⟩ := check_read hl hc hs m
      rw [ha] at ho
      rcases checked_cases ho with h | h
      · exact .inl (.one mx (hd ▸ d) h)
      · exact .inr ⟨c, mc, h⟩
    | missing hm hk =>
      refine .inl (.missing ?_ ?_)
      · obtain ⟨k, m, d, K, ho, hK⟩ := hm
        obtain ⟨x, mx, hd, hx⟩ := lacks k m d K ho
        exact ⟨x, mx, hd, K, hx, hK⟩
      · intro y hy
        obtain ⟨k, m, d, K, ho, hK⟩ := hk y hy
        obtain ⟨x, mx, hd, hx⟩ := lacks k m d K ho
        exact ⟨x, mx, hd, K, hx, hK⟩
  · cases h

/-! ## The vetoes of primitives -/

/-- A veto of an outcome is a computation with one of these causes. -/
def Vetoes (l : List Cause) (o : Outcome) : Prop := ∀ r, o = .veto r → ∃ m ∈ l, r = .computation m

theorem vetoes_value {l : List Cause} {v : Value} : Vetoes l (.value v) := by
  intro r h; cases h

theorem vetoes_holds {l : List Cause} {b : Prop} [Decidable b] : Vetoes l (holds b) := vetoes_value

theorem vetoes_veto {l : List Cause} {m : Cause} (h : m ∈ l) : Vetoes l (.veto (.computation m)) := by
  intro r e; cases e; exact ⟨m, h, rfl⟩

theorem Vetoes.mono {l l' : List Cause} {o : Outcome} (h : Vetoes l o) (s : l ⊆ l') : Vetoes l' o := by
  intro r e
  obtain ⟨m, hm, e⟩ := h r e
  exact ⟨m, s hm, e⟩

theorem vetoes_exact {kind : Amount} {q : ℚ} : Vetoes [.beyondExact] (exact kind q) := by
  unfold exact; split
  · exact vetoes_value
  · exact vetoes_veto (by simp)

theorem vetoes_divided {kind : Amount} {q d : ℚ} :
    Vetoes [.divisionByZero, .beyondExact] (divided kind q d) := by
  unfold divided; split
  · exact vetoes_veto (by simp)
  · exact vetoes_exact.mono (by simp)

theorem vetoes_stepped {kind : Amount} {f : ℚ → Int} {q d : ℚ} :
    Vetoes [.stepNotPositive, .beyondExact] (stepped kind f q d) := by
  unfold stepped; split
  · exact vetoes_exact.mono (by simp)
  · exact vetoes_veto (by simp)

/-- The causes of an operator cover the vetoes of what it is, where it is something. -/
def Covers (op : Operator) (o : Option Outcome) : Prop := ∀ o', o = some o' → Vetoes (causes op) o'

theorem covers_none {op : Operator} : Covers op none := by intro o h; cases h

theorem covers_some {op : Operator} {o : Outcome} (h : Vetoes (causes op) o) : Covers op (some o) := by
  intro o' e; cases e; exact h

theorem covers_or {op : Operator} {a b : Option Outcome} (ha : Covers op a) (hb : Covers op b) :
    Covers op (a.or b) := by
  cases a with
  | none => exact hb
  | some o => exact ha

theorem covers_map {α : Type} {op : Operator} {a : Option α} {f : α → Outcome}
    (h : ∀ x, Vetoes (causes op) (f x)) : Covers op (a.map f) := by
  cases a with
  | none => exact covers_none
  | some x => exact covers_some (h x)

theorem covers_arithmetic {kind : Amount} {op : Operator} {a b : ℚ} :
    Covers op (arithmetic kind op a b) := by
  unfold arithmetic
  split <;> first
    | exact covers_none
    | exact covers_some vetoes_holds
    | exact covers_some vetoes_exact
    | exact covers_some vetoes_divided
    | exact covers_some vetoes_stepped

theorem covers_single {kind : Amount} {op : Operator} {a : ℚ} : Covers op (single kind op a) := by
  unfold single
  split <;> first
    | exact covers_none
    | exact covers_some vetoes_value
    | exact covers_some vetoes_stepped

theorem vetoes_first {ls : List Thunk} {q : ℚ} : Vetoes [.countNotWhole] (first ls q) := by
  unfold first; split
  · exact vetoes_value
  · exact vetoes_veto (by simp)

theorem vetoes_ranged {a b : Value} : Vetoes [.noOrdering] (ranged a b) := by
  unfold ranged; split
  · exact vetoes_veto (by simp)
  · exact vetoes_value
  · exact vetoes_value

theorem vetoes_dated {d : Date} : Vetoes [.dateOutOfRange] (dated d) := by
  unfold dated; split
  · exact vetoes_value
  · exact vetoes_veto (by simp)

theorem vetoes_datedRange {a b : Date} : Vetoes [.dateOutOfRange] (datedRange a b) := by
  unfold datedRange; split
  · exact vetoes_value
  · exact vetoes_veto (by simp)

theorem vetoes_shiftDuration {d : Date} {q : ℚ} :
    Vetoes [.notMicroseconds, .dateOutOfRange] (shiftDuration d q) := by
  unfold shiftDuration; split
  · exact vetoes_dated.mono (by simp)
  · exact vetoes_veto (by simp)

theorem vetoes_shiftCalendar {d : Date} {q : ℚ} :
    Vetoes [.notMonths, .dateOutOfRange] (shiftCalendar d q) := by
  unfold shiftCalendar; split
  · split
    · exact vetoes_value
    · exact vetoes_veto (by simp)
  · exact vetoes_veto (by simp)

/-- By their order two values have every comparison, but two without one are not equal or not. -/
theorem covers_ordered {op : Operator} {o : Option Ordering} (h : op = .is → o ≠ none) :
    Covers op (ordered op o) := by
  unfold ordered
  split <;> first
    | exact covers_none
    | exact absurd rfl (h rfl)
    | exact covers_some vetoes_holds
    | exact covers_some (vetoes_veto (by simp [causes]))

theorem covers_dates {op : Operator} {vs : List Value} : Covers op (applyDates op vs) := by
  unfold applyDates
  split
  any_goals first
    | exact covers_none
    | exact covers_some vetoes_holds
    | exact covers_some vetoes_value
    | exact covers_some vetoes_datedRange
    | exact covers_some vetoes_shiftDuration
    | exact covers_some vetoes_shiftCalendar
    | exact covers_some vetoes_ranged
    | exact covers_map fun _ => vetoes_value
  · refine covers_some ?_
    split
    · exact vetoes_holds
    · exact vetoes_veto (by simp [causes])
  · exact covers_ordered (fun _ => by simp [order])
  · rename_i hn _ _
    refine covers_ordered (fun e => ?_)
    subst e
    simp_all

theorem covers_plain {op : Operator} {vs : List Value} : Covers op (applyPlain op vs) := by
  unfold applyPlain
  split <;> first
    | exact covers_none
    | exact covers_some vetoes_exact
    | exact covers_some vetoes_divided
    | exact covers_some vetoes_holds
    | exact covers_some vetoes_value
    | exact covers_some vetoes_first
    | exact covers_arithmetic
    | exact covers_single

theorem covers_index {op : Operator} {vs : List Value} : Covers op (applyIndex op vs) := by
  unfold applyIndex
  split
  · refine covers_map fun key => ?_
    unfold entryOut; split
    · exact vetoes_veto (by simp [causes])
    · exact vetoes_value
  · refine covers_map fun key => ?_
    unfold lookupOut; split
    · split
      · exact vetoes_value
      · exact vetoes_veto (by simp [causes])
    · exact vetoes_veto (by simp [causes])
  · exact covers_none

theorem vetoes_approximate {δ : Precision} {kind : Amount} {op : Operator} {x y : ℚ} :
    Vetoes [.beyondExact, .outsideDomain, .divisionByZero, .notDecided]
      (approximate δ kind op x y) := by
  unfold approximate
  repeat' split
  all_goals first
    | exact vetoes_exact.mono (by simp)
    | exact vetoes_veto (by simp)

theorem covers_approximate {δ : Precision} {op : Operator} {vs : List Value} :
    Covers op (applyApproximate δ op vs) := by
  unfold applyApproximate
  split <;> first
    | exact covers_none
    | exact covers_some vetoes_approximate

theorem covers_apply {δ : Precision} {op : Operator} {vs : List Value} :
    Covers op (apply δ op vs) :=
  covers_or (covers_or covers_approximate (covers_or covers_dates covers_plain)) covers_index

theorem covers_applied {δ : Precision} {op : Operator} {vs : List Value} :
    Covers op (applied δ op vs) := by
  unfold applied
  split <;> exact covers_apply

theorem covers_measured {op : Operator} {F : Nat} {w : Option Instance} {o : Option Outcome}
    (h : Covers op o) : Covers op (measured F w o) := by
  unfold measured
  split
  · exact covers_some vetoes_value
  · exact h
  · exact covers_none

theorem covers_kept {δ : Precision} {op : Operator} {j : Nat} {vs : List Value} :
    Covers op (kept' δ op j vs) := by
  unfold kept'
  split
  · exact covers_measured covers_applied
  · exact covers_none

theorem covers_fold {δ : Precision} {op : Operator} (vs : List Value) :
    ∀ a, Covers op (fold δ op a vs) := by
  induction vs with
  | nil => intro a; exact covers_some vetoes_value
  | cons v vs ih =>
    intro a
    unfold fold
    split
    · exact ih _
    · exact covers_apply

theorem Covers.causes {op : Operator} {o : Option Outcome} (h : Covers op o) {r : Reason}
    (e : o = some (.veto r)) : ∃ m ∈ causes op, r = .computation m := h _ e _ rfl

theorem vetoes_inUnit {F : Nat} {w : Option Instance} {n q : ℚ} :
    Vetoes [.beyondExact, .scaleNotPositive] (inUnit F w n q) := by
  unfold inUnit
  repeat' split
  all_goals first
    | exact vetoes_value
    | exact vetoes_veto (by simp)

theorem vetoes_magnitudeIn {n q : ℚ} :
    Vetoes [.beyondExact, .scaleNotPositive] (magnitudeIn n q) := by
  unfold magnitudeIn
  repeat' split
  all_goals first
    | exact vetoes_value
    | exact vetoes_veto (by simp)

/-- The causes of the vetoes of a request value. -/
abbrev givenCauses : List Cause := [.beyondExact, .scaleNotPositive, .noOrdering]

theorem vetoes_itemOut {offset : Int} {F : Nat} {w : Option Instance} {scale : Nat → ℚ}
    (g : GivenItem) : Vetoes givenCauses (itemOut offset F w scale g) := by
  induction g with
  | value v => exact vetoes_value
  | magnitude n u => exact vetoes_inUnit.mono (by simp)
  | date d written => exact vetoes_value
  | time t written => exact vetoes_value
  | range a b ha hb =>
    rw [itemOut]
    generalize itemOut offset F w scale a = x at ha ⊢
    generalize itemOut offset F w scale b = y at hb ⊢
    cases x with
    | veto r => exact ha
    | value v =>
      cases y with
      | veto r => exact hb
      | value v' => exact vetoes_ranged.mono (by simp)

theorem vetoes_listOf {l : List Cause} (os : List Outcome) (h : ∀ o ∈ os, Vetoes l o) :
    Vetoes l (listOf os) := by
  induction os with
  | nil => exact vetoes_value
  | cons o os ih =>
    cases o with
    | veto r => exact h _ List.mem_cons_self
    | value v =>
      rw [listOf]
      split
      · exact vetoes_value
      · exact ih fun o m => h o (List.mem_cons_of_mem _ m)

theorem vetoes_givenOut {offset : Int} {F : Nat} {w : Option Instance} {scale : Nat → ℚ} {g : Given}
    {o : Outcome} (h : givenOut offset F w scale g = some o) : Vetoes givenCauses o := by
  cases g with
  | item i => cases h; exact vetoes_itemOut i
  | list items =>
    cases h
    refine vetoes_listOf _ fun o m => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp m
    exact vetoes_itemOut i
  | rows n => cases h

/-! ## The veto of a rule -/

/-- A veto of a list operator over its elements. -/
theorem each {Φ : Frame} {e b : Term} {ls : List Thunk} {op : ListOperator} {a : Analysis}
    {rs : List Read} {r : Reason} (h : Each' P Φ b ls op a rs)
    (ho : a.outcome = .veto r) :
    Passed rs r ∨ r.Hard ∧ Source P σ (.term Φ (.each op e b)) r := by
  cases h with
  | map => cases ho
  | collect hop h =>
    rcases strictly h ho with h | ⟨vs, h⟩
    · exact .inl h
    refine .inr ?_
    rcases hop with rfl | ⟨d, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | rfl
    · cases h
    · rw [collect, sorted] at h
      split at h
      · cases h; exact ⟨trivial, .sorted⟩
      · cases h
    · obtain ⟨m, hm, rfl⟩ := (covers_fold vs _).causes h
      obtain rfl : m = .beyondExact := by simpa [causes] using hm
      exact ⟨trivial, .sum⟩
    · rw [collect] at h
      split at h
      · cases h; exact ⟨trivial, .product (by simp)⟩
      · obtain ⟨m, hm, rfl⟩ := (covers_fold vs _).causes h
        obtain rfl : m = .beyondExact := by simpa [causes] using hm
        exact ⟨trivial, .product (by simp)⟩
    · rw [collect, uniqueOut] at h
      split at h
      · cases h
      · cases h; exact ⟨trivial, .unique⟩
    · rw [collect, indexOut] at h
      split at h
      · split at h
        · cases h
        · cases h; exact ⟨trivial, .index (by simp)⟩
      · cases h; exact ⟨trivial, .index (by simp)⟩
  | find h =>
    rcases chosen h trivial ho with h | ⟨_, a', _, ⟨rfl, _⟩, _, ho', _⟩
    · exact .inl h
    · cases ho'; exact .inr ⟨trivial, .unmatched⟩
  | quantifier h => exact .inl (joined h ho)

theorem gives_hard {i : Instance} {x : Nat} {p : Parameter} {refusal : Nat → Reason} {a : Analysis}
    {rs : List Read} (h : Gives' σ i x p refusal a rs) (m : Nat) : (refusal m).Hard := by
  cases h <;> trivial

/-- A veto that a rule gives is passed on, or the site is a source of it, or it is a request value
that is not given. -/
theorem rule {s : Site} {a : Analysis} {rs : List Read} {r : Reason} (h : Rule P σ s a rs)
    (ho : a.outcome = .veto r) :
    Passed rs r ∨ (r.Hard ∧ Source P σ s r) ∨ ∃ i x D p, s = .given i x ∧ P.definitionOf i = some D ∧
      D.parameters[x]? = some p ∧ r = .missing {keyOf i p} ∧ σ (keyOf i p) = none ∧
      p.list = false := by
  cases h with
  | boolean => cases ho
  | number => cases ho
  | ratio => cases ho
  | text => cases ho
  | date => cases ho
  | time => cases ho
  | instant => cases ho
  | self _ => cases ho
  | apply => cases ho
  | list => cases ho
  | user => cases ho; exact .inr (.inl ⟨trivial, .user⟩)
  | computation => cases ho; exact .inr (.inl ⟨trivial, .stated⟩)
  | binder _ h => exact .inl (forced h ho)
  | read _ => exact .inl (.one List.mem_cons_self trivial ho)
  | result _ _ _ => exact .inl (.one List.mem_cons_self trivial ho)
  | implicit _ => exact .inl (.one List.mem_cons_self trivial ho)
  | rootBinding _ _ => exact .inl (.one List.mem_cons_self trivial ho)
  | parameter _ _ h _ => cases h <;> exact .inl (.one List.mem_cons_self trivial ho)
  | refined hD hp hg _ _ h =>
    rw [dependent, mk_outcome] at ho
    have hard := gives_hard hg
    cases hg with
    | argument he =>
      rcases refined hard h ho with h | ⟨c, hm, rfl⟩
      · exact .inl (h.mono (by simp))
      · exact .inr (.inl ⟨trivial, .refuted hD hp hm (.inl (by simp [he]))⟩)
    | request he hg =>
      rcases refined hard h ho with h | ⟨c, hm, rfl⟩
      · exact .inl (h.mono (by simp))
      · exact .inr (.inl ⟨trivial, .invalidData hD hp hm he (by simp [keyOf, hg])⟩)
    | default _ hg _ =>
      rcases refined hard h ho with h | ⟨c, hm, rfl⟩
      · exact .inl (h.mono (by simp))
      · exact .inr (.inl ⟨trivial, .refuted hD hp hm (.inr hg)⟩)
    | nothing _ hg _ =>
      rcases refined hard h ho with h | ⟨c, hm, rfl⟩
      · exact .inl (h.mono (by simp))
      · exact .inr (.inl ⟨trivial, .refuted hD hp hm (.inr hg)⟩)
  | given hD hp h =>
    cases h with
    | plain hg _ _ h =>
      cases ho
      obtain ⟨m, hm, rfl⟩ := vetoes_givenOut h _ rfl
      exact .inr (.inl ⟨trivial, .given hD hp (by simp [keyOf, hg]) hm⟩)
    | measures hg _ _ h =>
      rcases owned h ho with h | ⟨w, b, rs', h, ho', s⟩
      · exact .inl h
      rcases sized h ho' with h | ⟨scale, h⟩
      · exact .inl (h.mono s)
      obtain ⟨m, hm, rfl⟩ := vetoes_givenOut h _ rfl
      exact .inr (.inl ⟨trivial, .given hD hp (by simp [keyOf, hg]) hm⟩)
    | rows _ _ _ => cases ho
    | noElements _ _ => cases ho
    | nothing hg hl => cases ho; exact .inr (.inr ⟨_, _, _, _, rfl, hD, hp, rfl, hg, hl⟩)
  | project h =>
    rcases headed h ho with h | ⟨_, b, rs', ⟨_, _, _, _, rfl⟩, ho', s⟩
    · exact .inl h
    · exact .inl (.one (s List.mem_cons_self) trivial ho')
  | primitive h =>
    rcases strictly h ho with h | ⟨vs, h⟩
    · exact .inl h
    obtain ⟨m, hm, rfl⟩ := covers_applied.causes h
    exact .inr (.inl ⟨trivial, .primitive hm⟩)
  | junction h => exact .inl (joined h ho)
  | @choose Φ d bs a rs h =>
    rcases chosen h trivial ho with h | ⟨w, a', rs', h, hw, ho', s⟩
    · exact .inl h
    · cases h
      exact .inl (.one (s List.mem_cons_self) hw ho')
  | probe => cases ho
  | each h =>
    rcases headed h ho with h | ⟨_, b, rs', ⟨ls, _, h⟩, ho', s⟩
    · exact .inl h
    rcases each (σ := σ) h ho' with h | h
    · exact .inl (h.mono s)
    · exact .inr (.inl h)
  | «end» h =>
    rcases headed h ho with h | ⟨_, b, rs', ⟨ls, _, h⟩, ho', s⟩
    · exact .inl h
    split at h
    · exact .inl ((forced h ho').mono s)
    · obtain ⟨rfl, _⟩ := h
      cases ho'
      exact .inr (.inl ⟨trivial, .end⟩)
  | quantity h =>
    rcases owned h ho with h | ⟨w, b, rs', h, ho', s⟩
    · exact .inl h
    rcases sized h ho' with h | ⟨scale, h⟩
    · exact .inl (h.mono s)
    obtain ⟨m, hm, rfl⟩ := vetoes_inUnit _ (Option.some.inj h)
    exact .inr (.inl ⟨trivial, .quantity hm⟩)
  | magnitude h =>
    rcases headed h ho with h | ⟨_, b, rs', ⟨q, F', w, _, h⟩, ho', s⟩
    · exact .inl h
    rcases sized h ho' with h | ⟨scale, h⟩
    · exact .inl (h.mono s)
    obtain ⟨m, hm, rfl⟩ := vetoes_magnitudeIn _ (Option.some.inj h)
    exact .inr (.inl ⟨trivial, .magnitude hm⟩)
  | keep h =>
    rcases strictly h ho with h | ⟨vs, h⟩
    · exact .inl h
    obtain ⟨m, hm, rfl⟩ := covers_kept.causes h
    exact .inr (.inl ⟨trivial, .keep hm⟩)
  | fresh h =>
    rcases owned h ho with h | ⟨w, b, rs', h, ho', s⟩
    · exact .inl h
    rcases strictly h ho' with h | ⟨vs, h⟩
    · exact .inl (h.mono s)
    obtain ⟨m, hm, rfl⟩ := (covers_measured covers_applied).causes h
    exact .inr (.inl ⟨trivial, .fresh hm⟩)
  | total h =>
    rcases headed h ho with h | ⟨_, b, rs', ⟨ls, _, h⟩, ho', s⟩
    · exact .inl h
    rcases owned h ho' with h | ⟨w, b, rs'', h, ho'', s'⟩
    · exact .inl (h.mono s)
    rcases strictly h ho'' with h | ⟨vs, h⟩
    · exact .inl (h.mono fun _ m => s (s' m))
    obtain ⟨m, hm, rfl⟩ := (covers_measured (covers_fold _ _)).causes h
    obtain rfl : m = .beyondExact := by simpa [causes] using hm
    exact .inr (.inl ⟨trivial, .total⟩)

/-! ## The request values that are read -/

/-- A request value that is read is of a parameter that nothing binds, and that has no default when
the request does not give it. -/
def Open (P : Program) (σ : Request) (s : Site) : Prop := ∀ i x, s = .given i x →
  i.argument x = none ∧ ∀ D p, P.definitionOf i = some D → D.parameters[x]? = some p →
    σ (keyOf i p) = none → p.default = none

/-- The reads of some kind are terms. -/
def Terms (rs : List Read) : Prop := ∀ x ∈ rs, ∃ Φ t, x.site = .term Φ t

theorem terms_nil : Terms [] := by intro x m; cases m

theorem terms_cons {Φ : Frame} {t : Term} {a : Analysis} {w : Prop} {rs : List Read}
    (h : Terms rs) : Terms (⟨.term Φ t, a, w⟩ :: rs) := by
  intro x m
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨Φ, t, rfl⟩
  · exact h x m

theorem terms_one {Φ : Frame} {t : Term} {a : Analysis} {w : Prop} :
    Terms [⟨.term Φ t, a, w⟩] := terms_cons terms_nil

theorem terms_append {rs rs' : List Read} (h : Terms rs) (h' : Terms rs') : Terms (rs ++ rs') := by
  intro x m
  rcases List.mem_append.mp m with m | m
  · exact h x m
  · exact h' x m

theorem terms_walk {stops ends : Analysis → Prop} {w : Prop} {ss : List Site} {rs : List Read}
    (h : Walk stops ends w ss rs) (hs : ∀ s ∈ ss, ∃ Φ t, s = .term Φ t) : Terms rs := by
  induction h with
  | done => exact terms_nil
  | stop _ =>
    obtain ⟨Φ, t, rfl⟩ := hs _ List.mem_cons_self
    exact terms_one
  | go _ _ ih =>
    obtain ⟨Φ, t, rfl⟩ := hs _ List.mem_cons_self
    exact terms_cons (ih fun s m => hs s (List.mem_cons_of_mem _ m))

theorem sites_map {α : Type} {l : List α} {f : α → Site} (h : ∀ x, ∃ Φ t, f x = .term Φ t) :
    ∀ s ∈ l.map f, ∃ Φ t, s = .term Φ t := by
  intro s m
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp m
  exact h x

theorem terms_strictly {α : Type} {l : List α} {g : α → Frame} {t : α → Term}
    {f : List Value → Option Outcome} {a : Analysis} {rs : List Read}
    (h : Strictly (l.map fun x => .term (g x) (t x)) f a rs) : Terms rs := by
  cases h with
  | mk hw _ => exact terms_walk hw (sites_map fun x => ⟨_, _, rfl⟩)

theorem terms_joined {α : Type} {β : Bool} {l : List α} {g : α → Frame} {t : α → Term}
    {a : Analysis} {rs : List Read}
    (h : Joined β (l.map fun x => .term (g x) (t x)) a rs) : Terms rs := by
  cases h with
  | mk hw _ => exact terms_walk hw (sites_map fun x => ⟨_, _, rfl⟩)

theorem terms_headed {Φ : Frame} {t : Term} {rest : Value → Analysis → List Read → Prop}
    {a : Analysis} {rs : List Read} (h : Headed (.term Φ t) rest a rs)
    (hr : ∀ v b rs', rest v b rs' → Terms rs') : Terms rs := by
  cases h with
  | value _ h => exact terms_cons (hr _ _ _ h)
  | veto _ => exact terms_one

theorem terms_owned {Φ : Frame} {ω : Option Term}
    {rest : Option Instance → Analysis → List Read → Prop} {a : Analysis} {rs : List Read}
    (h : Owned Φ ω rest a rs) (hr : ∀ w b rs', rest w b rs' → Terms rs') : Terms rs := by
  cases h with
  | nobody _ h => exact hr _ _ _ h
  | somebody _ h => exact terms_headed h fun _ _ _ ⟨_, _, h⟩ => hr _ _ _ h

theorem terms_sized {F : Nat} {us : List Nat} {f : (Nat → ℚ) → Option Outcome} {w : Option Instance}
    {a : Analysis} {rs : List Read} (h : Sized P F us f w a rs) : Terms rs := by
  cases h with
  | literals _ => exact terms_nil
  | scales h => exact terms_strictly h

theorem terms_forced {ℓ : Thunk} {a : Analysis} {rs : List Read} (h : Forced ℓ a rs) : Terms rs := by
  cases h with
  | ready => exact terms_nil
  | term => exact terms_one

theorem terms_chosen {last : Prop → Analysis → List Read → Prop} {w : Prop} {cs : List (Site × Site)}
    {a : Analysis} {rs : List Read} (h : Chosen last w cs a rs)
    (hs : ∀ c ∈ cs, (∃ Φ t, c.1 = .term Φ t) ∧ ∃ Φ t, c.2 = .term Φ t)
    (hl : ∀ w a rs, last w a rs → Terms rs) : Terms rs := by
  induction h with
  | last h => exact hl _ _ _ h
  | yes _ _ =>
    obtain ⟨⟨_, _, h⟩, ⟨_, _, h'⟩⟩ := hs _ List.mem_cons_self
    cases h; cases h'
    exact terms_cons terms_one
  | no _ _ _ ih =>
    obtain ⟨⟨_, _, h⟩, _⟩ := hs _ List.mem_cons_self
    cases h
    exact terms_cons (ih fun c m => hs c (List.mem_cons_of_mem _ m))
  | fixed _ _ =>
    obtain ⟨⟨_, _, h⟩, _⟩ := hs _ List.mem_cons_self
    cases h
    exact terms_one
  | unsettled _ _ _ ih =>
    obtain ⟨⟨_, _, h⟩, ⟨_, _, h'⟩⟩ := hs _ List.mem_cons_self
    cases h; cases h'
    exact terms_cons (terms_cons (ih fun c m => hs c (List.mem_cons_of_mem _ m)))

theorem terms_refined {i : Instance} {refusal : Nat → Reason} {cs : List Predicate} {v : Value}
    {a : Analysis} {rs : List Read} (h : Refined i refusal cs v a rs) : Terms rs := by
  obtain ⟨checks, hl, hc, hs⟩ := h
  have hn : checks.length ≤ cs.length := by
    cases hs with
    | mk hw _ => simpa using walk_length hw
  have ht := terms_strictly hs
  intro x m
  obtain ⟨n, hn₂, rfl⟩ := List.getElem_of_mem m
  have h₁ : n < cs.length := by omega
  have h₂ : n < checks.length := by omega
  obtain ⟨e, _⟩ := hc n cs[n] rs[n] checks[n] (List.getElem?_eq_getElem h₁)
    (List.getElem?_eq_getElem hn₂) (List.getElem?_eq_getElem h₂)
  rw [← e]
  exact ht _ (List.getElem_mem h₂)

theorem terms_each {Φ : Frame} {b : Term} {ls : List Thunk} {op : ListOperator} {a : Analysis}
    {rs : List Read} (h : Each' P Φ b ls op a rs) : Terms rs := by
  cases h with
  | map => exact terms_nil
  | collect _ h => exact terms_strictly h
  | find h =>
    refine terms_chosen h (fun c m => ?_) fun _ _ _ ⟨_, e⟩ => e ▸ terms_nil
    obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp m
    exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  | quantifier h => exact terms_joined h

/-- The site of a field is no request value. -/
theorem field_site {i : Instance} {label : Nat} {s : Site} (h : P.fieldSite i label = some s)
    (j : Instance) (x : Nat) : s ≠ .given j x := by
  unfold Program.fieldSite at h
  rintro rfl
  cases hD : P.definitionOf i with
  | none => rw [hD] at h; cases h
  | some D =>
    rw [hD] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, e⟩ := h
      cases e

theorem Terms.opens {rs : List Read} (h : Terms rs) {x : Read} (m : x ∈ rs) : Open P σ x.site := by
  intro i y e
  obtain ⟨Φ, t, e'⟩ := h x m
  rw [e] at e'
  cases e'

theorem opens_gives {i : Instance} {x : Nat} {p : Parameter} {D : Definition}
    {refusal : Nat → Reason} {a : Analysis} {rs : List Read} (hD : P.definitionOf i = some D)
    (hp : D.parameters[x]? = some p) (h : Gives' σ i x p refusal a rs) {y : Read} (m : y ∈ rs) :
    Open P σ y.site := by
  cases h with
  | argument _ => exact terms_one.opens m
  | request he hg =>
    obtain rfl := List.mem_singleton.mp m
    intro j z e
    cases e
    refine ⟨he, fun D' p' hD' hp' hn => ?_⟩
    rw [hD] at hD'; cases hD'
    rw [hp] at hp'; cases hp'
    rw [keyOf, hg] at hn
    cases hn
  | default _ _ _ => exact terms_one.opens m
  | nothing he hg hd =>
    obtain rfl := List.mem_singleton.mp m
    intro j z e
    cases e
    refine ⟨he, fun D' p' hD' hp' hn => ?_⟩
    rw [hD] at hD'; cases hD'
    rw [hp] at hp'; cases hp'
    exact hd

/-- What a rule reads. -/
theorem opens {s : Site} {a : Analysis} {rs : List Read} (h : Rule P σ s a rs) {x : Read}
    (m : x ∈ rs) : Open P σ x.site := by
  cases h with
  | boolean => cases m
  | number => cases m
  | ratio => cases m
  | text => cases m
  | date => cases m
  | time => cases m
  | instant => cases m
  | self _ => cases m
  | apply => cases m
  | list => cases m
  | user => cases m
  | computation => cases m
  | binder _ h => exact (terms_forced h).opens m
  | read _ =>
    obtain rfl := List.mem_singleton.mp m
    intro _ _ e
    cases e
  | result _ _ _ => exact terms_one.opens m
  | implicit _ => exact terms_one.opens m
  | rootBinding _ _ => exact terms_one.opens m
  | parameter hD hp h _ => exact opens_gives hD hp h m
  | refined hD hp hg _ _ h =>
    rcases List.mem_append.mp m with m | m
    · exact opens_gives hD hp hg m
    · exact (terms_refined h).opens m
  | given _ _ h =>
    cases h with
    | plain _ _ _ _ => cases m
    | measures _ _ _ h => exact (terms_owned h fun _ _ _ h => terms_sized h).opens m
    | rows _ _ _ => cases m
    | noElements _ _ => cases m
    | nothing _ _ => cases m
  | project h =>
    cases h with
    | value _ h =>
      obtain ⟨i, s, -, hs, rfl⟩ := h
      rcases List.mem_cons.mp m with rfl | m
      · intro _ _ e
        cases e
      · obtain rfl := List.mem_singleton.mp m
        intro j y e
        exact absurd e (field_site hs j y)
    | veto _ => exact terms_one.opens m
  | primitive h => exact (terms_strictly h).opens m
  | junction h => exact (terms_joined h).opens m
  | choose h =>
    refine (terms_chosen h (fun c m => ?_) ?_).opens m
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
      exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
    · rintro _ _ _ ⟨⟩
      exact terms_one
  | probe => exact terms_one.opens m
  | each h => exact (terms_headed h fun _ _ _ ⟨_, _, h⟩ => terms_each h).opens m
  | «end» h =>
    refine (terms_headed h ?_).opens m
    rintro _ _ _ ⟨ls, _, h⟩
    split at h
    · exact terms_forced h
    · exact h.2 ▸ terms_nil
  | quantity h => exact (terms_owned h fun _ _ _ h => terms_sized h).opens m
  | magnitude h => exact (terms_headed h fun _ _ _ ⟨_, _, _, _, h⟩ => terms_sized h).opens m
  | keep h => exact (terms_strictly h).opens m
  | fresh h => exact (terms_owned h fun _ _ _ h => terms_strictly h).opens m
  | total h =>
    exact (terms_headed h fun _ _ _ ⟨_, _, h⟩ =>
      terms_owned h fun _ _ _ h => terms_strictly h).opens m

/-! ## The open keys of a rule -/

/-- Open keys are those of reads. -/
def Covered (a : Analysis) (rs : List Read) : Prop :=
  ∀ k ∈ a.opened, ∃ x ∈ rs, k ∈ x.analysis.opened

theorem Covered.mono {a : Analysis} {rs rs' : List Read} (h : Covered a rs) (s : rs ⊆ rs') :
    Covered a rs' := by
  intro k hk
  obtain ⟨x, m, hx⟩ := h k hk
  exact ⟨x, s m, hx⟩

theorem covered_empty {a : Analysis} {rs : List Read} (h : a.opened = ∅) : Covered a rs := by
  intro k hk
  rw [h] at hk
  exact hk.elim

theorem covered_one {s : Site} {a : Analysis} {w : Prop} : Covered a [⟨s, a, w⟩] :=
  fun _ hk => ⟨_, List.mem_cons_self, hk⟩

theorem covered_union {rs : List Read} {k : Key} (h : k ∈ union ((analyses rs).map (·.opened))) :
    ∃ x ∈ rs, k ∈ x.analysis.opened := by
  obtain ⟨K, m, hk⟩ := h
  obtain ⟨b, mb, rfl⟩ := List.mem_map.mp m
  obtain ⟨x, mx, rfl⟩ := List.mem_map.mp mb
  exact ⟨x, mx, hk⟩

theorem covered_strictly {ss : List Site} {f : List Value → Option Outcome} {a : Analysis}
    {rs : List Read} (h : Strictly ss f a rs) : Covered a rs := by
  cases h with
  | mk _ _ =>
    intro k hk
    rw [strictOf, mk_opened] at hk
    exact covered_union hk

theorem covered_joined {β : Bool} {ss : List Site} {a : Analysis} {rs : List Read}
    (h : Joined β ss a rs) : Covered a rs := by
  cases h with
  | mk _ _ =>
    intro k hk
    rw [junctionOf] at hk
    split at hk
    · exact hk.elim
    · rw [mk_opened] at hk
      exact covered_union hk

theorem covered_dependent {a b : Analysis} {rs rs' : List Read} (ha : Covered a rs)
    (hb : Covered b rs') : Covered (dependent a b) (rs ++ rs') := by
  intro k hk
  rw [dependent, mk_opened] at hk
  rcases hk with hk | hk
  · exact ha.mono (by simp) k hk
  · exact hb.mono (by simp) k hk

theorem covered_headed {s : Site} {rest : Value → Analysis → List Read → Prop}
    {a : Analysis} {rs : List Read} (h : Headed s rest a rs)
    (hr : ∀ v b rs', rest v b rs' → Covered b rs') : Covered a rs := by
  cases h with
  | value _ h => exact covered_dependent covered_one (hr _ _ _ h)
  | veto _ => exact covered_one

theorem covered_owned {Φ : Frame} {ω : Option Term}
    {rest : Option Instance → Analysis → List Read → Prop} {a : Analysis} {rs : List Read}
    (h : Owned Φ ω rest a rs) (hr : ∀ w b rs', rest w b rs' → Covered b rs') : Covered a rs := by
  cases h with
  | nobody _ h => exact hr _ _ _ h
  | somebody _ h => exact covered_headed h fun _ _ _ ⟨_, _, h⟩ => hr _ _ _ h

theorem covered_sized {F : Nat} {us : List Nat} {f : (Nat → ℚ) → Option Outcome}
    {w : Option Instance} {a : Analysis} {rs : List Read} (h : Sized P F us f w a rs) :
    Covered a rs := by
  cases h with
  | literals _ => exact covered_empty rfl
  | scales h => exact covered_strictly h

theorem covered_forced {ℓ : Thunk} {a : Analysis} {rs : List Read} (h : Forced ℓ a rs) :
    Covered a rs := by
  cases h with
  | ready => exact covered_empty rfl
  | term => exact covered_one

theorem covered_chosen {last : Prop → Analysis → List Read → Prop} {w : Prop}
    {cs : List (Site × Site)} {a : Analysis} {rs : List Read} (h : Chosen last w cs a rs)
    (hl : ∀ w a rs, last w a rs → Covered a rs) : Covered a rs := by
  induction h with
  | last h => exact hl _ _ _ h
  | yes _ _ => exact fun _ hk => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hk⟩
  | no _ _ _ ih => exact ih.mono (by simp)
  | fixed _ _ => exact covered_empty rfl
  | unsettled _ _ _ ih =>
    intro k hk
    rw [branchOf, mk_opened] at hk
    rcases hk with (hk | hk) | hk
    · exact ⟨_, List.mem_cons_self, hk⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hk⟩
    · exact ih.mono (fun _ m => by simp [m]) k hk

theorem checked_opened {refusal : Reason} {a : Analysis} : (checked refusal a).opened = a.opened := by
  rw [checked]
  split <;> rfl

theorem covered_refined {i : Instance} {refusal : Nat → Reason} {cs : List Predicate} {v : Value}
    {a : Analysis} {rs : List Read} (h : Refined i refusal cs v a rs) : Covered a rs := by
  obtain ⟨checks, hl, hc, hs⟩ := h
  intro k hk
  obtain ⟨y, m, hy⟩ := covered_strictly hs k hk
  obtain ⟨c, _, x, mx, _, e⟩ := check_read hl hc hs m
  rw [e, checked_opened] at hy
  exact ⟨x, mx, hy⟩

theorem covered_each {Φ : Frame} {b : Term} {ls : List Thunk} {op : ListOperator} {a : Analysis}
    {rs : List Read} (h : Each' P Φ b ls op a rs) : Covered a rs := by
  cases h with
  | map => exact covered_empty rfl
  | collect _ h => exact covered_strictly h
  | find h => exact covered_chosen h fun _ _ _ ⟨e, _⟩ => e ▸ covered_empty rfl
  | quantifier h => exact covered_joined h

theorem covered_gives {i : Instance} {x : Nat} {p : Parameter} {refusal : Nat → Reason}
    {a : Analysis} {rs : List Read} (h : Gives' σ i x p refusal a rs) : Covered a rs := by
  cases h <;> exact covered_one

/-- The open keys of a rule are those of its reads, or the key of a request value that is not given. -/
theorem covered {s : Site} {a : Analysis} {rs : List Read} (h : Rule P σ s a rs) :
    Covered a rs ∨ ∃ i x D p, s = .given i x ∧ P.definitionOf i = some D ∧
      D.parameters[x]? = some p ∧ a.opened = {keyOf i p} ∧ σ (keyOf i p) = none ∧
      p.list = false := by
  cases h with
  | given hD hp h =>
    cases h with
    | plain _ _ _ _ => exact .inl (covered_empty rfl)
    | measures _ _ _ h => exact .inl (covered_owned h fun _ _ _ h => covered_sized h)
    | rows _ _ _ => exact .inl (covered_empty rfl)
    | noElements _ _ => exact .inl (covered_empty rfl)
    | nothing hg hl => exact .inr ⟨_, _, _, _, rfl, hD, hp, rfl, hg, hl⟩
  | parameter _ _ h _ => exact .inl (covered_gives h)
  | refined _ _ hg _ _ h => exact .inl (covered_dependent (covered_gives hg) (covered_refined h))
  | probe => exact .inl fun _ hk => ⟨_, List.mem_cons_self, hk⟩
  | _ =>
    left
    first
      | exact covered_empty rfl
      | exact covered_one
      | (rename_i h; exact covered_forced h)
      | (rename_i h; exact covered_strictly h)
      | (rename_i h; exact covered_joined h)
      | (rename_i h
         exact covered_chosen h fun _ _ _ h => by cases h; exact covered_one)
      | (rename_i h; exact covered_headed h fun _ _ _ ⟨_, _, h⟩ => covered_each h)
      | (rename_i h; exact covered_owned h fun _ _ _ h => covered_sized h)
      | (rename_i h; exact covered_owned h fun _ _ _ h => covered_strictly h)
      | (rename_i h; exact covered_headed h fun _ _ _ ⟨_, _, _, _, h⟩ => covered_sized h)
      | (rename_i h
         exact covered_headed h fun _ _ _ ⟨_, _, h⟩ =>
           covered_owned h fun _ _ _ h => covered_strictly h)
      | (rename_i h
         exact covered_headed h fun _ _ _ ⟨_, _, _, _, e⟩ => e ▸ covered_one)
      | (rename_i h
         refine covered_headed h fun _ _ _ ⟨_, _, h⟩ => ?_
         split at h
         · exact covered_forced h
         · exact h.1 ▸ covered_empty rfl)

/-! ## The sources -/

theorem open_source {s : Site} {a : Analysis} (h : Derives P σ s a) : Open P σ s →
    ∀ k ∈ a.opened, ∃ i x D p, Analyzed P σ s (.given i x) ∧ P.definitionOf i = some D ∧
      D.parameters[x]? = some p ∧ k = keyOf i p ∧ σ k = none ∧ i.argument x = none ∧
      p.default = none ∧ p.list = false := by
  induction h with
  | mk hr hd ih =>
    intro hs k hk
    rcases covered hr with h | ⟨i, x, D, p, rfl, hD, hp, e, hg, hl⟩
    · obtain ⟨y, m, hy⟩ := h k hk
      obtain ⟨i, x, D, p, ha, h⟩ := ih y m (opens hr m) k hy
      exact ⟨i, x, D, p, .read ⟨hr, hd⟩ m ha, h⟩
    · rw [e] at hk
      obtain rfl : k = keyOf i p := hk
      obtain ⟨he, hq⟩ := hs i x rfl
      exact ⟨i, x, D, p, .self, hD, hp, rfl, hg, he, hq D p hD hp hg, hl⟩

theorem hard_source {s : Site} {a : Analysis} {r : Reason} (h : Derives P σ s a) (hh : r.Hard) :
    a.outcome = .veto r → ∃ t b rs, Demanded P σ s t ∧ Reads P σ t b rs ∧
      b.outcome = .veto r ∧ Source P σ t r ∧
      ∀ x ∈ rs, x.demanded → x.analysis.outcome ≠ .veto r := by
  induction h with
  | @mk s a rs hr hd ih =>
    intro ho
    by_cases hx : ∃ x ∈ rs, x.demanded ∧ x.analysis.outcome = .veto r
    · obtain ⟨x, m, d, hx⟩ := hx
      obtain ⟨t, b, rs', ht, h⟩ := ih x m hx
      exact ⟨t, b, rs', .read ⟨hr, hd⟩ m d ht, h⟩
    · have hn : ∀ x ∈ rs, x.demanded → x.analysis.outcome ≠ .veto r :=
        fun x m d e => hx ⟨x, m, d, e⟩
      rcases rule hr ho with h | ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, rfl, _⟩
      · cases h with
        | one m d e => exact (hn _ m d e).elim
        | missing _ _ => exact hh.elim
      · exact ⟨s, a, rs, .self, ⟨hr, hd⟩, ho, h, hn⟩
      · exact hh.elim

theorem lacking_source {s : Site} {a : Analysis} (h : Derives P σ s a) :
    Open P σ s → ∀ K, a.outcome = .veto (.missing K) → K.Nonempty ∧ ∀ k ∈ K, ∃ i x D p,
      Demanded P σ s (.given i x) ∧ P.definitionOf i = some D ∧ D.parameters[x]? = some p ∧
      k = keyOf i p ∧ σ k = none ∧ i.argument x = none ∧ p.default = none ∧ p.list = false := by
  induction h with
  | @mk s a rs hr hd ih =>
    intro hq K ho
    have step : ∀ x ∈ rs, x.demanded → ∀ K', x.analysis.outcome = .veto (.missing K') →
        K'.Nonempty ∧ ∀ k ∈ K', ∃ i x D p, Demanded P σ s (.given i x) ∧
          P.definitionOf i = some D ∧ D.parameters[x]? = some p ∧ k = keyOf i p ∧ σ k = none ∧
          i.argument x = none ∧ p.default = none ∧ p.list = false := by
      intro x m d K' hx
      obtain ⟨hn, hk⟩ := ih x m (opens hr m) K' hx
      refine ⟨hn, fun k hK => ?_⟩
      obtain ⟨i, y, D, p, ht, h⟩ := hk k hK
      exact ⟨i, y, D, p, .read ⟨hr, hd⟩ m d ht, h⟩
    rcases rule hr ho with h | ⟨h, _⟩ |
      ⟨i, x, D, p, rfl, hD, hp, e, hg, hl⟩
    · cases h with
      | one m d e => exact step _ m d K e
      | missing hm hk =>
        refine ⟨?_, fun k hK => ?_⟩
        · obtain ⟨x, m, d, K', e, hK⟩ := hm
          exact (step x m d K' e).1.mono hK
        · obtain ⟨x, m, d, K', e, hk'⟩ := hk k hK
          exact (step x m d K' e).2 k hk'
    · exact h.elim
    · cases e
      obtain ⟨he, hd'⟩ := hq i x rfl
      refine ⟨⟨_, rfl⟩, fun k hk => ?_⟩
      obtain rfl : k = keyOf i p := hk
      exact ⟨i, x, D, p, .self, hD, hp, rfl, hg, he, hd' D p hD hp hg, hl⟩

end Sources

variable (P : Program) (σ : Request)

theorem veto_source : VetoSource P σ := fun _ _ _ h e hr => Sources.hard_source h hr e

theorem missing_source : MissingSource P σ := fun _ _ K h hs e =>
  Sources.lacking_source h (fun i x e => (hs i x e).elim) K e

theorem open_required : OpenRequired P σ :=
  fun _ _ h hs => Sources.open_source h fun i x e => (hs i x e).elim

end Lemma.Meaning

