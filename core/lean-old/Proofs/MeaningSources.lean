import Specification.Guarantees

/-! The sources of vetoes and of keys that are waited for (`CORE.md` 12, theorem 5). -/

namespace Lemma.Meaning

namespace Sources

variable {P : Program} {σ : Request}

/-! ## What is passed on by a rule -/

/-- A read waits for a key, with what is wrong there. -/
def Waiting (rs : List Read) (n : Key × Lack) : Prop :=
  ∃ x ∈ rs, ∃ K, x.outcome = .waits K ∧ n ∈ K

/-- The veto of a read, or keys that reads wait for, with others. -/
inductive Passed (others : Key × Lack → Prop) (rs : List Read) : Outcome → Prop
  | veto {m x} : x ∈ rs → x.outcome = .veto m → Passed others rs (.veto m)
  | waits {N} : N.Nonempty ∨ (∃ x ∈ rs, ∃ K, x.outcome = .waits K ∧ K ⊆ N) →
      (∀ n ∈ N, others n ∨ Waiting rs n) → Passed others rs (.waits N)

/-- No read is a veto. -/
def Clean (rs : List Read) : Prop := ∀ x ∈ rs, ¬ x.outcome.IsVeto

theorem clean_nil : Clean [] := by intro x m; cases m

theorem clean_cons {x : Read} {rs : List Read} (hx : ¬ x.outcome.IsVeto) (h : Clean rs) :
    Clean (x :: rs) := by
  intro y m
  rcases List.mem_cons.mp m with rfl | m
  · exact hx
  · exact h y m

theorem clean_append {rs rs' : List Read} (h : Clean rs) (h' : Clean rs') : Clean (rs ++ rs') := by
  intro x m
  rcases List.mem_append.mp m with m | m
  · exact h x m
  · exact h' x m

theorem clean_value {s : Site} {v : Value} {rs : List Read} (h : Clean rs) :
    Clean (⟨s, .value v⟩ :: rs) :=
  clean_cons (by rintro ⟨m, e⟩; cases e) h

variable {others : Key × Lack → Prop}

theorem Waiting.mono {rs rs' : List Read} {n : Key × Lack} (h : Waiting rs n) (s : rs ⊆ rs') :
    Waiting rs' n := by
  obtain ⟨x, m, h⟩ := h
  exact ⟨x, s m, h⟩

theorem Passed.mono {rs rs' : List Read} {o : Outcome} (h : Passed others rs o) (s : rs ⊆ rs') :
    Passed others rs' o := by
  cases h with
  | veto m e => exact .veto (s m) e
  | waits hn hk =>
    refine .waits ?_ fun n m => (hk n m).imp id fun h => h.mono s
    rcases hn with hn | ⟨x, m, h⟩
    · exact .inl hn
    · exact .inr ⟨x, s m, h⟩

/-- A read without a value. -/
theorem Passed.one {rs : List Read} {o : Outcome} {x : Read} (m : x ∈ rs) (e : x.outcome = o)
    (hn : o.NoValue) : Passed others rs o := by
  cases o with
  | value v => exact absurd rfl (hn v)
  | veto c => exact .veto m e
  | waits N => exact .waits (.inr ⟨x, m, N, e, fun _ h => h⟩) fun n hn => .inr ⟨x, m, N, e, hn⟩

theorem passed_head {s : Site} {o : Outcome} {rs : List Read} (hn : o.NoValue) :
    Passed others (⟨s, o⟩ :: rs) o := .one List.mem_cons_self rfl hn

/-- All that reads wait for. -/
theorem passed_waited {rs : List Read} (h : ∃ N, .waits N ∈ outcomes rs) :
    Passed others rs (.waits (waited (outcomes rs))) := by
  refine .waits (.inr ?_) ?_
  · obtain ⟨N, m⟩ := h
    obtain ⟨x, mx, e⟩ := List.mem_map.mp m
    exact ⟨x, mx, N, e, fun n hn => ⟨N, m, hn⟩⟩
  · rintro n ⟨N, m, hn⟩
    obtain ⟨x, mx, e⟩ := List.mem_map.mp m
    exact .inr ⟨x, mx, N, e, hn⟩

/-- A walk that nothing stops reads all its sites. -/
theorem walk_all {stops : Outcome → Prop} {ss : List Site} {rs : List Read}
    (h : Walk stops ss rs) : (∀ r ∈ rs, ¬ stops r.outcome) → rs.map (·.site) = ss := by
  induction h with
  | done => exact fun _ => rfl
  | stop s => exact fun none => absurd s (none _ List.mem_cons_self)
  | go _ _ ih =>
    intro none
    rw [List.map_cons, ih fun r hr => none r (List.mem_cons_of_mem _ hr)]

/-- Reads of the sites of some elements, each with a value. -/
theorem read_values {α : Type} {f : α → Site} : ∀ {rs : List Read} {ls : List α}
    {vs : List Value}, rs.map (·.site) = ls.map f → outcomes rs = vs.map .value →
    (∀ r ∈ rs, Derives P σ r.site r.outcome) →
    List.Forall₂ (fun ℓ v => Derives P σ (f ℓ) (.value v)) ls vs
  | [], ls, vs, sites, values, _ => by
    cases ls with
    | cons => cases sites
    | nil =>
      cases vs with
      | cons => cases values
      | nil => exact .nil
  | r :: rs, ls, vs, sites, values, derived => by
    cases ls with
    | nil => cases sites
    | cons ℓ ls =>
      cases vs with
      | nil => cases values
      | cons v vs =>
        rw [List.map_cons, List.map_cons, List.cons.injEq] at sites
        unfold outcomes at values
        rw [List.map_cons, List.map_cons, List.cons.injEq] at values
        have head := derived r List.mem_cons_self
        rw [sites.1, values.1] at head
        exact .cons head
          (read_values sites.2 values.2 fun x hx => derived x (List.mem_cons_of_mem _ hx))

/-- A strict operator without a value passes on what it reads, or it reads a value of every site and
the veto or the wait is what its function gives of these. -/
theorem strictly_walked {ss : List Site} {f : List Value → Option Outcome} {o : Outcome}
    {rs : List Read} (h : Strictly ss f o rs) (hn : o.NoValue) :
    Passed others rs o ∨ Clean rs ∧
      ∃ vs, rs.map (·.site) = ss ∧ outcomes rs = vs.map .value ∧ f vs = some o := by
  cases h with
  | mk walked hs =>
    generalize hq : outcomes rs = os at hs
    cases hs with
    | stop hm =>
      have m := List.mem_of_getLast? hm
      rw [← hq] at m
      obtain ⟨x, mx, e⟩ := List.mem_map.mp m
      exact .inl (.veto mx e)
    | waits _ hw =>
      subst hq
      exact .inl (passed_waited hw)
    | @value vs _ hf =>
      have clean : Clean rs := by
        rintro x m ⟨c, e⟩
        have m' : x.outcome ∈ outcomes rs := List.mem_map_of_mem m
        rw [hq, e] at m'
        obtain ⟨_, _, e'⟩ := List.mem_map.mp m'
        cases e'
      exact .inr ⟨clean, vs, walk_all walked clean, rfl, hf⟩

theorem strictly {ss : List Site} {f : List Value → Option Outcome} {o : Outcome} {rs : List Read}
    (h : Strictly ss f o rs) (hn : o.NoValue) :
    Passed others rs o ∨ Clean rs ∧ ∃ vs, f vs = some o :=
  (strictly_walked h hn).imp id fun ⟨clean, vs, _, _, given⟩ => ⟨clean, vs, given⟩

theorem joined {β : Bool} {ss : List Site} {o : Outcome} {rs : List Read} (h : Joined β ss o rs)
    (hn : o.NoValue) : Passed others rs o := by
  cases h with
  | mk _ _ hs =>
    generalize hq : outcomes rs = os at hs
    cases hs with
    | absorbed _ => exact absurd rfl (hn _)
    | all _ => exact absurd rfl (hn _)
    | waits _ hw =>
      subst hq
      exact passed_waited hw
    | @veto c before after _ _ e _ =>
      have m : Outcome.veto c ∈ outcomes rs := by
        rw [hq, e]
        exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨x, mx, e'⟩ := List.mem_map.mp m
      exact .veto mx e'

theorem headed {s : Site} {rest : Value → Outcome → List Read → Prop} {o : Outcome}
    {rs : List Read} (h : Headed s rest o rs) (hn : o.NoValue) :
    Passed others rs o ∨ ∃ v rs', rest v o rs' ∧ rs' ⊆ rs ∧ (Clean rs' → Clean rs) := by
  cases h with
  | value h => exact .inr ⟨_, _, h, fun _ m => List.mem_cons_of_mem _ m, clean_value⟩
  | without _ => exact .inl (passed_head hn)

theorem chosen {last : Outcome → List Read → Prop} {cs : List (Site × Site)} {o : Outcome}
    {rs : List Read} (h : Chosen last cs o rs) (hn : o.NoValue) :
    Passed others rs o ∨ ∃ rs', last o rs' ∧ rs' ⊆ rs ∧ (Clean rs' → Clean rs) := by
  induction h with
  | last h => exact .inr ⟨_, h, fun _ m => m, id⟩
  | yes => exact .inl (.one (List.mem_cons_of_mem _ List.mem_cons_self) rfl hn)
  | no _ ih =>
    rcases ih hn with h | ⟨rs', h, s, k⟩
    · exact .inl (h.mono fun _ m => List.mem_cons_of_mem _ m)
    · exact .inr ⟨rs', h, fun _ m => List.mem_cons_of_mem _ (s m), fun c => clean_value (k c)⟩
  | stops _ => exact .inl (passed_head hn)

/-- A strict operator that gives nothing of values passes on what is read without a value. -/
theorem unread {os : List Outcome} {o : Outcome} {rs : List Read}
    (h : Strict (fun _ => none) os o) (hr : ∀ a ∈ os, a.NoValue → ∃ x ∈ rs, x.outcome = a) :
    Passed others rs o := by
  cases h with
  | stop hm =>
    obtain ⟨x, mx, e⟩ := hr _ (List.mem_of_getLast? hm) fun v e => by cases e
    exact .veto mx e
  | waits _ hw =>
    refine .waits (.inr ?_) ?_
    · obtain ⟨N, m⟩ := hw
      obtain ⟨x, mx, e⟩ := hr _ m fun v e => by cases e
      exact ⟨x, mx, N, e, fun n hn => ⟨N, m, hn⟩⟩
    · rintro n ⟨N, m, hn⟩
      obtain ⟨x, mx, e⟩ := hr _ m fun v e => by cases e
      exact .inr ⟨x, mx, N, e, hn⟩
  | value hf => cases hf

/-- What a forced thunk gives without a value is read. -/
theorem forced_read {ℓ : Thunk} {o : Outcome} {rs : List Read} (h : Forced ℓ o rs)
    (hn : o.NoValue) : ∃ x ∈ rs, x.outcome = o := by
  cases h with
  | ready => exact absurd rfl (hn _)
  | term => exact ⟨_, List.mem_cons_self, rfl⟩

theorem forced_all_read {ℓs : List Thunk} {os : List Outcome} {rs : List Read}
    (h : ForcedAll ℓs os rs) : ∀ a ∈ os, a.NoValue → ∃ x ∈ rs, x.outcome = a := by
  induction h with
  | done => intro a m; cases m
  | stop hf =>
    intro a m hn
    obtain rfl := List.mem_singleton.mp m
    exact forced_read hf hn
  | go _ hf _ ih =>
    intro a m hn
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨x, mx, e⟩ := forced_read hf hn
      exact ⟨x, List.mem_append_left _ mx, e⟩
    · obtain ⟨x, mx, e⟩ := ih a m hn
      exact ⟨x, List.mem_append_right _ mx, e⟩

/-- Thunks that are forced and give no veto read none. -/
theorem forced_all_clean {ℓs : List Thunk} {os : List Outcome} {rs : List Read}
    (h : ForcedAll ℓs os rs) (hv : ∀ a ∈ os, ¬ a.IsVeto) : Clean rs := by
  have one : ∀ {ℓ : Thunk} {o : Outcome} {rs : List Read}, Forced ℓ o rs → ¬ o.IsVeto →
      Clean rs := by
    intro ℓ o rs h hn
    cases h with
    | ready => exact clean_nil
    | term => exact clean_cons hn clean_nil
  induction h with
  | done => exact clean_nil
  | stop hf => exact one hf (hv _ List.mem_cons_self)
  | go hn hf _ ih =>
    exact clean_append (one hf hn) (ih fun a m => hv a (List.mem_cons_of_mem _ m))

theorem sized {F : Nat} {W : List (Nat × Thunk)} {us : List Nat}
    {f : (Nat → Except Cause ℚ) → Option Outcome} {o : Outcome} {rs : List Read}
    (h : Sized P F W us f o rs) (hn : o.NoValue) :
    Passed others rs o ∨ Clean rs ∧ ∃ units values, f (P.scale F units values) = some o := by
  cases h with
  | unowned _ hf hs => exact .inl (unread hs (forced_all_read hf))
  | scales _ hf _ hs =>
    rcases strictly hs hn with h | ⟨k, vs, h⟩
    · exact .inl (h.mono (List.subset_append_right _ _))
    · refine .inr ⟨clean_append (forced_all_clean hf ?_) k, _, _, h⟩
      intro a m
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp m
      rintro ⟨c, e⟩
      cases e

theorem forced {ℓ : Thunk} {o : Outcome} {rs : List Read} (h : Forced ℓ o rs) (hn : o.NoValue) :
    Passed others rs o := by
  cases h with
  | ready => exact absurd rfl (hn _)
  | term => exact passed_head hn

/-! ## The checks of predicates -/

/-- What a check is of the outcome of its condition. -/
theorem check_cases {refusal : Nat → Outcome} {m : Nat} {o o' : Outcome}
    (h : check refusal m o = o') : o = o' ∨ o = .value (.boolean false) ∧ refusal m = o' := by
  unfold check at h
  split at h
  · exact .inr ⟨rfl, h⟩
  · exact .inl h

theorem check_veto {refusal : Nat → Outcome} {m : Nat} {o : Outcome} (h : o.IsVeto) :
    (check refusal m o).IsVeto := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, rfl⟩

theorem checked_last {i : Instance} {refusal : Nat → Outcome} {v : Value} {cs : List Predicate}
    {os : List Outcome} {rs : List Read} (h : Checked i refusal v cs os rs) {m : Cause}
    (e : os.getLast? = some (.veto m)) :
    Passed others rs (.veto m) ∨ Clean rs ∧ ∃ c ∈ cs, refusal c.message = .veto m := by
  induction h with
  | done => cases e
  | stop _ =>
    rcases check_cases (Option.some.inj e) with rfl | ⟨rfl, e'⟩
    · exact .inl (.veto List.mem_cons_self rfl)
    · exact .inr ⟨clean_value clean_nil, _, List.mem_cons_self, e'⟩
  | @go c cs o os rs hc _ ih =>
    cases os with
    | nil => exact absurd ⟨m, Option.some.inj e⟩ hc
    | cons o' os =>
      rw [List.getLast?_cons_cons] at e
      rcases ih e with h | ⟨k, c', mc, e⟩
      · exact .inl (h.mono fun _ m => List.mem_cons_of_mem _ m)
      · exact .inr ⟨clean_cons (fun h => hc (check_veto h)) k, c', List.mem_cons_of_mem _ mc, e⟩

/-- The read and the predicate of a check. -/
theorem checked_read {i : Instance} {refusal : Nat → Outcome} {v : Value} {cs : List Predicate}
    {os : List Outcome} {rs : List Read} (h : Checked i refusal v cs os rs) {o : Outcome}
    (m : o ∈ os) : ∃ c ∈ cs, ∃ x ∈ rs, x.site = .term (.mk i [.ready v]) c.condition ∧
      check refusal c.message x.outcome = o := by
  induction h with
  | done => cases m
  | stop _ =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl⟩
  | go _ _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨c, mc, x, mx, h⟩ := ih m
      exact ⟨c, List.mem_cons_of_mem _ mc, x, List.mem_cons_of_mem _ mx, h⟩

/-- A value that is refined, where a predicate that refuses it makes it wait for others. -/
theorem refined {i : Instance} {refusal : Nat → Outcome} {cs : List Predicate} {v : Value}
    {o : Outcome} {rs : List Read} (h : Refined i refusal cs v o rs) (hn : o.NoValue)
    (ho : ∀ c ∈ cs, ∀ x ∈ rs, x.site = .term (.mk i [.ready v]) c.condition →
      x.outcome = .value (.boolean false) → ∀ N, refusal c.message = .waits N →
      N.Nonempty ∧ ∀ n ∈ N, others n) :
    Passed others rs o ∨ Clean rs ∧ ∃ c ∈ cs, ∃ m, refusal c.message = .veto m ∧ o = .veto m := by
  cases h with
  | mk hc hs =>
    cases hs with
    | stop e =>
      rcases checked_last hc e with h | ⟨k, c, mc, e⟩
      · exact .inl h
      · exact .inr ⟨k, c, mc, _, e, rfl⟩
    | waits _ hw =>
      refine .inl (.waits ?_ ?_)
      · obtain ⟨N, m⟩ := hw
        obtain ⟨c, mc, x, mx, hx, e⟩ := checked_read hc m
        rcases check_cases e with e | ⟨e, e'⟩
        · exact .inr ⟨x, mx, N, e, fun n hn => ⟨N, m, hn⟩⟩
        · obtain ⟨n, hn⟩ := (ho c mc x mx hx e N e').1
          exact .inl ⟨n, N, m, hn⟩
      · rintro n ⟨N, m, hn⟩
        obtain ⟨c, mc, x, mx, hx, e⟩ := checked_read hc m
        rcases check_cases e with e | ⟨e, e'⟩
        · exact .inr ⟨x, mx, N, e, hn⟩
        · exact .inl ((ho c mc x mx hx e N e').2 n hn)
    | value e =>
      cases e
      exact absurd rfl (hn v)

/-! ## The vetoes of primitives -/

/-- An outcome does not wait, and if it is a veto, then with one of these causes. -/
def Vetoes (l : List Cause) (o : Outcome) : Prop := o.NoValue → ∃ m ∈ l, o = .veto m

theorem vetoes_value {l : List Cause} {v : Value} : Vetoes l (.value v) :=
  fun h => absurd rfl (h v)

theorem vetoes_holds {l : List Cause} {b : Prop} [Decidable b] : Vetoes l (holds b) := vetoes_value

theorem vetoes_veto {l : List Cause} {m : Cause} (h : m ∈ l) : Vetoes l (.veto m) :=
  fun _ => ⟨m, h, rfl⟩

theorem Vetoes.mono {l l' : List Cause} {o : Outcome} (h : Vetoes l o) (s : l ⊆ l') : Vetoes l' o := by
  intro hn
  obtain ⟨m, hm, e⟩ := h hn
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

theorem covers_index {op : Operator} {vs : List Value} (other : op ≠ .entry) :
    Covers op (applyIndex op vs) := by
  unfold applyIndex
  split
  · exact absurd rfl other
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

theorem covers_apply {δ : Precision} {op : Operator} {vs : List Value} (other : op ≠ .entry) :
    Covers op (apply δ op vs) :=
  covers_or (covers_or covers_approximate (covers_or covers_dates covers_plain))
    (covers_index other)

theorem covers_applied {δ : Precision} {op : Operator} {vs : List Value} (other : op ≠ .entry) :
    Covers op (applied δ op vs) := by
  unfold applied
  split
  · exact covers_apply nofun
  · exact covers_apply nofun
  · exact covers_apply other

/-- Without a value, `entry` is the veto that the key contains no value, of an instance and values
whose key has a part that contains none. -/
theorem entry_vetoed {δ : Precision} {vs : List Value} {o : Outcome}
    (h : apply δ .entry vs = some o) (hn : o.NoValue) :
    o = .veto .emptyKey ∧ ∃ i rest key, vs = .instance i :: rest ∧ rest.mapM part = some key ∧
      ∃ x ∈ key, x.Empty := by
  have others : Covers .entry ((applyApproximate δ .entry vs).or
      ((applyDates .entry vs).or (applyPlain .entry vs))) :=
    covers_or covers_approximate (covers_or covers_dates covers_plain)
  unfold apply at h
  cases found : (applyApproximate δ .entry vs).or
      ((applyDates .entry vs).or (applyPlain .entry vs)) with
  | some o' =>
    rw [found] at h
    cases h
    obtain ⟨_, impossible, -⟩ := others _ found hn
    cases impossible
  | none =>
    rw [found, Option.none_or] at h
    unfold applyIndex at h
    split at h
    · obtain ⟨key, made, e⟩ := Option.map_eq_some_iff.mp h
      unfold entryOut at e
      split at e
      · rename_i empty
        exact ⟨e.symm, _, _, key, rfl, made, empty⟩
      · exact absurd e.symm (hn _)
    all_goals contradiction

theorem covers_measured {op : Operator} {X : MeasureOf} {W : List (Nat × Thunk)}
    {o : Option Outcome} (h : Covers op o) : Covers op (measured X W o) := by
  unfold measured
  split
  · exact covers_some vetoes_value
  · exact h
  · exact covers_none

theorem covers_wrapped {δ : Precision} {Φ : Frame} {op : Operator} {X : MeasureOf}
    {η : List (Nat × Taken Term)} {vs : List Value} (other : op ≠ .entry) :
    Covers op (wrapped δ Φ op X η vs) := by
  unfold wrapped
  cases Φ.taken vs η with
  | none => exact covers_none
  | some W => exact covers_measured (covers_applied other)

theorem covers_fold {δ : Precision} {op : Operator} (other : op ≠ .entry) (vs : List Value) :
    ∀ a, Covers op (fold δ op a vs) := by
  induction vs with
  | nil => intro a; exact covers_some vetoes_value
  | cons v vs ih =>
    intro a
    unfold fold
    split
    · exact ih _
    · exact covers_apply other

theorem Covers.causes {op : Operator} {o : Option Outcome} (h : Covers op o) {o' : Outcome}
    (e : o = some o') (hn : o'.NoValue) : ∃ m ∈ causes op, o' = .veto m := h _ e hn

theorem covers_summed {δ : Precision} {Φ : Frame} {F : Nat} {η : List (Nat × Taken Term)}
    {vs : List Value} : Covers .add (summed δ Φ F η vs) := by
  unfold summed
  cases Φ.taken [] η with
  | none => exact covers_none
  | some W => exact covers_measured (covers_fold (op := .add) nofun _ _)

/-- The causes of the vetoes of a number in a unit, or of a magnitude. -/
abbrev unitCauses : List Cause := [.beyondExact, .scaleNotPositive]

theorem powered_error {l : List (ℚ × Int)} {m : Cause} :
    ∀ {s : ℚ}, powered s l = .error m → m = .beyondExact := by
  induction l with
  | nil => intro s h; cases h
  | cons x l ih =>
    intro s h
    rw [powered] at h
    split at h
    · exact ih h
    · cases h; rfl

theorem scale_error {F : Nat} {units : List (Nat × Nat)} {values : List Value} {u : Nat}
    {m : Cause} (h : P.scale F units values u = .error m) : m ∈ unitCauses := by
  unfold Program.scale at h
  split at h
  · cases h
  · split at h
    · obtain rfl := powered_error h
      simp
    · cases h
      simp

theorem vetoes_onScale {l : List Cause} {s : Except Cause ℚ} {f : ℚ → Outcome}
    (hs : ∀ m, s = .error m → m ∈ l) (hf : ∀ q, Vetoes l (f q)) : Vetoes l (onScale s f) := by
  cases s with
  | ok q => exact hf q
  | error m => exact vetoes_veto (hs m rfl)

theorem vetoes_inUnit {X : MeasureOf} {W : List (Nat × Thunk)} {n q : ℚ} :
    Vetoes unitCauses (inUnit X W n q) := by
  unfold inUnit
  repeat' split
  all_goals first
    | exact vetoes_value
    | exact vetoes_veto (by simp)

theorem vetoes_magnitudeIn {n q : ℚ} : Vetoes unitCauses (magnitudeIn n q) := by
  unfold magnitudeIn
  repeat' split
  all_goals first
    | exact vetoes_value
    | exact vetoes_veto (by simp)

/-- The causes of the vetoes of a request value. -/
abbrev givenCauses : List Cause := [.beyondExact, .scaleNotPositive, .noOrdering]

theorem vetoes_itemOut {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} (hs : ∀ u m, scale u = .error m → m ∈ unitCauses)
    (g : GivenItem) : Vetoes givenCauses (itemOut offset F W scale g) := by
  induction g with
  | value v => exact vetoes_value
  | magnitude n u =>
    exact (vetoes_onScale (hs u) fun _ => vetoes_inUnit).mono (by simp)
  | date d written => exact vetoes_value
  | time t written => exact vetoes_value
  | range a b ha hb =>
    rw [itemOut]
    generalize itemOut offset F W scale a = x at ha ⊢
    generalize itemOut offset F W scale b = y at hb ⊢
    cases x with
    | veto m => exact ha
    | waits N => exact ha
    | value v =>
      cases y with
      | veto m => exact hb
      | waits N => exact hb
      | value v' => exact vetoes_ranged.mono (by simp)

theorem vetoes_listOf {l : List Cause} (os : List Outcome) (h : ∀ o ∈ os, Vetoes l o) :
    Vetoes l (listOf os) := by
  induction os with
  | nil => exact vetoes_value
  | cons o os ih =>
    cases o with
    | veto m => exact h _ List.mem_cons_self
    | waits N => exact h _ List.mem_cons_self
    | value v =>
      rw [listOf]
      split
      · exact vetoes_value
      · exact ih fun o m => h o (List.mem_cons_of_mem _ m)

theorem vetoes_givenOut {offset : Int} {F : Nat} {W : List (Nat × Thunk)}
    {scale : Nat → Except Cause ℚ} (hs : ∀ u m, scale u = .error m → m ∈ unitCauses) {g : Given}
    {o : Outcome} (h : givenOut offset F W scale g = some o) : Vetoes givenCauses o := by
  cases g with
  | item i => cases h; exact vetoes_itemOut hs i
  | list items =>
    cases h
    refine vetoes_listOf _ fun o m => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp m
    exact vetoes_itemOut hs i
  | rows n => cases h
  | invalid => cases h

/-! ## The request values that are read -/

/-- A request value that is read is of a parameter that nothing binds, and that has no default when
the request does not give it. -/
def Open (P : Program) (σ : Request) (s : Site) : Prop := ∀ i x, s = .given i x →
  i.argument x = none ∧ ∀ D p, P.definitionOf i = some D → D.parameters[x]? = some p →
    σ (keyOf i p) = none → p.default = none

/-- A request value is read by its parameter. -/
def OpenFor (P : Program) (σ : Request) (s r : Site) : Prop :=
  Open P σ r ∧ ∀ i x, r = .given i x → s = .parameter i x

/-- A site that is no request value. -/
theorem openFor_other {s r : Site} (h : ∀ i x, r ≠ .given i x) : OpenFor P σ s r :=
  ⟨fun i x e => absurd e (h i x), fun i x e => absurd e (h i x)⟩

/-- The reads are of terms. -/
def Terms (rs : List Read) : Prop := ∀ x ∈ rs, ∃ Φ t, x.site = .term Φ t

theorem terms_nil : Terms [] := by intro x m; cases m

theorem terms_cons {Φ : Frame} {t : Term} {a : Outcome} {rs : List Read}
    (h : Terms rs) : Terms (⟨.term Φ t, a⟩ :: rs) := by
  intro x m
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨Φ, t, rfl⟩
  · exact h x m

theorem terms_one {Φ : Frame} {t : Term} {a : Outcome} :
    Terms [⟨.term Φ t, a⟩] := terms_cons terms_nil

theorem terms_append {rs rs' : List Read} (h : Terms rs) (h' : Terms rs') : Terms (rs ++ rs') := by
  intro x m
  rcases List.mem_append.mp m with m | m
  · exact h x m
  · exact h' x m

theorem terms_walk {stops : Outcome → Prop} {ss : List Site} {rs : List Read}
    (h : Walk stops ss rs) (hs : ∀ s ∈ ss, ∃ Φ t, s = .term Φ t) : Terms rs := by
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
    {f : List Value → Option Outcome} {a : Outcome} {rs : List Read}
    (h : Strictly (l.map fun x => .term (g x) (t x)) f a rs) : Terms rs := by
  cases h with
  | mk hw _ => exact terms_walk hw (sites_map fun x => ⟨_, _, rfl⟩)

theorem terms_joined {α : Type} {β : Bool} {l : List α} {g : α → Frame} {t : α → Term}
    {a : Outcome} {rs : List Read}
    (h : Joined β (l.map fun x => .term (g x) (t x)) a rs) : Terms rs := by
  cases h with
  | mk hw _ _ => exact terms_walk hw (sites_map fun x => ⟨_, _, rfl⟩)

theorem terms_headed {Φ : Frame} {t : Term} {rest : Value → Outcome → List Read → Prop}
    {a : Outcome} {rs : List Read} (h : Headed (.term Φ t) rest a rs)
    (hr : ∀ v b rs', rest v b rs' → Terms rs') : Terms rs := by
  cases h with
  | value h => exact terms_cons (hr _ _ _ h)
  | without _ => exact terms_one

theorem terms_forced {ℓ : Thunk} {a : Outcome} {rs : List Read} (h : Forced ℓ a rs) : Terms rs := by
  cases h with
  | ready => exact terms_nil
  | term => exact terms_one

theorem terms_forced_all {ℓs : List Thunk} {os : List Outcome} {rs : List Read}
    (h : ForcedAll ℓs os rs) : Terms rs := by
  induction h with
  | done => exact terms_nil
  | stop hf => exact terms_forced hf
  | go _ hf _ ih => exact terms_append (terms_forced hf) ih

theorem terms_sized {F : Nat} {W : List (Nat × Thunk)} {us : List Nat}
    {f : (Nat → Except Cause ℚ) → Option Outcome} {a : Outcome} {rs : List Read}
    (h : Sized P F W us f a rs) : Terms rs := by
  cases h with
  | unowned _ hf _ => exact terms_forced_all hf
  | scales _ hf _ h => exact terms_append (terms_forced_all hf) (terms_strictly h)

theorem terms_chosen {last : Outcome → List Read → Prop} {cs : List (Site × Site)} {a : Outcome}
    {rs : List Read} (h : Chosen last cs a rs)
    (hs : ∀ c ∈ cs, (∃ Φ t, c.1 = .term Φ t) ∧ ∃ Φ t, c.2 = .term Φ t)
    (hl : ∀ a rs, last a rs → Terms rs) : Terms rs := by
  induction h with
  | last h => exact hl _ _ h
  | yes =>
    obtain ⟨⟨_, _, h⟩, ⟨_, _, h'⟩⟩ := hs _ List.mem_cons_self
    cases h; cases h'
    exact terms_cons terms_one
  | no _ ih =>
    obtain ⟨⟨_, _, h⟩, _⟩ := hs _ List.mem_cons_self
    cases h
    exact terms_cons (ih fun c m => hs c (List.mem_cons_of_mem _ m))
  | stops _ =>
    obtain ⟨⟨_, _, h⟩, _⟩ := hs _ List.mem_cons_self
    cases h
    exact terms_one

theorem terms_checked {i : Instance} {refusal : Nat → Outcome} {v : Value} {cs : List Predicate}
    {os : List Outcome} {rs : List Read} (h : Checked i refusal v cs os rs) : Terms rs := by
  induction h with
  | done => exact terms_nil
  | stop _ => exact terms_one
  | go _ _ ih => exact terms_cons ih

theorem terms_refined {i : Instance} {refusal : Nat → Outcome} {cs : List Predicate} {v : Value}
    {a : Outcome} {rs : List Read} (h : Refined i refusal cs v a rs) : Terms rs := by
  cases h with
  | mk h _ => exact terms_checked h

theorem terms_each {Φ : Frame} {b : Term} {ls : List Thunk} {op : ListOperator} {a : Outcome}
    {rs : List Read} (h : Each' P Φ b ls op a rs) : Terms rs := by
  cases h with
  | map => exact terms_nil
  | collect _ h => exact terms_strictly h
  | find h =>
    refine terms_chosen h (fun c m => ?_) fun _ _ ⟨_, e⟩ => e ▸ terms_nil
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

theorem Terms.opens {rs : List Read} (h : Terms rs) {s : Site} {x : Read} (m : x ∈ rs) :
    OpenFor P σ s x.site := by
  obtain ⟨Φ, t, e⟩ := h x m
  exact openFor_other fun i y e' => by rw [e] at e'; cases e'

theorem opens_gives {i : Instance} {x : Nat} {p : Parameter} {D : Definition}
    {refusal : Nat → Outcome} {a : Outcome} {rs : List Read} (hD : P.definitionOf i = some D)
    (hp : D.parameters[x]? = some p) (h : Gives' σ i x p refusal a rs) {y : Read} (m : y ∈ rs) :
    OpenFor P σ (.parameter i x) y.site := by
  cases h with
  | argument _ => exact terms_one.opens m
  | request he hg =>
    obtain rfl := List.mem_singleton.mp m
    refine ⟨fun j z e => ?_, fun j z e => by cases e; rfl⟩
    cases e
    refine ⟨he, fun D' p' hD' hp' hn => ?_⟩
    rw [hD] at hD'; cases hD'
    rw [hp] at hp'; cases hp'
    rw [keyOf, hg] at hn
    cases hn
  | default _ _ _ => exact terms_one.opens m
  | nothing he hg hd =>
    obtain rfl := List.mem_singleton.mp m
    refine ⟨fun j z e => ?_, fun j z e => by cases e; rfl⟩
    cases e
    refine ⟨he, fun D' p' hD' hp' hn => ?_⟩
    rw [hD] at hD'; cases hD'
    rw [hp] at hp'; cases hp'
    exact hd

/-- What a rule reads. -/
theorem opens {s : Site} {a : Outcome} {rs : List Read} (h : Rule P σ s a rs) {x : Read}
    (m : x ∈ rs) : OpenFor P σ s x.site := by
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
  | veto => cases m
  | binder _ h => exact (terms_forced h).opens m
  | read _ =>
    obtain rfl := List.mem_singleton.mp m
    exact openFor_other fun _ _ e => by cases e
  | result _ _ _ => exact terms_one.opens m
  | implicit _ => exact terms_one.opens m
  | rootBinding _ _ => exact terms_one.opens m
  | parameter hD hp h _ => exact opens_gives hD hp h m
  | refined hD hp hg _ h =>
    rcases List.mem_append.mp m with m | m
    · exact opens_gives hD hp hg m
    · exact (terms_refined h).opens m
  | given _ _ h =>
    cases h with
    | plain _ _ _ _ => cases m
    | measures _ _ _ h => exact (terms_sized h).opens m
    | rows _ _ _ => cases m
    | invalid _ => cases m
    | noElements _ _ => cases m
    | nothing _ _ => cases m
  | project h =>
    cases h with
    | value h =>
      obtain ⟨i, s, -, hs, rfl⟩ := h
      rcases List.mem_cons.mp m with rfl | m
      · exact openFor_other fun _ _ e => by cases e
      · obtain rfl := List.mem_singleton.mp m
        exact openFor_other (field_site hs)
    | without _ => exact terms_one.opens m
  | primitive h => exact (terms_strictly h).opens m
  | junction h => exact (terms_joined h).opens m
  | choose h =>
    refine (terms_chosen h (fun c m => ?_) ?_).opens m
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp m)
      exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
    · rintro _ _ ⟨⟩
      exact terms_one
  | probe => exact terms_one.opens m
  | each h => exact (terms_headed h fun _ _ _ ⟨_, _, h⟩ => terms_each h).opens m
  | «end» h =>
    refine (terms_headed h ?_).opens m
    rintro _ _ _ ⟨ls, _, h⟩
    split at h
    · exact terms_forced h
    · exact h.2 ▸ terms_nil
  | quantity h => exact (terms_sized h).opens m
  | magnitude h => exact (terms_headed h fun _ _ _ ⟨_, _, _, _, h⟩ => terms_sized h).opens m
  | measured h => exact (terms_strictly h).opens m
  | total h => exact (terms_headed h fun _ _ _ ⟨_, _, h⟩ => terms_strictly h).opens m

/-! ## The outcome of a rule without a value -/

/-- Without a value, an `entry` that reads a value of every operand is the veto that the key contains
no value, and its operands make such a key. -/
theorem entry_empty {δ : Precision} {Φ : Frame} {es : List Term} {vs : List Value} {o : Outcome}
    {rs : List Read} (given : applied δ .entry vs = some o) (hn : o.NoValue)
    (sites : rs.map (·.site) = es.map fun e => .term Φ e) (values : outcomes rs = vs.map .value)
    (hd : ∀ r ∈ rs, Derives P σ r.site r.outcome) :
    o = .veto .emptyKey ∧ EmptyEntry P σ Φ es := by
  have derived := read_values (f := fun e => Site.term Φ e) sites values hd
  change apply δ .entry (vs.map base) = some o at given
  obtain ⟨vetoed, i, rest, key, operands, made, empty⟩ := entry_vetoed given hn
  refine ⟨vetoed, ?_⟩
  cases derived with
  | nil => cases operands
  | @cons a v as vs first others =>
    rw [List.map_cons, List.cons.injEq] at operands
    obtain ⟨head, rfl⟩ := operands
    have owner : v = .instance i := by
      cases v <;> first
        | exact head
        | cases head
    exact ⟨a, as, i, vs, key, rfl, owner ▸ first, others, made, empty⟩

/-- What a rule gives without a value is passed on, or the site is a source of a veto and reads none. -/
def Sourced (P : Program) (σ : Request) (s : Site) (rs : List Read) (o : Outcome) : Prop :=
  Passed (fun n => Awaits P σ s n.1 n.2) rs o ∨ Clean rs ∧ ∃ m, o = .veto m ∧ Source P σ s m

/-- A list operator over its elements. -/
theorem each {Φ : Frame} {e b : Term} {ls : List Thunk} {op : ListOperator} {o : Outcome}
    {rs : List Read} (list : Derives P σ (.term Φ e) (.value (.list ls)))
    (hd : ∀ r ∈ rs, Derives P σ r.site r.outcome) (h : Each' P Φ b ls op o rs) (hn : o.NoValue) :
    Passed others rs o ∨ Clean rs ∧ ∃ m, o = .veto m ∧ Source P σ (.term Φ (.each op e b)) m := by
  cases h with
  | map => exact absurd rfl (hn _)
  | collect hop h =>
    rcases strictly_walked h hn with h | ⟨k, vs, sites, values, h⟩
    · exact .inl h
    have bodies := read_values (f := fun ℓ => .term (Φ.extend ℓ) b) sites values hd
    refine .inr ⟨k, ?_⟩
    rcases hop with rfl | ⟨d, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl | rfl
    · cases h; exact absurd rfl (hn _)
    · rw [collect, sorted] at h
      split at h
      · cases h; exact ⟨_, rfl, .sorted⟩
      · cases h; exact absurd rfl (hn _)
    · obtain ⟨m, hm, rfl⟩ := (covers_fold (op := .add) nofun vs _).causes h hn
      obtain rfl : m = .beyondExact := by simpa [causes] using hm
      exact ⟨_, rfl, .sum⟩
    · rw [collect] at h
      split at h
      · cases h; exact ⟨_, rfl, .product (by simp)⟩
      · obtain ⟨m, hm, rfl⟩ := (covers_fold (op := .multiply) nofun vs _).causes h hn
        obtain rfl : m = .beyondExact := by simpa [causes] using hm
        exact ⟨_, rfl, .product (by simp)⟩
    · rw [collect, uniqueOut] at h
      split at h
      · cases h; exact absurd rfl (hn _)
      · cases h; exact ⟨_, rfl, .unique⟩
    · rw [collect, indexOut] at h
      split at h
      · split at h
        · cases h; exact absurd rfl (hn _)
        · rename_i twice
          cases h; exact ⟨_, rfl, .duplicate list bodies twice⟩
      · cases h; exact ⟨_, rfl, .index⟩
  | find h =>
    rcases chosen h hn with h | ⟨_, ⟨rfl, rfl⟩, _, k⟩
    · exact .inl h
    · exact .inr ⟨k clean_nil, _, rfl, .unmatched⟩
  | quantifier h => exact .inl (joined h hn)

theorem gives_noValue {i : Instance} {x : Nat} {p : Parameter} {refusal : Nat → Outcome}
    {o : Outcome} {rs : List Read} (h : Gives' σ i x p refusal o rs) (hn : o.NoValue) :
    Passed others rs o := by
  cases h <;> exact passed_head hn

theorem gives_clean {i : Instance} {x : Nat} {p : Parameter} {refusal : Nat → Outcome} {v : Value}
    {rs : List Read} (h : Gives' σ i x p refusal (.value v) rs) : Clean rs := by
  cases h <;> exact clean_value clean_nil

/-- A refusal of what is no request value is a veto. -/
theorem program_refusal {i : Instance} {x : Nat} {p : Parameter} {D : Definition}
    {cs : List Predicate} {v : Value} {o : Outcome} {rs rs' : List Read}
    (hD : P.definitionOf i = some D) (hp : D.parameters[x]? = some p) (hc : cs = p.predicates)
    (hb : i.argument x ≠ none ∨ σ (keyOf i p) = none) (hk : Clean rs)
    (h : Refined i ofProgram cs v o rs') (hn : o.NoValue) :
    Sourced P σ (.parameter i x) (rs ++ rs') o := by
  subst hc
  rcases refined h hn (fun c _ x _ _ _ N e => by cases e) with h | ⟨k, c, mc, m, e, rfl⟩
  · exact .inl (h.mono (by simp))
  · cases e
    exact .inr ⟨clean_append hk k, _, rfl, .refuted hD hp mc hb⟩

/-- What a rule gives without a value. -/
theorem rule {s : Site} {o : Outcome} {rs : List Read} (h : Rule P σ s o rs)
    (hd : ∀ r ∈ rs, Derives P σ r.site r.outcome) (hq : o.IsVeto ∨ Open P σ s) (hn : o.NoValue) :
    Sourced P σ s rs o := by
  cases h with
  | boolean => exact absurd rfl (hn _)
  | number => exact absurd rfl (hn _)
  | ratio => exact absurd rfl (hn _)
  | text => exact absurd rfl (hn _)
  | date => exact absurd rfl (hn _)
  | time => exact absurd rfl (hn _)
  | instant => exact absurd rfl (hn _)
  | self _ => exact absurd rfl (hn _)
  | apply => exact absurd rfl (hn _)
  | list => exact absurd rfl (hn _)
  | veto => exact .inr ⟨clean_nil, _, rfl, .stated⟩
  | binder _ h => exact .inl (forced h hn)
  | read _ => exact .inl (passed_head hn)
  | result _ _ _ => exact .inl (passed_head hn)
  | implicit _ => exact .inl (passed_head hn)
  | rootBinding _ _ => exact .inl (passed_head hn)
  | parameter _ _ h _ => exact .inl (gives_noValue h hn)
  | @refined i D x p _ v _ rs rs' hD hp hg _ h =>
    cases hg with
    | argument he =>
      exact program_refusal hD hp rfl (.inl (by simp [he])) (clean_value clean_nil) h hn
    | request he hg =>
      have hv : Derives P σ (.given i x) (.value v) := hd _ List.mem_cons_self
      rcases refined (others := fun n => Awaits P σ (.parameter i x) n.1 n.2) h hn
        (fun c mc y my hy e N hN => by
          cases hN
          refine ⟨⟨_, rfl⟩, ?_⟩
          rintro _ rfl
          refine .refused hD hp he (by simp [keyOf, hg]) hv mc ?_
          rw [← hy, ← e]
          exact hd y (List.mem_cons_of_mem _ my)) with h | ⟨_, c, _, m, e, _⟩
      · exact .inl (h.mono (by simp))
      · cases e
    | default _ hg _ =>
      exact program_refusal hD hp rfl (.inr hg) (clean_value clean_nil) h hn
    | nothing _ hg _ =>
      exact program_refusal hD hp rfl (.inr hg) (clean_value clean_nil) h hn
  | given hD hp h =>
    cases h with
    | plain hg _ _ h =>
      obtain ⟨m, hm, rfl⟩ := vetoes_givenOut (fun _ _ e => by cases e) h hn
      exact .inr ⟨clean_nil, m, rfl, .given hD hp (by simp [keyOf, hg]) hm⟩
    | measures hg _ _ h =>
      rcases sized h hn with h | ⟨k, units, values, h⟩
      · exact .inl h
      obtain ⟨m, hm, rfl⟩ := vetoes_givenOut (fun _ _ e => scale_error e) h hn
      exact .inr ⟨k, m, rfl, .given hD hp (by simp [keyOf, hg]) hm⟩
    | rows _ _ _ => exact absurd rfl (hn _)
    | invalid hg =>
      refine .inl (.waits (.inl ⟨_, rfl⟩) ?_)
      rintro _ rfl
      rcases hq with ⟨_, e⟩ | hq
      · cases e
      · exact .inl (.shape hD hp (hq _ _ rfl).1 hg)
    | noElements _ _ => exact absurd rfl (hn _)
    | nothing hg hl =>
      refine .inl (.waits (.inl ⟨_, rfl⟩) ?_)
      rintro _ rfl
      rcases hq with ⟨_, e⟩ | hq
      · cases e
      · obtain ⟨he, hq⟩ := hq _ _ rfl
        exact .inl (.missing hD hp he hg (hq _ _ hD hp hg) hl)
  | project h =>
    rcases headed h hn with h | ⟨_, rs', ⟨_, _, _, _, rfl⟩, s, _⟩
    · exact .inl h
    · exact .inl (.one (s List.mem_cons_self) rfl hn)
  | @primitive Φ op es _ _ h =>
    rcases strictly_walked h hn with h | ⟨k, vs, sites, values, h⟩
    · exact .inl h
    by_cases entry : op = .entry
    · subst entry
      obtain ⟨rfl, empty⟩ := entry_empty h hn sites values hd
      exact .inr ⟨k, _, rfl, .empty empty⟩
    · obtain ⟨m, hm, rfl⟩ := (covers_applied entry).causes h hn
      exact .inr ⟨k, m, rfl, .primitive hm⟩
  | junction h => exact .inl (joined h hn)
  | choose h =>
    rcases chosen h hn with h | ⟨rs', h, s, _⟩
    · exact .inl h
    · cases h
      exact .inl (.one (s List.mem_cons_self) rfl hn)
  | @probe Φ e o =>
    cases o with
    | value v => exact absurd rfl (hn _)
    | veto m => exact absurd rfl (hn _)
    | waits N => exact .inl (passed_head hn)
  | each h =>
    cases h with
    | without _ => exact .inl (passed_head hn)
    | value h =>
      obtain ⟨ls, rfl, h⟩ := h
      rcases each (hd _ List.mem_cons_self) (fun r m => hd r (List.mem_cons_of_mem _ m)) h hn
        with h | ⟨k, h⟩
      · exact .inl (h.mono fun _ m => List.mem_cons_of_mem _ m)
      · exact .inr ⟨clean_value k, h⟩
  | «end» h =>
    rcases headed h hn with h | ⟨_, rs', ⟨ls, _, h⟩, s, k⟩
    · exact .inl h
    split at h
    · exact .inl ((forced h hn).mono s)
    · obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨k clean_nil, _, rfl, .end⟩
  | quantity h =>
    rcases sized h hn with h | ⟨k, units, values, h⟩
    · exact .inl h
    cases h
    obtain ⟨m, hm, e⟩ :=
      vetoes_onScale (fun _ e => scale_error e) (fun _ => vetoes_inUnit) hn
    exact .inr ⟨k, m, e, .quantity hm⟩
  | magnitude h =>
    rcases headed h hn with h | ⟨_, rs', ⟨q, X, W, _, h⟩, s, k⟩
    · exact .inl h
    rcases sized h hn with h | ⟨k', units, values, h⟩
    · exact .inl (h.mono s)
    cases h
    obtain ⟨m, hm, e⟩ :=
      vetoes_onScale (fun _ e => scale_error e) (fun _ => vetoes_magnitudeIn) hn
    exact .inr ⟨k k', m, e, .magnitude hm⟩
  | @measured Φ op es X η _ _ h =>
    rcases strictly_walked h hn with h | ⟨k, vs, sites, values, h⟩
    · exact .inl h
    by_cases entry : op = .entry
    · subst entry
      obtain ⟨W, -, made⟩ := Option.bind_eq_some_iff.mp h
      unfold Meaning.measured at made
      split at made
      · cases made
        exact absurd rfl (hn _)
      · rename_i given
        cases made
        obtain ⟨e, empty⟩ := entry_empty given hn sites values hd
        exact .inr ⟨k, _, e, .emptyMeasured empty⟩
      · cases made
    · obtain ⟨m, hm, rfl⟩ := (covers_wrapped entry).causes h hn
      exact .inr ⟨k, m, rfl, .measured hm⟩
  | total h =>
    rcases headed h hn with h | ⟨_, rs', ⟨ls, _, h⟩, s, k⟩
    · exact .inl h
    rcases strictly h hn with h | ⟨k', vs, h⟩
    · exact .inl (h.mono s)
    obtain ⟨m, hm, rfl⟩ := covers_summed.causes h hn
    obtain rfl : m = .beyondExact := by simpa [causes] using hm
    exact .inr ⟨k k', _, rfl, .total⟩

/-! ## The sources -/

theorem veto_source {s : Site} {o : Outcome} (h : Derives P σ s o) : ∀ m, o = .veto m →
    ∃ t rs, Demanded P σ s t ∧ Reads P σ t (.veto m) rs ∧ Source P σ t m ∧
      ∀ x ∈ rs, ¬ x.outcome.IsVeto := by
  induction h with
  | @mk s o rs hr hd ih =>
    rintro m rfl
    rcases rule hr hd (.inl ⟨m, rfl⟩) (fun v e => by cases e) with h | ⟨k, _, e, hs⟩
    · cases h with
      | veto mx e =>
        obtain ⟨t, rs', ht, h⟩ := ih _ mx m e
        exact ⟨t, rs', .read ⟨hr, hd⟩ mx ht, h⟩
    · cases e
      exact ⟨s, rs, .self, ⟨hr, hd⟩, hs, k⟩

theorem waits_source {s : Site} {o : Outcome} (h : Derives P σ s o) : Open P σ s →
    ∀ N, o = .waits N → N.Nonempty ∧ ∀ k l, (k, l) ∈ N →
      ∃ t, Demanded P σ s t ∧ Awaits P σ t k l := by
  induction h with
  | @mk s o rs hr hd ih =>
    rintro hq N rfl
    rcases rule hr hd (.inr hq) (fun v e => by cases e) with h | ⟨_, _, e, _⟩
    · cases h with
      | waits hn hk =>
        refine ⟨?_, fun k l hm => ?_⟩
        · rcases hn with hn | ⟨x, mx, K, e, hK⟩
          · exact hn
          · exact (ih x mx (opens hr mx).1 K e).1.mono hK
        · rcases hk _ hm with h | ⟨x, mx, K, e, hK⟩
          · exact ⟨s, .self, h⟩
          · obtain ⟨t, ht, h⟩ := (ih x mx (opens hr mx).1 K e).2 k l hK
            exact ⟨t, .read ⟨hr, hd⟩ mx ht, h⟩
    · cases e

end Sources

variable (P : Program) (σ : Request)

theorem veto_source : VetoSource P σ := fun _ m h => Sources.veto_source h m rfl

theorem waits_source : WaitsSource P σ :=
  fun _ N hs h => Sources.waits_source h (fun i x e => absurd e (hs i x)) N rfl

end Lemma.Meaning
