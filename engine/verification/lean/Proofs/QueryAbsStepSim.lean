module

public import Proofs.QueryAbsStep
public import Proofs.Veto

/-! The witnesses of the reads suffice for the
rules that the abstract step searches (`search` of `astep.rs`, the rules that are not list
operators and not folded strict makers).

- `MCov m M M' rs`: the memo `M'` holds, at each place read, a witness of the class (`WCov`) of the
  outcome that `M` holds there, keeping a boolean in the mode `cond`.
- `WitMemo`: every entry of `M'` at a place read is a witness of its rep.
- `witness_memo`: a memo whose reads are outcomes of places with exact records has such an `M'`,
  one witness per place (the memo is a function, so a place read twice has one witness).
- `step_cov`: every rule searched, over `M'`, reads the same places and gives an outcome of the
  class of the outcome over `M`, when the reads of a supplied value do (`QueryAbsStepSup`). -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide

variable {w : Late.World}

/-- The current witness classes suffice for inspection. In particular a
pending witness covers either Boolean, since these are rigid values. -/
theorem WCov.inspectVeto {o z : Outcome} (witness : WCov o z) :
    WCov o.inspectVeto z.inspectVeto := by
  cases witness with
  | same => exact .same
  | present _ pending =>
    apply WCov.present _ ((Outcome.inspectVeto_hasPresent _).mpr pending)
    by_cases h : o.AllFinal
    · obtain ⟨b, hb⟩ := o.vetoStatus_decided.mpr h
      exact .inr ⟨_, Outcome.inspectVeto_bool.mpr hb, .inl (rigid_bool b)⟩
    · rw [Outcome.inspectVeto_unresolved h]
      exact .inl fun v eq => h (eq.symm ▸ Outcome.allFinal_val v)
  | final no absent no' absent' =>
    rw [Outcome.inspectVeto_bool.mpr (Outcome.vetoStatus_true.mpr
      ⟨no, Outcome.allFinal_of_not_hasPresent absent⟩)]
    rw [Outcome.inspectVeto_bool.mpr (Outcome.vetoStatus_true.mpr
      ⟨no', Outcome.allFinal_of_not_hasPresent absent'⟩)]
    exact .same

/-! ## Memos of witnesses -/

/-- `M'` holds at each place of `rs` a witness of the class of the outcome of `M` there. -/
def MCov (m : Mode) (M M' : Memo) (rs : List Place) : Prop :=
  ∀ ρ ∈ rs, ∀ x, M ρ = some x → ∃ x', M' ρ = some x' ∧ WCov x x' ∧
    (m = .cond → ∀ b, x = .val (.bool b) → x' = x)

/-- Every entry of `M'` at a place of `rs` is a witness of the rep of the place. -/
def WitMemo (c : Ctx) (A : Place → ARec) (m : Mode) (rs : List Place) (M' : Memo) : Prop :=
  ∀ ρ ∈ rs, ∀ x', M' ρ = some x' → x' ∈ witnesses c ρ (A ρ).rep m

/-- **One witness per place**: a memo whose reads are outcomes of places with exact records has a
memo of witnesses that covers it. -/
theorem witness_memo (c : Ctx) (A : Place → ARec) (m : Mode) (hm : m ≠ .values) {M : Memo}
    {rs : List Place} (hV : Valid w M rs) (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (A ρ)) :
    ∃ M', MCov m M M' rs ∧ WitMemo c A m rs M' := by
  have key : ∀ ρ, ∃ y : Option Outcome,
      (ρ ∈ rs → ∀ x, M ρ = some x → ∃ x', y = some x' ∧ WCov x x' ∧
        (m = .cond → ∀ b, x = .val (.bool b) → x' = x)) ∧
      (ρ ∈ rs → ∀ x', y = some x' → x' ∈ witnesses c ρ (A ρ).rep m) := by
    intro ρ
    by_cases h : ρ ∈ rs ∧ ∃ x, M ρ = some x
    · obtain ⟨hρ, x, hx⟩ := h
      obtain ⟨o, ho, hc, hb⟩ := witness_cover (hA ρ hρ) (hV ρ hρ x hx) m (fun h => absurd h hm) c
      refine ⟨some o, fun _ x' hx' => ?_, fun _ x' hx' => ?_⟩
      · rw [hx] at hx'
        cases hx'
        exact ⟨o, rfl, hc, hb⟩
      · cases hx'
        exact ho
    · exact ⟨none, fun hρ x hx => absurd ⟨hρ, x, hx⟩ h, fun _ x' hx' => by cases hx'⟩
  choose M' hM' using key
  exact ⟨M', fun ρ hρ x hx => (hM' ρ).1 hρ x hx, fun ρ hρ x' hx' => (hM' ρ).2 hρ x' hx'⟩

/-! ## The classes -/

theorem wcov_inst {j : Instance} {x' : Outcome} (h : WCov (.val (.inst j)) x') :
    x' = .val (.inst j) := by
  cases h with
  | same => rfl
  | present hx _ =>
    rcases hx with hx | ⟨v, hv, hr⟩
    · exact absurd rfl (hx _)
    · cases hv
      rcases hr with hr | hr
      · exact absurd hr (inst_not_rigid j)
      · obtain ⟨ts, hts⟩ := hr
        simp [Value.asList?] at hts
  | final hx => exact absurd rfl (hx _)

theorem wcov_val_right {x : Outcome} {v : Value} (h : WCov x (.val v)) : x = .val v := by
  cases h with
  | same => rfl
  | present _ hp => exact absurd rfl (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp v)
  | final _ _ ho => exact absurd rfl (ho v)

theorem wcov_noValue {x x' : Outcome} (h : WCov x x') (hx : x.NoValue) : x'.NoValue := by
  cases h with
  | same => exact hx
  | present _ hp => exact Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp
  | final _ _ ho => exact ho

theorem wcov_present {x x' : Outcome} (h : WCov x x') (hx : x.HasPresent) : x'.HasPresent := by
  cases h with
  | same => exact hx
  | present _ hp => exact hp
  | final _ hxp => exact absurd hx hxp

theorem wcov_isBool {x x' : Outcome} (h : WCov x x')
    (hb : ∀ b, x = .val (.bool b) → x' = x) (b : Bool) : x.IsBool b = x'.IsBool b := by
  by_cases hx : ∃ b', x = .val (.bool b')
  · obtain ⟨b', hb'⟩ := hx
    rw [hb b' hb']
  · have h1 : x.IsBool b = false := by
      cases x with
      | val v =>
        cases v with
        | bool b' => exact absurd ⟨b', rfl⟩ hx
        | _ => rfl
      | violation => rfl
    rw [h1]
    cases h with
    | same => exact h1.symm
    | present _ hp => exact (noValue_isBool (Lemma.Ir.QuerySimStepBasic.hasPresent_noValue hp) b).symm
    | final _ _ ho => exact (noValue_isBool ho b).symm

theorem noValue_notVal {o : Outcome} (h : o.NoValue) : ¬ o.IsVal = true := by
  cases o with
  | val v => exact absurd rfl (h v)
  | violation => simp [Outcome.IsVal]

/-- A value stands only for itself or for a `present` witness. -/
theorem present_of_val {x x' : Outcome} (hh : WCov x x') (hx : x.IsVal = true)
    (hx' : x'.NoValue) : x'.HasPresent := by
  cases hh with
  | same => exact absurd hx (noValue_notVal hx')
  | present _ hp => exact hp
  | final hxn => exact absurd hx (noValue_notVal hxn)

theorem all_val_present {os os' : List Outcome} (hc : List.Forall₂ WCov os os')
    (hall : os.all Outcome.IsVal = true) {x' : Outcome} (hm : x' ∈ os') (hxn' : x'.NoValue) :
    x'.HasPresent := by
  induction hc with
  | nil => cases hm
  | cons hh _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rcases List.mem_cons.mp hm with rfl | hm
    · exact present_of_val hh hall.1 hxn'
    · exact ih hall.2 hm

/-- The violations of operands related by class are related by class. -/
theorem combined_cov {os os' : List Outcome} (hc : List.Forall₂ WCov os os') {o o' : Outcome}
    (ho : Outcome.combined os = some o) (ho' : Outcome.combined os' = some o') : WCov o o' := by
  have hon : o.NoValue := fun v hv => by
    subst hv
    obtain ⟨s, hs⟩ : ∃ s, s ∈ (Outcome.val v).sources := by
      obtain ⟨-, hne⟩ := violationOf_sources ho
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
      exact ⟨s, (combined_src ho).mpr (List.mem_flatMap.mp ((Sources.mem_dedup).mp hs))⟩
    simp [Outcome.sources] at hs
  have hon' : o'.NoValue := fun v hv => by
    subst hv
    obtain ⟨-, hne⟩ := violationOf_sources ho'
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    have := (combined_src ho').mpr (List.mem_flatMap.mp ((Sources.mem_dedup).mp hs))
    simp [Outcome.sources] at this
  by_cases hp' : o'.HasPresent
  · exact WCov.present (Or.inl hon) hp'
  · refine WCov.final hon ?_ hon' hp'
    rintro ⟨s, hs, hsp⟩
    obtain ⟨x, hx, hsx⟩ := (combined_src ho).mp hs
    obtain ⟨x', hx', hc'⟩ : ∃ x', x' ∈ os' ∧ WCov x x' := by
      have key : ∀ {os os' : List Outcome}, List.Forall₂ WCov os os' → x ∈ os →
          ∃ x', x' ∈ os' ∧ WCov x x' := by
        intro os os' h
        induction h with
        | nil => intro h; cases h
        | cons hh _ ih =>
          intro h
          rcases List.mem_cons.mp h with rfl | h
          · exact ⟨_, List.mem_cons_self, hh⟩
          · obtain ⟨x', h1, h2⟩ := ih h
            exact ⟨x', List.mem_cons_of_mem _ h1, h2⟩
      exact key hc hx
    obtain ⟨t, ht, htp⟩ := wcov_present hc' ⟨s, hsx, hsp⟩
    exact hp' ⟨t, (combined_src ho').mpr ⟨x', hx', ht⟩, htp⟩

theorem f2_isVal {os os' : List Outcome} (hc : List.Forall₂ WCov os os')
    (h : os'.all Outcome.IsVal = true) : os = os' := by
  induction hc with
  | nil => rfl
  | @cons x x' xs xs' hh _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases x' with
    | val v => rw [wcov_val_right hh, ih h2]
    | violation => simp [Outcome.IsVal] at h1

/-- **Strict operators** keep the class, when the operation gives rigid values or lists. -/
theorem strict_cov {os os' : List Outcome} (hc : List.Forall₂ WCov os os')
    {f : List Value → Option Outcome}
    (hf : ∀ vs v, f vs = some (.val v) → v.Rigid ∨ v.IsListLike) {o : Outcome}
    (ho : strict os f = some o) : ∃ o', strict os' f = some o' ∧ WCov o o' := by
  by_cases h' : os'.all Outcome.IsVal = true
  · rw [f2_isVal hc h'] at ho
    exact ⟨o, ho, WCov.same⟩
  · obtain ⟨o', ho', hon', hp'⟩ := combined_some h'
    have hs' : strict os' f = some o' := by
      unfold strict
      rw [ite_eq_right_of_eq_false _ _ (eq_false h')]
      exact ho'
    refine ⟨o', hs', ?_⟩
    by_cases h : os.all Outcome.IsVal = true
    · -- a value of an operand stands for a `present` witness
      have hp : o'.HasPresent := by
        obtain ⟨x', hx', hxn'⟩ := not_all_val h'
        exact hp'.mpr ⟨x', hx', all_val_present hc h hx' hxn'⟩
      unfold strict at ho
      rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at ho
      obtain ⟨vs, -, hfv⟩ := Option.bind_eq_some_iff.mp ho
      cases o with
      | val v => exact WCov.present (Or.inr ⟨v, rfl, hf vs v hfv⟩) hp
      | violation S hS => exact WCov.present (Or.inl (fun v h => by cases h)) hp
    · unfold strict at ho
      rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at ho
      exact combined_cov hc ho ho'

/-! ## Reads -/

theorem gets_cov {m : Mode} {M M' : Memo} {rs : List Place} (hC : MCov m M M' rs) :
    ∀ {ps : List Place} {os : List Outcome}, Gets M ps os → (∀ ρ ∈ ps, ρ ∈ rs) →
      ∃ os', Gets M' ps os' ∧ List.Forall₂ WCov os os' := by
  intro ps os h
  induction h with
  | nil => exact fun _ => ⟨[], Gets.nil, List.Forall₂.nil⟩
  | @cons π ps o os hh _ ih =>
    intro hs
    obtain ⟨x', hx', hc, -⟩ := hC π (hs π List.mem_cons_self) o hh
    obtain ⟨os', hg, hf⟩ := ih (fun ρ hρ => hs ρ (List.mem_cons_of_mem _ hρ))
    exact ⟨x' :: os', Gets.cons hx' hg, List.Forall₂.cons hc hf⟩

theorem forces_cov {m : Mode} {M M' : Memo} {rs : List Place} (hC : MCov m M M' rs)
    {t : Thunk} {rt : List Place} {o : Outcome} (h : Forces M t rt o) (hs : ∀ ρ ∈ rt, ρ ∈ rs) :
    ∃ o', Forces M' t rt o' ∧ WCov o o' := by
  cases h with
  | ready => exact ⟨_, Forces.ready, WCov.same⟩
  | pending hM =>
    obtain ⟨x', hx', hc, -⟩ := hC _ (hs _ List.mem_cons_self) _ hM
    exact ⟨x', Forces.pending hx', hc⟩

/-- The size place that a unit reads in the outcome of its instance place. -/
def sizeHead (n : Nat × Nat) : Outcome → List Place
  | .val (.inst j) => [⟨j.sizeFrame, .sizeOf n.1 n.2⟩]
  | _ => []

theorem sizePlaces_cons (n : Nat × Nat) (names : List (Nat × Nat)) (y : Outcome)
    (ys : List Outcome) : sizePlaces (n :: names) (y :: ys) = sizeHead n y ++ sizePlaces names ys := by
  cases y with
  | val v => cases v <;> rfl
  | violation => rfl

theorem sizeHead_cov {x x' : Outcome} (hh : WCov x x') (n : Nat × Nat) :
    sizeHead n x = sizeHead n x' := by
  by_cases hx : ∃ j, x = .val (.inst j)
  · obtain ⟨j, rfl⟩ := hx
    rw [wcov_inst hh]
  · have hx' : ¬ ∃ j, x' = .val (.inst j) := by
      rintro ⟨j, rfl⟩
      exact hx ⟨j, wcov_val_right hh⟩
    have h1 : ∀ y : Outcome, (¬ ∃ j, y = .val (.inst j)) → sizeHead n y = [] := by
      intro y hy
      cases y with
      | val v =>
        cases v with
        | inst j => exact absurd ⟨j, rfl⟩ hy
        | _ => rfl
      | violation => rfl
    rw [h1 x hx, h1 x' hx']

theorem sizePlaces_cov {os os' : List Outcome} (hc : List.Forall₂ WCov os os') :
    ∀ names : List (Nat × Nat), sizePlaces names os = sizePlaces names os' := by
  induction hc with
  | nil => intro names; cases names <;> rfl
  | cons hh _ ih =>
    intro names
    cases names with
    | nil => rfl
    | cons n names => rw [sizePlaces_cons, sizePlaces_cons, ih names, sizeHead_cov hh n]

theorem junction_reads_cov {M M' : Memo} {rs : List Place} (hC : MCov .cond M M' rs) {b : Bool} :
    ∀ {ps qs : List Place} {os : List Outcome}, GetJunction M b ps qs os →
      (∀ ρ ∈ qs, ρ ∈ rs) →
      ∃ os', GetJunction M' b ps qs os' ∧ List.Forall₂ WCov os os' ∧
        ∀ b', (os.any (Outcome.IsBool b') = os'.any (Outcome.IsBool b')) := by
  intro ps qs os h
  induction h with
  | nil => exact fun _ => ⟨[], GetJunction.nil, List.Forall₂.nil, fun _ => rfl⟩
  | @hit π ps o hM hd =>
    intro hs
    obtain ⟨x', hx', hc, hb⟩ := hC π (hs π List.mem_cons_self) o hM
    have hbb := wcov_isBool hc (hb rfl)
    refine ⟨[x'], GetJunction.hit hx' (by rw [← hbb]; exact hd), List.Forall₂.cons hc .nil,
      fun b' => by simp [hbb b']⟩
  | @next π ps qs o os hM hd _ ih =>
    intro hs
    obtain ⟨x', hx', hc, hb⟩ := hC π (hs π List.mem_cons_self) o hM
    have hbb := wcov_isBool hc (hb rfl)
    obtain ⟨os', hg, hf, ha⟩ := ih (fun ρ hρ => hs ρ (List.mem_cons_of_mem _ hρ))
    refine ⟨x' :: os', GetJunction.next hx' (by rw [← hbb]; exact hd) hg,
      List.Forall₂.cons hc hf, fun b' => ?_⟩
    simp only [List.any_cons, hbb b', ha b']

/-- **`and`, `or`**: the class of the junction is kept. -/
theorem junction_cov {os os' : List Outcome} (hc : List.Forall₂ WCov os os') {b : Bool}
    (ha : os.any (Outcome.IsBool b) = os'.any (Outcome.IsBool b)) {o : Outcome}
    (ho : junction b os = some o) : ∃ o', junction b os' = some o' ∧ WCov o o' := by
  unfold junction at ho ⊢
  by_cases h1 : os.any (Outcome.IsBool b) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at ho
    rw [ite_eq_left_of_eq_true _ _ (eq_true (ha ▸ h1))]
    exact ⟨o, ho, WCov.same⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at ho
    rw [ite_eq_right_of_eq_false _ _ (eq_false (ha ▸ h1))]
    by_cases h' : os'.all Outcome.IsVal = true
    · rw [f2_isVal hc h'] at ho
      rw [ite_eq_left_of_eq_true _ _ (eq_true h')]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h')] at ho
      exact ⟨o, ho, WCov.same⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h')]
      obtain ⟨o', ho', hon', hp'⟩ := combined_some h'
      refine ⟨o', ho', ?_⟩
      by_cases h : os.all Outcome.IsVal = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at ho
        cases ho
        have hp : o'.HasPresent := by
          obtain ⟨x', hx', hxn'⟩ := not_all_val h'
          exact hp'.mpr ⟨x', hx', all_val_present hc h hx' hxn'⟩
        exact WCov.present (Or.inr ⟨_, rfl, Or.inl (rigid_bool _)⟩) hp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)] at ho
        exact combined_cov hc ho ho'

/-- **`choose`**: the same conditions are read, and the class of the outcome is kept. -/
theorem chooses_cov {M M' : Memo} {rs : List Place} (hC : MCov .cond M M' rs) :
    ∀ {Φ : Frame} {bs : List (Expr × Expr)} {d : Expr} {qs : List Place} {o : Outcome},
      Chooses M Φ bs d qs o → (∀ ρ ∈ qs, ρ ∈ rs) →
      ∃ o', Chooses M' Φ bs d qs o' ∧ WCov o o' := by
  intro Φ bs d qs o h
  induction h with
  | default hM =>
    intro hs
    obtain ⟨x', hx', hc, -⟩ := hC _ (hs _ List.mem_cons_self) _ hM
    exact ⟨x', Chooses.default hx', hc⟩
  | isTrue hc hb =>
    intro hs
    obtain ⟨c', hc', -, hcb⟩ := hC _ (hs _ List.mem_cons_self) _ hc
    rw [hcb rfl true rfl] at hc'
    obtain ⟨x', hx', hcx, -⟩ := hC _ (hs _ (by simp)) _ hb
    exact ⟨x', Chooses.isTrue hc' hx', hcx⟩
  | isFalse hc _ ih =>
    intro hs
    obtain ⟨c', hc', -, hcb⟩ := hC _ (hs _ List.mem_cons_self) _ hc
    rw [hcb rfl false rfl] at hc'
    obtain ⟨o', hr', hco⟩ := ih (fun ρ hρ => hs ρ (List.mem_cons_of_mem _ hρ))
    exact ⟨o', Chooses.isFalse hc' hr', hco⟩
  | other hc hn =>
    intro hs
    obtain ⟨c', hc', hcc, -⟩ := hC _ (hs _ List.mem_cons_self) _ hc
    exact ⟨c', Chooses.other hc' (wcov_noValue hcc hn), hcc⟩

/-! ## The rules searched -/

/-- The rules that `abstract_step` searches (`search` in the modes `pass` and `cond`): not a list
operator, not a folded strict maker, not `lookup`. -/
def Searched : Expr → Prop
  | .boolean _ | .number _ | .text _ | .self | .name _ | .binder _ | .project .. | .apply ..
  | .given .. | .unit _ | .isVeto _ | .choose .. | .and _ | .or _ | .list .. | .append .. | .top .. => True
  | _ => False

/-- The mode in which a searched rule reads its places (`abstract_step`). -/
def modeOf : Expr → Mode
  | .choose .. | .and _ | .or _ => .cond
  | _ => .pass

theorem appendOut_kind (vs : List Value) (v : Value) (h : appendOut vs = some (.val v)) :
    v.Rigid ∨ v.IsListLike := by
  match vs, h with
  | [a, b], h =>
    simp only [appendOut] at h
    obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, -, hy⟩ := Option.map_eq_some_iff.mp hx
    cases hy
    exact Or.inr ⟨_, rfl⟩

theorem topOut_kind (c : Ctx) (Φ : Frame) (vs : List Value) (v : Value)
    (h : topOut c Φ vs = some (.val v)) : v.Rigid ∨ v.IsListLike := by
  match vs, h with
  | [l, .num q], h =>
    simp only [topOut] at h
    obtain ⟨ts, -, hts⟩ := Option.map_eq_some_iff.mp h
    split at hts
    · cases hts
      exact Or.inr ⟨_, rfl⟩
    · simp [Ctx.raise] at hts

theorem unitOut_kind (c : Ctx) (Φ : Frame) (names : List (Nat × Nat)) (exps : List Int)
    (dim : Dimension) (vs : List Value) (v : Value)
    (h : unitOut c Φ names exps dim vs = some (.val v)) : v.Rigid ∨ v.IsListLike := by
  simp only [unitOut] at h
  obtain ⟨qs, -, hq⟩ := Option.bind_eq_some_iff.mp h
  split at hq
  · split at hq
    · cases hq
      exact Or.inl (Value.Rigid.scalar (by simp [view]))
    · simp [Ctx.raise] at hq
  · cases hq

/-- **Witness sufficiency over one step**: a searched rule, over a memo of witnesses that covers the memo of a step
in its mode, reads the same places and gives an outcome of the same class, when the reads of a
supplied value do (`hsup`, proven in `QueryAbsStepSup`). -/
theorem step_cov {c : Ctx} {M M' : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Step c M π rs o) (hk : Searched π.expr)
    (hsup : ∀ {Φ : Frame} {l : Nat} {fb : Option Expr} {Tm : Ty} {rv : ReqVal} {o : Outcome},
      π = ⟨Φ, .given l fb⟩ → c.req (Φ.instance.path ++ [.label l]) = some rv →
      ReadsSup c M Φ Φ.instance l Tm Tm rv rs o →
      ∃ o', ReadsSup c M' Φ Φ.instance l Tm Tm rv rs o' ∧ WCov o o')
    (hC : MCov (modeOf π.expr) M M' rs) : ∃ o', Step c M' π rs o' ∧ WCov o o' := by
  cases h with
  | boolean => exact ⟨_, Step.boolean, WCov.same⟩
  | number => exact ⟨_, Step.number, WCov.same⟩
  | text => exact ⟨_, Step.text, WCov.same⟩
  | self => exact ⟨_, Step.self, WCov.same⟩
  | isVeto read =>
    obtain ⟨_,hit,witness,-⟩ := hC _ List.mem_cons_self _ read
    exact ⟨_,.isVeto hit,witness.inspectVeto⟩
  | «name» hD hm hM =>
    obtain ⟨x', hx', hc, -⟩ := hC _ List.mem_cons_self _ hM
    exact ⟨x', Step.name hD hm hx', hc⟩
  | binder ht hF =>
    obtain ⟨o', hF', hc⟩ := forces_cov hC hF (fun ρ hρ => hρ)
    exact ⟨o', Step.binder ht hF', hc⟩
  | project he hD hm hM =>
    obtain ⟨e', he', hce, -⟩ := hC _ List.mem_cons_self _ he
    rw [wcov_inst hce] at he'
    obtain ⟨x', hx', hc, -⟩ := hC _ (by simp) _ hM
    exact ⟨x', Step.project he' hD hm hx', hc⟩
  | projectNone he hn =>
    obtain ⟨e', he', hce, -⟩ := hC _ List.mem_cons_self _ he
    exact ⟨e', Step.projectNone he' (wcov_noValue hce hn), hce⟩
  | apply => exact ⟨_, Step.apply, WCov.same⟩
  | givenBound hb hF =>
    obtain ⟨o', hF', hc⟩ := forces_cov hC hF (fun ρ hρ => hρ)
    exact ⟨o', Step.givenBound hb hF', hc⟩
  | givenSupplied hb hD hm hr hR =>
    obtain ⟨o', hR', hc⟩ := hsup rfl hr hR
    exact ⟨o', Step.givenSupplied hb hD hm hr hR', hc⟩
  | givenFallback hb hr hM =>
    obtain ⟨x', hx', hc, -⟩ := hC _ List.mem_cons_self _ hM
    exact ⟨x', Step.givenFallback hb hr hx', hc⟩
  | givenPresent hb hr => exact ⟨_, Step.givenPresent hb hr, WCov.same⟩
  | unit hg hs ho =>
    obtain ⟨os', hg', hc⟩ := gets_cov hC hg (fun ρ hρ => List.mem_append_left _ hρ)
    obtain ⟨osS', hs', hcS⟩ := gets_cov hC hs (fun ρ hρ => List.mem_append_right _ hρ)
    rw [sizePlaces_cov hc] at hs'
    obtain ⟨o', ho', hco⟩ := strict_cov (List.rel_append hc hcS)
      (fun vs v hv => unitOut_kind _ _ _ _ _ _ v hv) ho
    refine ⟨o', ?_, hco⟩
    have := Step.unit (c := c) hg' hs' ho'
    rw [← sizePlaces_cov hc] at this
    exact this
  | choose hch =>
    obtain ⟨o', hch', hc⟩ := chooses_cov hC hch (fun ρ hρ => hρ)
    exact ⟨o', Step.choose hch', hc⟩
  | and hJ ho =>
    obtain ⟨os', hJ', hc, ha⟩ := junction_reads_cov hC hJ (fun ρ hρ => hρ)
    obtain ⟨o', ho', hco⟩ := junction_cov hc (ha false) ho
    exact ⟨o', Step.and hJ' ho', hco⟩
  | or hJ ho =>
    obtain ⟨os', hJ', hc, ha⟩ := junction_reads_cov hC hJ (fun ρ hρ => hρ)
    obtain ⟨o', ho', hco⟩ := junction_cov hc (ha true) ho
    exact ⟨o', Step.or hJ' ho', hco⟩
  | list => exact ⟨_, Step.list, WCov.same⟩
  | append hg ho =>
    obtain ⟨os', hg', hc⟩ := gets_cov hC hg (fun ρ hρ => hρ)
    obtain ⟨o', ho', hco⟩ := strict_cov hc appendOut_kind ho
    exact ⟨o', Step.append hg' ho', hco⟩
  | top hg ho =>
    obtain ⟨os', hg', hc⟩ := gets_cov hC hg (fun ρ hρ => hρ)
    obtain ⟨o', ho', hco⟩ := strict_cov hc (topOut_kind _ _) ho
    exact ⟨o', Step.top hg' ho', hco⟩
  | _ => exact hk.elim

end AbsStep

end Lemma.Ir
