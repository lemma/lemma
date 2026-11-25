import Specification.Answers
import Proofs.Determinism
import Proofs.OpenKeys
import Proofs.Sweeps

/-! The law of `sweep` (`CORE.md` 10.4), the keys of the swept places, and that they are
determined. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner}

/-- 10.4: a sweep gives an answer for the swept places, with as many entries as the bound at most.
With the outlets of the results of the root, it is an answer of the request. -/
theorem sweep_answer_spec (hs : Setting plan request owners) :
    evaluation.sweep.sweep ⟨plan, request⟩ ⦃ answer => IsSweep plan.program request answer ∧
      answer.entries.val.length ≤ plan.bound.val ∧
      ∃ outlets, AnswerOf plan.program plan.limits request
        { answer with outlets := outlets } ⦄ := by
  refine spec_mono (sweep_spec hs) ?_
  rintro answer ⟨h, hb, hborn, t, ht, hf, he⟩
  obtain ⟨outlets, ha⟩ := h.1
  exact ⟨h, hb, outlets, ⟨plan, owners, t, rfl, rfl, hs, ht, hf, he⟩, ha, hborn⟩

/-! ## Accepted requests -/

section

variable {p : Program} {rk : Ranking} {limits : Limits} {answer : Answer}

/-- 12, theorem 2: there is an answer for the swept places, with as many entries as the bound at
most. -/
theorem sweep_exists (h : planning.plan p rk limits = ok (.Accepted plan))
    (hi : evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩)) : ∃ answer,
      evaluation.sweep.sweep ⟨plan, request⟩ = ok answer ∧ IsSweep p request answer ∧
      answer.entries.val.length ≤ plan.bound.val := by
  obtain ⟨rfl, rfl, owners, hs⟩ := accepted_setting h hi
  exact spec_imp_exists (spec_mono (sweep_answer_spec hs) fun _ hr => ⟨hr.1, hr.2.1⟩)

/-- 10.4: `sweep` always answers, with the answer for the swept places. -/
theorem sweep_law : SweepLaw := fun _ _ _ _ _ h hi =>
  have ⟨answer, ha, hs, _⟩ := sweep_exists h hi
  ⟨answer, ha, hs⟩

/-- What holds of the answers of `eval` holds of the frames and the entries of a sweep. -/
theorem sweep_answers (h : planning.plan p rk limits = ok (.Accepted plan))
    (hi : evaluation.intake.intake plan request = ok (.Accepted ⟨plan, request⟩))
    (ha : evaluation.sweep.sweep ⟨plan, request⟩ = ok answer) :
    ∃ outlets, AnswerOf p limits request { answer with outlets := outlets } := by
  obtain ⟨rfl, rfl, owners, hs⟩ := accepted_setting h hi
  have hr := sweep_answer_spec hs
  rw [ha, spec_ok] at hr
  exact hr.2.2

/-! ## The keys of swept places -/

variable {outlets : alloc.vec.Vec Usize}

/-- A place that the value of an entry holds is not of a request value. -/
theorem AnswerOf.holds_noGiven (h : AnswerOf p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {v : Val} (hv : out e.analysis.outcome = .value v) {pl : Place}
    (hp : Holds p answer.frames.val v pl) : NotGiven p pl := by
  have items : ∀ {i pl}, Holds p answer.frames.val (item i) pl → NotGiven p pl := by
    intro i pl hp
    obtain ⟨w, definition, f, -, hd, hf, rfl⟩ := item_holds hp
    obtain ⟨d, hd⟩ := definitionAt_mem hd
    exact field_noGiven h.premises hd hf w
  obtain ⟨x, hx, rfl⟩ := out_value hv
  cases x with
  | Item i => exact items hp
  | List es =>
    obtain ⟨x, hxm, rfl | ⟨i, -, hi⟩⟩ := list_holds hp
    · obtain ⟨node, -, hn, -⟩ := h.isAnswer.ruled e he
      cases h.typed he node hn _ hx with
      | list _ _ hes =>
        cases hes _ hxm with
        | place hp => exact hp.read
    · exact items hi

/-- A swept place is not of a request value. -/
theorem AnswerOf.swept_noGiven
    (h : AnswerOf p limits request { answer with outlets := outlets }) (hs : IsSwept p answer)
    {n : Usize} (hn : n ∈ answer.outlets.val) {e : Entry}
    (he : answer.entries.val[n.val]? = some e) : NotGiven p e.place := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hn
  obtain ⟨e', he', hb⟩ := hs.made k n hk
  obtain rfl := Option.some.inj (he.symm.trans he')
  rcases hb with ⟨d, hd, o, ho, hp⟩ | ⟨j, m, x, v, -, -, hx, hv, hp⟩
  · rw [hp]
    obtain ⟨⟨-, -, -, -, -, -, hos, -⟩, -⟩ := premises_definition h.premises hd
    exact scope_noGiven (hos o ho) _
  · exact h.holds_noGiven (List.mem_of_getElem? hx) hv hp

/-- 12, theorem 4, for the swept places: every key of a veto for missing data is of a required
parameter that nothing binds and the request does not provide, and whose place is demanded. -/
theorem AnswerOf.swept_required
    (h : AnswerOf p limits request { answer with outlets := outlets }) (hs : IsSwept p answer)
    {n : Usize} (hn : n ∈ answer.outlets.val) {e : Entry}
    (he : answer.entries.val[n.val]? = some e) {K : Set Place}
    (hK : (reading e.analysis).outcome = .veto (.missing K)) :
    ∀ k ∈ K, RequiredKey p request { answer with outlets := outlets } k ∧
      ∃ j, Provenance.Demands { answer with outlets := outlets } n.val j ∧
        (answer.entries.val[j]?).map (·.place) = some k :=
  h.required he (h.swept_noGiven hs hn he) hK

/-- 10.2, for the swept places: every open key is of a required parameter that nothing binds and the
request does not provide. -/
theorem AnswerOf.swept_open
    (h : AnswerOf p limits request { answer with outlets := outlets }) (hs : IsSwept p answer)
    {n : Usize} (hn : n ∈ answer.outlets.val) {e : Entry}
    (he : answer.entries.val[n.val]? = some e) :
    ∀ k ∈ (reading e.analysis).openKeys,
      RequiredKey p request { answer with outlets := outlets } k :=
  h.open_required (List.mem_of_getElem? he) (h.swept_noGiven hs hn he)

end

/-! ## Entries of two answers -/

theorem _root_.Lemma.Specification.SameEntry.symm {A A' : Answer} {e e' : Entry} (h : SameEntry A A' e e') :
    SameEntry A' A e' e :=
  ⟨h.place.symm, h.outcome.symm, h.openKeys.symm, h.askedKeys.symm⟩

section

variable {p : Program} {request : Request} {A A' : Answer} {os os' : alloc.vec.Vec Usize}

theorem entry_agrees (hp : Premises p)
    (h : Good p request { A with outlets := os }) (h' : Good p request { A' with outlets := os' })
    {e e' : Entry} (he : e ∈ A.entries.val) (he' : e' ∈ A'.entries.val)
    (hs : SamePlace A.frames.val A'.frames.val e.place e'.place) : SameEntry A A' e e' := by
  obtain ⟨h1, h2, h3, -⟩ := Determinism.determinism p request _ _ hp h h' e he e' he' hs
  exact ⟨hs, h1, h2, h3⟩

/-- The same value holds the same places. -/
theorem holds_agree {F F' : List Frame} {v v' : Val} {pl : Place} (h : Holds p F v pl)
    (hv : SameVal F F' v v') : ∃ pl', Holds p F' v' pl' ∧ SamePlace F F' pl pl' := by
  have other : ∀ {es es' : List Thunk} {t : Thunk}, SameThunks F F' es es' → t ∈ es →
      ∃ t' ∈ es', SameThunk F F' t t' := by
    intro es es' t hs ht
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ht
    have hl : j < es'.length := hs.length ▸ (List.getElem?_eq_some_iff.mp hj).1
    have hj' := List.getElem?_eq_getElem hl
    exact ⟨_, List.mem_of_getElem? hj', hs.get hj hj'⟩
  induction h generalizing v' with
  | element ht =>
    cases hv with
    | list hs =>
      obtain ⟨t', ht', hst⟩ := other hs ht
      cases hst with
      | place h1 h2 => exact ⟨_, .element ht', h1, h2⟩
  | item ht _ ih =>
    cases hv with
    | list hs =>
      obtain ⟨t', ht', hst⟩ := other hs ht
      cases hst with
      | ready hw =>
        obtain ⟨pl', hh, hpl⟩ := ih hw
        exact ⟨pl', .item ht' hh, hpl⟩
  | field hd hf =>
    cases hv with
    | instance' hw =>
      rw [Stability.definitionAt_same hw] at hd
      exact ⟨_, .field hd hf, rfl, hw⟩

/-- A swept place of an answer is the same as one of every other answer of its request. -/
theorem swept_left (hp : Premises p)
    (h : Good p request { A with outlets := os }) (h' : Good p request { A' with outlets := os' })
    (hs : IsSwept p A) (hs' : IsSwept p A') {k : Nat} {n : Usize} {e : Entry}
    (hk : A.outlets.val[k]? = some n) (he : A.entries.val[n.val]? = some e) :
    ∃ n' e', SweptEntry A' n' e' ∧ SameEntry A A' e e' := by
  induction k using Nat.strong_induction_on generalizing n e with
  | _ k ih =>
    suffices hx : ∃ pl, SweptAt A' pl ∧ SamePlace A.frames.val A'.frames.val e.place pl by
      obtain ⟨pl, ⟨n', hn', hat⟩, hpl⟩ := hx
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp hat
      exact ⟨n', e', ⟨hn', he'⟩, entry_agrees hp h h' (List.mem_of_getElem? he)
        (List.mem_of_getElem? he') hpl⟩
    obtain ⟨e₀, he₀, hb⟩ := hs.made k n hk
    obtain rfl := Option.some.inj (he₀.symm.trans he)
    rcases hb with ⟨d, hd, o, ho, hpl⟩ | ⟨j, m, x, v, hj, hm, hx, hv, hh⟩
    · refine ⟨_, hs'.roots d hd o ho, ?_⟩
      rw [hpl]
      exact ⟨rfl, (same_root h.isAnswer.root h'.isAnswer.root h.tree h'.tree hp).2.2⟩
    · obtain ⟨m', x', ⟨hm', hx'⟩, hxx⟩ := ih j hj hm hx
      have ho := hxx.outcome
      rw [hv] at ho
      generalize ho' : out x'.analysis.outcome = o' at ho
      cases ho with
      | value hvv =>
        obtain ⟨pl, hpl, hsame⟩ := holds_agree hh hvv
        exact ⟨pl, hs'.holds m' hm' x' _ pl hx' ho' hpl, hsame⟩

/-- The swept places are determined: two answers for the swept places of one program and one
request have the same swept entries. -/
theorem swept_agree (hp : Premises p)
    (h : Good p request { A with outlets := os }) (h' : Good p request { A' with outlets := os' })
    (hs : IsSwept p A) (hs' : IsSwept p A') : SameSwept A A' := by
  refine ⟨fun n e he => ?_, fun n' e' he' => ?_⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he.1
    exact swept_left hp h h' hs hs' hk he.2
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he'.1
    obtain ⟨n, e, hne, hee⟩ := swept_left hp h' h hs' hs hk he'.2
    exact ⟨n, e, hne, hee.symm⟩

end

end Lemma.Proofs
