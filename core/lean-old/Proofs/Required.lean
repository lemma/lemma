import Specification.Theorems
import Proofs.Answers
import Proofs.Needed

/-! Theorem 4 of `CORE.md` 12: what is waited for has a site, and is of parameters that nothing binds. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification

/-! ## What is read -/

section

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer}

/-- Every entry of a request value is read by a later one. -/
def GivenRead (p : Program) (answer : Answer) : Prop :=
  ∀ (i : Nat) e, answer.entries.val[i]? = some e → ¬ NotGiven p e.place →
    ReadLater answer.entries.val i

/-- An entry that is read for another is that, or is read by one that is read for it. -/
theorem readFrom_last {i j : Nat} (h : ReadFrom answer i j) :
    i = j ∨ ∃ m e r, ReadFrom answer i m ∧ answer.entries.val[m]? = some e ∧
      r ∈ e.reads.val ∧ r.val = j := by
  induction h with
  | self => exact .inl rfl
  | @read i k j e r he hr hk _ ih =>
    refine .inr ?_
    rcases ih with rfl | ⟨m, e', r', hm, he', hr', hj⟩
    · exact ⟨i, e, r, .self, he, hr, hk⟩
    · exact ⟨m, e', r', .read he hr hk hm, he', hr', hj⟩

/-- What reads a request value is the place of its parameter, which nothing binds and which the request
gives a value or has no default. -/
theorem reader_parameter (hp : Premises p)
    (hh : HoldsNoGiven p answer.frames.val (analysisAt answer.entries.val)) {e : Entry}
    {node : Node} {f : Frame} {reads : List Place}
    (hn : p.terms.val[e.place.term.val]? = some node)
    (hfm : answer.frames.val[e.place.frame.val]? = some f) (hscope : f.scope = node.scope)
    (hrule : Rule p request answer.frames.val (analysisAt answer.entries.val) e.place
      (out e.outcome) reads node.term) {q : Place} (hq : q ∈ reads) {node' : Node} {x : Usize}
    (hn' : p.terms.val[q.term.val]? = some node') (ht' : node'.term = .Given x) :
    ∃ definition parameter, node.term = .Parameter x ∧ q.frame = e.place.frame ∧
      definitionAt p answer.frames.val e.place.frame = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧ q.term = parameter.given ∧
      e.place.term = parameter.term ∧ argumentPlace p f e.place.frame x = none ∧
      (provided request f x = none → parameter.default = none) := by
  have hg : ¬ NotGiven p q := fun hg => hg node' x hn' ht'
  by_cases hpar : ∃ y, node.term = .Parameter y
  · obtain ⟨y, hy⟩ := hpar
    rw [hy] at hrule
    obtain ⟨f₀, definition, parameter, hf₀, hd, hx, harg, hdefault, rfl⟩ :=
      parameter_reads hp hrule hq hg
    obtain rfl := Option.some.inj (hf₀.symm.trans hfm)
    obtain ⟨d, hat, hdd⟩ := Stability.parameter_site hp hn hfm hscope (.inl hy) hd
    obtain ⟨-, ⟨given, hgiven, -, hgt⟩, -⟩ := parameter_scoped hp hdd hx
    obtain rfl := Option.some.inj (hgiven.symm.trans hn')
    obtain rfl := Term.Given.inj (hgt.symm.trans ht')
    obtain ⟨scope, hsc, -, hown⟩ := term_scoped hp hn
    rw [hy] at hown
    obtain ⟨parameter', hx', hterm⟩ := hown
    rw [scopeAt, hscope, hsc] at hat
    obtain rfl := Option.some.inj hat
    simp only [scopeParameter, hdd, Option.bind_eq_bind, Option.bind_some, hx,
      Option.some.injEq] at hx'
    subst hx'
    exact ⟨definition, parameter, hy, rfl, hd, hx, rfl, hterm.symm, harg, hdefault⟩
  · exact absurd (rule_noGiven hp hh hn hrule (fun y hy => hpar ⟨y, hy⟩) q hq) hg

/-- An entry that reads that of a request value is of its parameter, which nothing binds and which the
request gives a value or has no default. -/
theorem AnswerOf.given_reader (h : AnswerOf p limits request answer) {e e' : Entry}
    (he : e ∈ answer.entries.val) {r : Usize} (hr : r ∈ e.reads.val)
    (he' : answer.entries.val[r.val]? = some e') {node : Node} {x : Usize}
    (hn : p.terms.val[e'.place.term.val]? = some node) (ht : node.term = .Given x) :
    ∃ frame definition parameter, answer.frames.val[e'.place.frame.val]? = some frame ∧
      definitionAt p answer.frames.val e'.place.frame = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧
      e.place = ⟨e'.place.frame, parameter.term⟩ ∧
      argumentPlace p frame e'.place.frame x = none ∧
      (provided request frame x = none → parameter.default = none) := by
  obtain ⟨reader, f, hreader, hf, hscope, reads, hreads, hrule⟩ := h.isAnswer.ruled e he
  have hq : e'.place ∈ reads := by
    have hm : some e'.place ∈ readPlaces answer.entries.val e.reads.val :=
      List.mem_map.mpr ⟨r, hr, by rw [he', Option.map_some]⟩
    simpa [hreads] using hm
  obtain ⟨definition, parameter, -, hframe, hd, hx, -, hterm, harg, hdefault⟩ :=
    reader_parameter h.premises h.holds hreader hf hscope hrule hq hn ht
  rw [hframe]
  exact ⟨f, definition, parameter, hf, hd, hx, by rw [← hterm], harg, hdefault⟩

/-- Nothing binds the parameter of a place of a request value that is read. -/
theorem AnswerOf.unbound (h : AnswerOf p limits request answer) (hr : GivenRead p answer) :
    Provenance.GivenUnbound p request answer := by
  intro e he node x hn ht frame definition parameter hf hd hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨j, reader, -, hj, r, hm, rfl⟩ := hr i e hi fun hg => hg node x hn ht
  obtain ⟨_, _, _, hf', hd', hx', -, harg, hdefault⟩ :=
    h.given_reader (List.mem_of_getElem? hj) hm hi hn ht
  obtain rfl := Option.some.inj (hf'.symm.trans hf)
  obtain rfl := Option.some.inj (hd'.symm.trans hd)
  obtain rfl := Option.some.inj (hx'.symm.trans hx)
  exact ⟨harg, hdefault⟩

/-- 12, theorem 4: what is waited for has a site among what is read. -/
theorem AnswerOf.need_source (h : AnswerOf p limits request answer) (hr : GivenRead p answer)
    {i : Nat} {e : Entry} (he : answer.entries.val[i]? = some e) {N : Needs}
    (hN : out e.outcome = .waits N) :
    N.Nonempty ∧ ∀ n ∈ N, Awaited p request answer i n :=
  ⟨h.named (List.mem_of_getElem? he) hN, fun _ hn =>
    Provenance.need_source h.isAnswer (h.unbound hr) he hN hn⟩

/-- 12, theorem 4: so is the place of the parameter of every key that is waited for. -/
theorem AnswerOf.need_read (h : AnswerOf p limits request answer) (hr : GivenRead p answer)
    {i : Nat} {e : Entry} (he : answer.entries.val[i]? = some e) (hg : NotGiven p e.place) {N : Needs}
    (hN : out e.outcome = .waits N) : ∀ n ∈ N, ReadsKey answer i n.1 := by
  intro n hn
  obtain ⟨j, e', node, hread, he', hnode, hsite⟩ := (h.need_source hr he hN).2 n hn
  have unbound : ∀ {x frame parameter}, node.term = .Given x →
      Provenance.Unbound p answer.frames.val e'.place x frame parameter →
      ReadsKey answer i ⟨e'.place.frame, parameter.term⟩ := by
    rintro x frame parameter ht ⟨-, -, definition, hd, hx⟩
    rcases readFrom_last hread with rfl | ⟨m, reader, r, hm, hreader, hmem, rfl⟩
    · obtain rfl := Option.some.inj (he'.symm.trans he)
      exact absurd ht (hg node x hnode)
    · obtain ⟨_, _, _, -, hd', hx', hplace, -⟩ :=
        h.given_reader (List.mem_of_getElem? hreader) hmem he' hnode ht
      obtain rfl := Option.some.inj (hd'.symm.trans hd)
      obtain rfl := Option.some.inj (hx'.symm.trans hx)
      exact ⟨m, hm, by rw [hreader, Option.map_some, hplace]⟩
  generalize ht : node.term = t at hsite
  cases hsite with
  | missing hu => exact unbound ht hu
  | shape hu => exact unbound ht hu
  | refused => exact ⟨j, hread, by rw [he', Option.map_some]⟩

/-- The place of a result of the root is not of a request value. -/
theorem outlet_noGiven (h : IsAnswer p request answer) (hp : Premises p)
    {n : Usize} (hn : n ∈ answer.outlets.val) {e : Entry}
    (he : answer.entries.val[n.val]? = some e) : NotGiven p e.place := by
  obtain ⟨D, hD, -⟩ := (premises_root hp).2
  obtain ⟨hlen, houts⟩ := h.outlets D hD
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hn
  rw [hlen] at hl
  obtain ⟨n', hn', hplace⟩ := houts l _ (List.getElem?_eq_getElem hl)
  rw [← (List.getElem?_eq_some_iff.mp hn').2, he, Option.map_some, Option.some.injEq] at hplace
  rw [hplace]
  obtain ⟨⟨-, -, -, -, -, -, hos, -⟩, -⟩ := premises_definition hp hD
  exact scope_noGiven (hos _ (List.getElem_mem hl)) _

/-- Every request value of an answer of `eval` is read. -/
theorem eval_givenRead {rk : Ranking} {plan : Plan} {sent : Request}
    (h : planning.plan p rk limits = ok (.Accepted plan))
    (hi : evaluation.intake.intake plan sent = ok (.Accepted ⟨plan, request⟩))
    (ha : evaluation.eval ⟨plan, request⟩ = ok answer) : GivenRead p answer := by
  intro i e he hg
  have hA := eval_answer h hi ha
  rcases eval_needed h hi ha (List.getElem?_eq_some_iff.mp he).1 with ⟨n, hn, rfl⟩ | hr
  · exact absurd (outlet_noGiven hA.isAnswer hA.premises hn he) hg
  · exact hr

end

end Lemma.Proofs
