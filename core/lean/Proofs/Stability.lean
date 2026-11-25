import Proofs.StabilityRules

/-! Theorem 7 of `CORE.md` 12: more data never changes what is determined. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Stability

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification Proofs

/-- The places that a rule reads are of earlier entries. -/
theorem read_before {p : Program} {request : Request} {A : Answer} (h : IsAnswer p request A)
    {i : Nat} {e : Entry} (hi : A.entries.val[i]? = some e) {reads : List Place}
    (hr : readPlaces A.entries.val e.reads.val = reads.map some)
    {x : Place} (hx : x ∈ reads) :
    ∃ (j : Nat) (e₁ : Entry), j < i ∧ A.entries.val[j]? = some e₁ ∧ e₁.place = x := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨r, e₁, hrk, he₁, hp⟩ := Explanation.read_at hr hk
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact ⟨r.val, e₁, h.before i hlt r (List.mem_of_getElem? hrk), he₁, hp⟩

section

variable {p : Program} {request request' : Request} {A A' : Answer}

/-- Entries at the same place stay. -/
theorem entries_stay (hp : Premises p)
    (hh : HoldsNoGiven p A.frames.val (analysisAt A.entries.val))
    (hm : More p request request' A A') (h : Good p request A) (h' : Good p request' A') {i : Nat}
    {e e' : Entry} (hi : A.entries.val[i]? = some e) (he' : e' ∈ A'.entries.val)
    (hs : SamePlace A.frames.val A'.frames.val e.place e'.place)
    (hat : SameAt p request request' A A' e.place e'.place) :
    Stays A.frames.val A'.frames.val (out e.outcome) (out e'.outcome) := by
  induction i using Nat.strong_induction_on generalizing e e' with
  | _ i ih =>
    obtain ⟨node, f, hn, hf, hscope, reads, hreads, hrule⟩ :=
      h.isAnswer.ruled e (List.mem_of_getElem? hi)
    obtain ⟨node', f', hn', hf', -, reads', hreads', hrule'⟩ := h'.isAnswer.ruled e' he'
    rw [← hs.1, hn] at hn'
    obtain rfl := Option.some.inj hn'
    obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp he'
    have go : (∀ x, node.term = .Parameter x → argumentPlace p f e.place.frame x = none →
        GivenAlike request request' A A' e.place.frame e'.place.frame x) →
        Stays A.frames.val A'.frames.val (out e.outcome) (out e'.outcome) := by
      intro hg
      refine rule_stays hp hm.instant h h' hs hn hf hf' hscope hrule hrule'
        (fun x hx ha => hg x hx ha f f' hf hf') (fun x hx => hat node x hn hx f f' hf hf') ?_
      refine known_of hp hh h h' hs hn hf hscope hg hrule fun x hxr x' hxr' hsame hsat => ?_
      obtain ⟨j, e₁, hj, he₁, hpl⟩ := read_before h.isAnswer hi hreads hxr
      obtain ⟨_, e₁', -, he₁', hpl'⟩ := read_before h'.isAnswer hi' hreads' hxr'
      rw [← hpl, ← hpl'] at hsame hsat ⊢
      rw [Explanation.analysisAt_entry h.isAnswer.once (List.mem_of_getElem? he₁),
        Explanation.analysisAt_entry h'.isAnswer.once (List.mem_of_getElem? he₁')]
      exact ih j hj he₁ (List.mem_of_getElem? he₁') hsame hsat
    by_cases hg : ∀ x, node.term = .Parameter x → argumentPlace p f e.place.frame x = none →
        GivenAlike request request' A A' e.place.frame e'.place.frame x
    · exact go hg
    · push Not at hg
      obtain ⟨x, hx, ha, hne⟩ := hg
      obtain ⟨N, l, hN, -⟩ := hm.awaited e (List.mem_of_getElem? hi) e'.place hs node x f hn hx hf
        ha hne
      rw [hN]
      exact waits_stays _ _

end

/-- Theorem 7 of 12. -/
theorem stability : Stability := by
  intro p limits request request' owners owners' A A' hp _ _ hm h h' hh e he e' he' hs hat
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact entries_stay hp hh hm h h' hi he' hs hat

end Lemma.Stability
