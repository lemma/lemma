import Proofs.StabilityRules

/-! Theorem 7 of `CORE.md` 12: more data changes nothing that is settled, and turns no veto without
asked keys into a value. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Stability

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification Proofs

/-- The places that a rule reads are of earlier entries. -/
theorem read_before {p : Program} {request : Request} {A : Answer} (h : IsAnswer p request A)
    {i : Nat} {e : Entry} (hi : A.entries.val[i]? = some e) {reads : List (Place × Bool)}
    (hr : readPlaces A.entries.val e.reads.val = reads.map fun r => (some r.1, r.2))
    {x : Place × Bool} (hx : x ∈ reads) :
    ∃ (j : Nat) (e₁ : Entry), j < i ∧ A.entries.val[j]? = some e₁ ∧ e₁.place = x.1 := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨r, e₁, hrk, he₁, hp⟩ := Explanation.read_at hr hk
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact ⟨r.entry.val, e₁, h.before i hlt r (List.mem_of_getElem? hrk), he₁, hp⟩

section

variable {p : Program} {rows : Nat} {request request' : Request} {owners' : List evaluation.intake.Owner}
  {φ : Nat → Nat} {A A' : Answer}

/-- Entries at the same place are stable. -/
theorem entries_stable (hp : Premises p)
    (ho' : OwnersOk p rows request' owners') (hx : Extends p owners' φ request request')
    (h : Good p request A) (h' : Good p request' A') {i : Nat} {e e' : Entry}
    (hi : A.entries.val[i]? = some e) (he' : e' ∈ A'.entries.val)
    (hs : SamePlace A.frames.val A'.frames.val e.place e'.place) :
    Stable A.frames.val A'.frames.val (reading e.analysis) (reading e'.analysis) := by
  induction i using Nat.strong_induction_on generalizing e e' with
  | _ i ih =>
    obtain ⟨node, f, hn, hf, hscope, reads, hreads, hrule⟩ :=
      h.isAnswer.ruled e (List.mem_of_getElem? hi)
    obtain ⟨node', f', hn', hf', -, reads', hreads', hrule'⟩ := h'.isAnswer.ruled e' he'
    rw [← hs.1, hn] at hn'
    obtain rfl := Option.some.inj hn'
    obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp he'
    refine rule_stable hp ho' hx h h' hs hn hf hf' hscope hrule hrule' (fun y hy => ?_) ?_
    · obtain ⟨_, e₁, -, he₁, hpl⟩ := read_before h.isAnswer hi hreads hy
      exact ⟨e₁, List.mem_of_getElem? he₁, hpl⟩
    · intro x hxr x' hxr' hsame
      obtain ⟨j, e₁, hj, he₁, hpl⟩ := read_before h.isAnswer hi hreads hxr
      obtain ⟨_, e₁', -, he₁', hpl'⟩ := read_before h'.isAnswer hi' hreads' hxr'
      rw [← hpl, ← hpl'] at hsame ⊢
      rw [Explanation.analysisAt_entry h.isAnswer.once (List.mem_of_getElem? he₁),
        Explanation.analysisAt_entry h'.isAnswer.once (List.mem_of_getElem? he₁')]
      exact ih j hj he₁ (List.mem_of_getElem? he₁') hsame

end

/-- Theorem 7 of 12. -/
theorem stability : Stability := by
  intro p limits request request' owners owners' φ A A' hp _ ho' hx h h' e he e' he' hs
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  exact entries_stable hp ho' hx h h' hi he' hs

end Lemma.Stability
