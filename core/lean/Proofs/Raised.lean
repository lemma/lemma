module
public import Proofs.Provenance

/-! Theorem 4, provenance (`CORE.md` 12), what a supplied value raises: a source of a supplied value
is one of the places it reads, or is raised at the `given` in its frame, of a requirement that a
`given` can raise. -/

@[expose] public section

namespace Lemma.Ir

/-- The requirements that reading a supplied value raises: the shape, the size of a unit, and a
primitive (7.8). -/
def GivenReq (r : Requirement) : Prop :=
  r.IsPrimitive ∨ (∃ m u q, r = .scalePositive m u q) ∨ ∃ T, r = .shape T

theorem GivenReq.ne_present {r : Requirement} (h : GivenReq r) : r ≠ .present := by
  rcases h with h | ⟨m, u, q, rfl⟩ | ⟨T, rfl⟩
  · exact h.ne_present
  · simp
  · simp

theorem endOut_sources {u : Bool} {vs : List Value} {o : Outcome} {s : Source}
    (ho : endOut u vs = some o) (hs : s ∈ o.sources) : False := by
  unfold endOut at ho
  split at ho
  · simp only [Option.some.injEq] at ho
    subst ho
    simp [Outcome.sources] at hs
  · simp at ho

theorem rangeOut_sources {vs : List Value} {o : Outcome} {s : Source}
    (ho : rangeOut vs = some o) (hs : s ∈ o.sources) : False := by
  unfold rangeOut at ho
  split at ho
  · simp only [Option.some.injEq] at ho
    subst ho
    simp [Outcome.sources] at hs
  · simp at ho

theorem withinOut_sources {vs : List Value} {o : Outcome} {s : Source}
    (ho : withinOut vs = some o) (hs : s ∈ o.sources) : False := by
  unfold withinOut at ho
  split at ho <;> (try split at ho) <;> (try (simp only [Option.some.injEq] at ho; subst ho; simp [Outcome.sources] at hs)) <;> simp at ho

theorem appendOut_sources {vs : List Value} {o : Outcome} {s : Source}
    (ho : appendOut vs = some o) (hs : s ∈ o.sources) : False := by
  unfold appendOut at ho
  split at ho
  · simp only [Option.some.injEq] at ho
    subst ho
    simp [Outcome.sources] at hs
  · simp at ho

mutual

theorem ReadsSup.sources {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} {s : Source}
    (h : ReadsSup c M Φ i l T rv rs o) (hs : s ∈ o.sources) :
    M.Reads rs s ∨ Raised c Φ GivenReq s := by
  cases h with
  | wrong hn =>
    right
    rw [raise_sources hs]
    exact ⟨rfl, Or.inr (Or.inr ⟨T, rfl⟩)⟩
  | bool => simp [Outcome.sources] at hs
  | num hf' => simp [Outcome.sources] at hs
  | text hs' => simp [Outcome.sources] at hs
  | amountWrong hs' hw =>
    right
    rw [raise_sources hs]
    exact ⟨rfl, Or.inr (Or.inr ⟨_, rfl⟩)⟩
  | amountNone hs' hok hj hn ho => exact Or.inl (hj.reads_of (Outcome.needed_sub ho hs))
  | amount hs' hmade hj hp hg ho =>
    rcases strict_sub (P := Raised c Φ GivenReq s) ho hs
      (fun vs o' h1 h2 => by
        obtain ⟨a, b⟩ := suppliedOut_sources h1 h2
        exact ⟨a, Or.elim b Or.inl (fun x => Or.inr (Or.inl x))⟩) with h1 | h1
    · exact Or.inl ((hg.reads_of h1).mono fun x hx => List.mem_append_right _ hx)
    · exact Or.inr h1
  | ratio hs' ho =>
    obtain ⟨r, hr, hmap⟩ := Option.map_eq_some_iff.mp ho
    right
    have hsub : s ∈ r.sources := by
      subst hmap
      cases r with
      | val v => cases v <;> simp_all [Outcome.sources]
      | violation S hS => simpa [Outcome.sources] using hs
    obtain ⟨a, b⟩ := primOut_sources hr hsub
    exact ⟨a, Or.inl b⟩
  | range hs' ha hb ho =>
    rcases strict_sub (P := False) ho hs (fun vs o' h1 h2 => rangeOut_sources h1 h2) with
      ⟨x, hx, hxs⟩ | h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rcases ha.sources hxs with h1 | h1
        · exact Or.inl (h1.mono fun y hy => List.mem_append_left _ hy)
        · exact Or.inr h1
      · rcases hb.sources hxs with h1 | h1
        · exact Or.inl (h1.mono fun y hy => List.mem_append_right _ hy)
        · exact Or.inr h1
    · exact h1.elim
  | list hs' hi ho =>
    rcases strict_sub (P := False) ho hs (fun vs o' h1 h2 => by
      simp only [Option.some.injEq] at h1
      subst h1
      simp [Outcome.sources] at h2) with ⟨x, hx, hxs⟩ | h1
    · exact ReadsItems.sources hi ⟨x, hx, hxs⟩
    · exact h1.elim
  | rowsInst hS => simp [Outcome.sources] at hs
  | rowsRow => simp [Outcome.sources] at hs

theorem ReadsItems.sources {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {e : Elem}
    {xs : List ReqVal} {rs : List Place} {os : List Outcome} {s : Source}
    (h : ReadsItems c M Φ i l e xs rs os) (hs : OutcomesHave os s) :
    M.Reads rs s ∨ Raised c Φ GivenReq s := by
  cases h with
  | nil => obtain ⟨x, hx, _⟩ := hs; simp at hx
  | cons hx hrest =>
    obtain ⟨y, hy, hys⟩ := hs
    rcases List.mem_cons.mp hy with rfl | hy
    · rcases ReadsSup.sources hx hys with h1 | h1
      · exact Or.inl (h1.mono fun z hz => List.mem_append_left _ hz)
      · exact Or.inr h1
    · rcases ReadsItems.sources hrest ⟨y, hy, hys⟩ with h1 | h1
      · exact Or.inl (h1.mono fun z hz => List.mem_append_right _ hz)
      · exact Or.inr h1

end

end Lemma.Ir
