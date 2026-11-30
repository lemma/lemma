module
public import Proofs.Fails

/-! Theorem 4, provenance (`CORE.md` 12), what a supplied value raises: a source of a supplied value
is one of the places it reads, or is raised at the `given` in its frame, of a requirement that a
`given` can raise. -/

@[expose] public section

namespace Lemma.Ir

/-- The requirements that reading a supplied value raises: the shape and a primitive (7.8). -/
def GivenReq (r : Requirement) : Prop :=
  r.IsPrimitive ∨ ∃ T, r = .shape T

theorem GivenReq.ne_present {r : Requirement} (h : GivenReq r) : r ≠ .present := by
  rcases h with h | ⟨T, rfl⟩
  · exact h.ne_present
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

theorem memberOut_sources {vs : List Value} {o : Outcome} {s : Source}
    (ho : memberOut vs = some o) (hs : s ∈ o.sources) : False := by
  unfold memberOut at ho
  split at ho <;> (try split at ho) <;> (try (simp only [Option.some.injEq] at ho; subst ho; simp [Outcome.sources] at hs)) <;> simp at ho

theorem appendOut_sources {vs : List Value} {o : Outcome} {s : Source}
    (ho : appendOut vs = some o) (hs : s ∈ o.sources) : False := by
  unfold appendOut at ho
  split at ho
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ho
    obtain ⟨x, -, y, -, rfl⟩ := ho
    simp [Outcome.sources] at hs
  · simp at ho

theorem PathsReadW.reads_of' {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key}
    {os : List Outcome} {rs : List Place} {s : Source} (h : PathsReadW c M w ks os rs)
    (hs : OutcomesHave os s) :
    M.Reads rs s ∨ (s ∈ w.sources ∧ ∃ q ∈ ks, ¬ (c.PathMade q ∨ c.PathPending q)) := by
  induction h with
  | nil => obtain ⟨x, hx, _⟩ := hs; simp at hx
  | @read q rest o os' r rr hok hp _ ih =>
    obtain ⟨x, hx, hxs⟩ := hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl ((hp.reads_of hxs).mono fun z hz => List.mem_append_left _ hz)
    · rcases ih ⟨x, hx, hxs⟩ with h1 | ⟨h1, q', hq', h2⟩
      · exact Or.inl (h1.mono fun z hz => List.mem_append_right _ hz)
      · exact Or.inr ⟨h1, q', List.mem_cons_of_mem _ hq', h2⟩
  | @wrong q rest os' rr hw _ ih =>
    obtain ⟨x, hx, hxs⟩ := hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr ⟨hxs, q, List.mem_cons_self .., hw⟩
    · rcases ih ⟨x, hx, hxs⟩ with h1 | ⟨h1, q', hq', h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, q', List.mem_cons_of_mem _ hq', h2⟩

mutual

/-- A source of a supplied value is read, or is raised at the `given` of a requirement that fails on
the values read. -/
theorem ReadsSup.sources {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {T : Ty}
    {rv : ReqVal} {rs : List Place} {o : Outcome} {s : Source}
    (h : ReadsSup c M Φ i l Tm T rv rs o) (hs : s ∈ o.sources) :
    M.Reads rs s ∨ (s.subject = c.subject Φ ∧
      SuppliedFails c M Φ i.definition l Tm T rv s.requirement) := by
  cases h with
  | wrong hn =>
    right
    rw [raise_sources hs]
    exact ⟨rfl, SuppliedFails.wrong hn⟩
  | bool => simp [Outcome.sources] at hs
  | num hf' => simp [Outcome.sources] at hs
  | text hs' => simp [Outcome.sources] at hs
  | amount hs' hj hg ho =>
    rename_i M' n fs os osS rj
    rcases strict_sub' (P := fun vs => ∃ qs e, (vs.drop fs.length).mapM numOf = some qs ∧
        qs.length = fs.length ∧ (∀ q ∈ qs, 0 < q) ∧
        suppliedProduct n (qs.zip (fs.map fun f => f.2.2.2)) = .error e ∧
        s = ⟨c.subject Φ, e.2.requirement e.1 (vs.drop fs.length)⟩) ho hs
      (fun vs o' h1 h2 => by
        obtain ⟨qs, e, hq, hl, hp, he, hse⟩ := suppliedOut_fails h1 h2
        simp only [List.length_map] at hl
        exact ⟨qs, e, hq, hl, hp, he, hse⟩) with ⟨x, hx, hxs⟩ | ⟨vs, hv, qs, e, hq, hl, hp, he, hse⟩
    · rcases List.mem_append.mp hx with hx | hx
      · rcases hj.reads_of' ⟨x, hx, hxs⟩ with h1 | ⟨h1, q, hq, h2⟩
        · exact Or.inl (h1.mono fun y hy => List.mem_append_left _ hy)
        · right
          have h3 := raise_sources h1
          refine ⟨by rw [h3], ?_⟩
          rw [h3]
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
          exact SuppliedFails.path hs' ⟨f, hf, h2⟩
      · exact Or.inl ((hg.reads_of ⟨x, hx, hxs⟩).mono fun y hy => List.mem_append_right _ hy)
    · right
      refine ⟨by rw [hse], ?_⟩
      rw [hse]
      exact SuppliedFails.amount hs' hj hg hv hq hl hp he
  | ratio hs' ho =>
    rename_i n u
    obtain ⟨r, hr, hmap⟩ := Option.map_eq_some_iff.mp ho
    right
    have hsub : s ∈ r.sources := by
      subst hmap
      cases r with
      | val v => cases v <;> simp_all [Outcome.sources]
      | violation S hS => simpa [Outcome.sources] using hs
    obtain ⟨cause, hc, hse⟩ := primOut_fails hr hsub
    refine ⟨by rw [hse], ?_⟩
    rw [hse]
    exact SuppliedFails.ratio hs' hc
  | range hs' ha hb ho =>
    rcases strict_sub (P := False) ho hs (fun vs o' h1 h2 => rangeOut_sources h1 h2) with
      ⟨x, hx, hxs⟩ | h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rcases ha.sources hxs with h1 | ⟨h1, h2⟩
        · exact Or.inl (h1.mono fun y hy => List.mem_append_left _ hy)
        · exact Or.inr ⟨h1, SuppliedFails.rangeLo hs' h2⟩
      · rcases hb.sources hxs with h1 | ⟨h1, h2⟩
        · exact Or.inl (h1.mono fun y hy => List.mem_append_right _ hy)
        · exact Or.inr ⟨h1, SuppliedFails.rangeHi hs' h2⟩
    · exact h1.elim
  | list hs' hi ho =>
    rcases strict_sub (P := False) ho hs (fun vs o' h1 h2 => by
      simp only [Option.some.injEq] at h1
      subst h1
      simp [Outcome.sources] at h2) with ⟨x, hx, hxs⟩ | h1
    · rcases ReadsItems.sources hi ⟨x, hx, hxs⟩ with h1 | ⟨h1, y, hy, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, SuppliedFails.list hs' hy h2⟩
    · exact h1.elim
  | rowsInst hS => simp [Outcome.sources] at hs
  | rowsRow => simp [Outcome.sources] at hs

theorem ReadsItems.sources {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {e : Elem}
    {xs : List ReqVal} {rs : List Place} {os : List Outcome} {s : Source}
    (h : ReadsItems c M Φ i l Tm e xs rs os) (hs : OutcomesHave os s) :
    M.Reads rs s ∨ (s.subject = c.subject Φ ∧
      ∃ x ∈ xs, SuppliedFails c M Φ i.definition l Tm (.elem e) x s.requirement) := by
  cases h with
  | nil => obtain ⟨x, hx, _⟩ := hs; simp at hx
  | cons hx hrest =>
    obtain ⟨y, hy, hys⟩ := hs
    rcases List.mem_cons.mp hy with rfl | hy
    · rcases ReadsSup.sources hx hys with h1 | ⟨h1, h2⟩
      · exact Or.inl (h1.mono fun z hz => List.mem_append_left _ hz)
      · exact Or.inr ⟨h1, _, List.mem_cons_self .., h2⟩
    · rcases ReadsItems.sources hrest ⟨y, hy, hys⟩ with h1 | ⟨h1, z, hz, h2⟩
      · exact Or.inl (h1.mono fun z hz => List.mem_append_right _ hz)
      · exact Or.inr ⟨h1, z, List.mem_cons_of_mem _ hz, h2⟩

end

end Lemma.Ir
