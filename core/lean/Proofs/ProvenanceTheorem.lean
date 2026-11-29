module
public import Proofs.Defined
public import Proofs.Explains
public import Proofs.PassedOn

/-! Theorem 4, provenance (`CORE.md` 12): a source of a violation is passed on from a place that
is read or raised by the place, is raised at a place of its trace that reads no place that holds
it, and a `present` source names a `given` that nothing supplies. -/

@[expose] public section

namespace Lemma.Ir

theorem Reached.trans {es : List Entry} {x a b : Place} (h : Reached es x a)
    (h' : Reached es a b) : Reached es x b := by
  induction h' with
  | here => exact h
  | read _ he hb ih => exact Reached.read ih he hb

theorem find_take_some {α : Type} (p : α → Bool) (l : List α) (i : Nat) {a : α}
    (h : (l.take i).find? p = some a) : l.find? p = some a := by
  conv => lhs; rw [← List.take_append_drop i l]
  rw [List.find?_append, h]
  rfl

theorem Memo.ofEntries_prefix {es : List Entry} {i : Nat} {π : Place} {x : Outcome}
    (h : Memo.ofEntries (es.take i) π = some x) : Memo.ofEntries es π = some x := by
  unfold Memo.ofEntries at h ⊢
  rw [Option.map_eq_some_iff] at h
  obtain ⟨a, ha, hax⟩ := h
  rw [find_take_some _ es i ha]
  simp [hax]

/-- A source of an entry is raised at an entry of its trace, and a `present` one at a `given`. -/
theorem provenance_found {c : Ctx} {es : List Entry} (h : IsAnswer c es) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → ∀ s ∈ e.outcome.sources,
      ∃ e' ∈ es, Reached es e.place e'.place ∧ s ∈ e'.outcome.sources ∧
        Raises c (Memo.ofEntries es) e' s ∧
        (s.requirement = .present → ∃ Φ l, e'.place = ⟨Φ, .given l none⟩ ∧
          Φ.instance.argument l = none ∧ c.req (Φ.instance.path ++ [.label l]) = none ∧
          s.subject = c.subject Φ) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e hi s hs
    have st := h.2 i e hi
    have hmem : e ∈ es := List.mem_of_getElem? hi
    rcases st.sources hs with hr | ⟨h1, h2, h4, h3⟩
    · obtain ⟨r, hrm, o, hro, hso⟩ := hr
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hro
      obtain ⟨e', he', h4, h5, h6, h7⟩ := ih k hk a hka s (by rw [hao]; exact hso)
      refine ⟨e', he', ?_, h5, h6, h7⟩
      have step : Reached es e.place a.place := by
        rw [hap]
        exact Reached.read Reached.here (by simp [List.mem_map]; exact ⟨e, hmem, rfl, rfl, rfl⟩) hrm
      exact step.trans h4
    · by_cases hr : (Memo.ofEntries (es.take i)).Reads e.reads s
      · obtain ⟨r, hrm, o, hro, hso⟩ := hr
        obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hro
        obtain ⟨e', he', h4, h5, h6, h7⟩ := ih k hk a hka s (by rw [hao]; exact hso)
        refine ⟨e', he', ?_, h5, h6, h7⟩
        have step : Reached es e.place a.place := by
          rw [hap]
          exact Reached.read Reached.here (by simp [List.mem_map]; exact ⟨e, hmem, rfl, rfl, rfl⟩) hrm
        exact step.trans h4
      · have hE : (Memo.ofEntries (es.take i)).EqOn (Memo.ofEntries es) e.reads := by
          intro r hrm
          obtain ⟨x, hx⟩ := st.defd r hrm
          rw [hx, Memo.ofEntries_prefix hx]
        rcases (st.congr hE).sources hs with hr2 | ⟨h1', h2', h4', _⟩
        · exfalso
          obtain ⟨r, hrm, o, hro, hso⟩ := hr2
          exact hr ⟨r, hrm, o, by rw [hE r hrm]; exact hro, hso⟩
        refine ⟨e, hmem, Reached.here, hs, ⟨h1', h2', h4', ?_⟩, ?_⟩
        · intro r hrm o hro hso
          obtain ⟨x, hx⟩ := st.defd r hrm
          have hx' := Memo.ofEntries_prefix hx
          have hox : x = o := Option.some.inj (hx'.symm.trans hro)
          rw [← hox] at hso
          exact hr ⟨r, hrm, x, hx, hso⟩
        · intro hp
          obtain ⟨l, hl, hb, hq⟩ := h3 hp
          refine ⟨e.place.frame, l, ?_, hb, hq, h1⟩
          calc e.place = ⟨e.place.frame, e.place.expr⟩ := rfl
            _ = _ := by rw [hl]

/-- Theorem 4: provenance. -/
theorem provenance (c : Ctx) (es : List Entry) (h : IsAnswer c es) : Provenance c es := by
  intro i e hi
  have st := h.2 i e hi
  have hMP : (Memo.ofEntries (es.take i)).Pure := by
    intro π o hh
    obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hh
    rw [← hao]
    exact h.pure k a hka
  have hMT : (Memo.ofEntries (es.take i)).Tidy := by
    intro π o hh
    obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hh
    rw [← hao]
    exact h.tidy k a hka
  have hp : Passed c (Memo.ofEntries (es.take i)) e
      (e.place.expr.Selects (ReadSources (Memo.ofEntries (es.take i)) e.reads)) :=
    st.passed hMP hMT
  refine ⟨?_, hp.1, hp.2.1, hp.2.2, ?_, ?_⟩
  · intro s hs
    rcases st.sources hs with hr | ⟨h1, h2, h4, _⟩
    · exact Or.inl hr
    · by_cases hr : (Memo.ofEntries (es.take i)).Reads e.reads s
      · exact Or.inl hr
      · refine Or.inr ⟨h1, h2, h4, ?_⟩
        intro r hrm o hro hso
        exact hr ⟨r, hrm, o, hro, hso⟩
  · intro s hs
    obtain ⟨e', he', h1, h2, h3, _⟩ := provenance_found h i e hi s hs
    exact ⟨e', he', h1, h2, h3⟩
  · intro s hs hp
    obtain ⟨e', he', h1, _, _, h4⟩ := provenance_found h i e hi s hs
    obtain ⟨Φ, l, h5, h6, h7, h8⟩ := h4 hp
    exact ⟨e', he', h1, Φ, l, h5, h6, h7, h8⟩

end Lemma.Ir
