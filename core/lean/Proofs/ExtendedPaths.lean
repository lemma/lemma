module
public import Proofs.Paths

/-! What extending a request does to the paths that a request value names (`Extends`): a path
that the extension makes, or may yet make, is one that the request made or may yet make. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The context of the same program, precision and evidence for another request. -/
abbrev Ctx.withReq (c : Ctx) (r : Key → Option ReqVal) : Ctx := { c with req := r }

/-- The keys that an extension adds are of members with a `given` and no fallback that no
application binds. -/
def NewKeysOk (c : Ctx) (r' : Key → Option ReqVal) : Prop :=
  ∀ k, c.req k = none → r' k ≠ none → ∃ p l d D m, k = p ++ [.label l] ∧
    c.evidence.site p = some d ∧ c.prog.definitions[d]? = some D ∧ D.member l = some m ∧
    m.expr = .given l none ∧ ¬ c.evidence.Sealed p l

/-- A path that the request does not make has a first row that it does not give. -/
theorem Ctx.PathMade.or_first (c : Ctx) (q : Key) :
    c.PathMade q ∨ ∃ q' l j rest, q = q' ++ [.label l, .position j] ++ rest ∧ c.PathMade q' ∧
      ¬ ∃ n, c.req (q' ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n := by
  by_cases hm : c.PathMade q
  · exact Or.inl hm
  · right
    have hex : ∃ n, ∃ q' l j rest, q = q' ++ [.label l, .position j] ++ rest ∧ q'.length = n ∧
        ¬ ∃ n, c.req (q' ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n := by
      obtain ⟨q', l, j, rest, h, hc⟩ : ∃ q' l j rest, q = q' ++ [.label l, .position j] ++ rest ∧
          ¬ ∃ n, c.req (q' ++ [.label l]) = some (.rows n) ∧ 1 ≤ j ∧ j ≤ n := by
        by_contra hne
        apply hm
        intro q' l j rest h
        by_contra hc
        exact hne ⟨q', l, j, rest, h, hc⟩
      exact ⟨_, q', l, j, rest, h, rfl, hc⟩
    obtain ⟨q', l, j, rest, hq, hlen, hbad⟩ := Nat.find_spec hex
    refine ⟨q', l, j, rest, hq, ?_, hbad⟩
    intro q'' l'' j'' rest'' h'
    by_contra hc
    have hlt : q''.length < Nat.find hex := by
      rw [← hlen, h']
      simp
    refine Nat.find_min hex hlt ⟨q'', l'', j'', rest'' ++ ([.label l, .position j] ++ rest), ?_, rfl, hc⟩
    rw [hq, h']
    simp

theorem Ctx.PathMade.ext {c : Ctx} {r' : Key → Option ReqVal}
    (hext : ∀ k v, c.req k = some v → r' k = some v) {q : Key} (h : c.PathMade q) :
    (c.withReq r').PathMade q := by
  intro q' l j rest hq
  obtain ⟨n, hn, hj⟩ := h q' l j rest hq
  exact ⟨n, hext _ _ hn, hj⟩

/-- A path that the extension makes is one that the request made, or may yet make. -/
theorem pathMade_ext {c : Ctx} {r' : Key → Option ReqVal}
    (hext : ∀ k v, c.req k = some v → r' k = some v) (hnew : NewKeysOk c r') {q : Key}
    (h : (c.withReq r').PathMade q) : c.PathMade q ∨ c.PathPending q := by
  rcases Ctx.PathMade.or_first c q with hm | ⟨q', l, j, rest, hq, hmq', hbad⟩
  · exact Or.inl hm
  · right
    obtain ⟨n', hn', hj'⟩ := h q' l j rest hq
    have hnone : c.req (q' ++ [.label l]) = none := by
      cases hc : c.req (q' ++ [.label l]) with
      | none => rfl
      | some v =>
        have := hext _ _ hc
        change r' _ = _ at hn'
        rw [this] at hn'
        cases hn'
        exact (hbad ⟨_, hc, hj'⟩).elim
    obtain ⟨p, l', d, D, m, hk, hsite, hD, hm, hg, hseal⟩ :=
      hnew _ hnone (by
        have h2 : r' (q' ++ [.label l]) = some (.rows n') := hn'
        rw [h2]; simp)
    obtain ⟨rfl, hl'⟩ := List.append_inj' hk (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl'
    subst hl'
    exact ⟨q', l, j, rest, d, D, m, hq, hmq', hnone, hsite, hD, hm, hg, hseal⟩

/-- A path that the extension makes, or may yet make, is one that the request made, or may yet
make. -/
theorem path_ext {c : Ctx} {r' : Key → Option ReqVal}
    (hext : ∀ k v, c.req k = some v → r' k = some v) (hnew : NewKeysOk c r') {q : Key}
    (h : (c.withReq r').PathMade q ∨ (c.withReq r').PathPending q) :
    c.PathMade q ∨ c.PathPending q := by
  rcases h with h | ⟨q', l, j, rest, d, D, m, hq, hmq', hr', hsite, hD, hm, hg, hseal⟩
  · exact pathMade_ext hext hnew h
  · have hnone : c.req (q' ++ [.label l]) = none := by
      cases hc : c.req (q' ++ [.label l]) with
      | none => rfl
      | some v =>
        have := hext _ _ hc
        change r' _ = _ at hr'
        rw [this] at hr'
        cases hr'
    right
    rcases pathMade_ext hext hnew hmq' with hm' | ⟨q1, l1, j1, rest1, d1, D1, m1, hq1, hm1, hr1, hs1, hD1,
        hmm1, hg1, hseal1⟩
    · exact ⟨q', l, j, rest, d, D, m, hq, hm', hnone, hsite, hD, hm, hg, hseal⟩
    · refine ⟨q1, l1, j1, rest1 ++ ([.label l, .position j] ++ rest), d1, D1, m1, ?_, hm1, hr1, hs1,
        hD1, hmm1, hg1, hseal1⟩
      rw [hq, hq1]
      simp

end Lemma.Ir
