module
public import Specification.Ir.Theorems

/-! The first row of a path that the request has no key for is one. -/

@[expose] public section

namespace Lemma.Ir

/-- A path made by the request, passing through the row `j` of the list `l` at `p`, has `n` rows for
`l` at `p`. -/
theorem Ctx.PathMade.rows {c : Ctx} {q p rest : Key} {l j : Nat} (hm : c.PathMade q)
    (h : q = p ++ [.label l, .position j] ++ rest) :
    ∃ n, c.req (p ++ [.label l]) = some (.rows n) ∧ j ≤ n :=
  let ⟨n, hn, _, hj⟩ := hm p l j rest h
  ⟨n, hn, hj⟩

/-- The first row on a path that the request has no key for is unique. -/
theorem missing_unique {c : Ctx} {p p' rest rest' : Key} {l l' j j' : Nat} (hm : c.PathMade p)
    (hm' : c.PathMade p') (hr : c.req (p ++ [.label l]) = none)
    (hr' : c.req (p' ++ [.label l']) = none)
    (h : p ++ [.label l, .position j] ++ rest = p' ++ [.label l', .position j'] ++ rest') :
    p = p' ∧ l = l' ∧ j = j' ∧ rest = rest' := by
  have h2 : p ++ ([.label l, .position j] ++ rest) = p' ++ ([.label l', .position j'] ++ rest') := by
    simpa using h
  rcases List.append_eq_append_iff.mp h2 with ⟨a', hp', ha⟩ | ⟨a', hp, ha⟩
  · cases a' with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hp' ha
      subst hp'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      exact ⟨rfl, rfl, rfl, rfl⟩
    | cons x a'' =>
      simp only [List.cons_append, List.cons.injEq] at ha
      obtain ⟨rfl, ha⟩ := ha
      cases a'' with
      | nil => simp at ha
      | cons y a''' =>
        simp only [List.cons_append, List.cons.injEq] at ha
        obtain ⟨rfl, ha⟩ := ha
        obtain ⟨n, hn, -⟩ := hm' p l j a''' (by rw [hp']; simp)
        rw [hr] at hn
        cases hn
  · cases a' with
    | nil =>
      simp only [List.append_nil, List.nil_append] at hp ha
      subst hp
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
      exact ⟨rfl, rfl, rfl, rfl⟩
    | cons x a'' =>
      simp only [List.cons_append, List.cons.injEq] at ha
      obtain ⟨rfl, ha⟩ := ha
      cases a'' with
      | nil => simp at ha
      | cons y a''' =>
        simp only [List.cons_append, List.cons.injEq] at ha
        obtain ⟨rfl, ha⟩ := ha
        obtain ⟨n, hn, -⟩ := hm p' l' j' a''' (by rw [hp]; simp)
        rw [hr'] at hn
        cases hn

/-- A path that the request makes is read as an instance. -/
theorem PathRead.made {c : Ctx} {M : Memo} {q : Key} {o : Outcome} {rs : List Place}
    (h : PathRead c M q o rs) (hm : c.PathMade q) : ∃ i, o = .val (.inst i) := by
  cases h with
  | inst h _ => exact ⟨_, rfl⟩
  | missing hi hmp hD hmm hg hb hr hq h' =>
    obtain ⟨n, hn', -⟩ := hm _ _ _ _ hq
    rw [hr] at hn'
    cases hn'

/-- Paths that the request makes are all read as instances. -/
theorem PathsRead.made {c : Ctx} {M : Memo} {ks : List Key} {os : List Outcome} {rs : List Place}
    (h : PathsRead c M ks os rs) (hm : ∀ k ∈ ks, c.PathMade k) :
    ∃ js, os.mapM Outcome.inst? = some js := by
  induction h with
  | nil => exact ⟨[], rfl⟩
  | cons h hr ih =>
    obtain ⟨i, rfl⟩ := h.made (hm _ (by simp))
    obtain ⟨js, hjs⟩ := ih (fun k hk => hm k (by simp [hk]))
    exact ⟨i :: js, by simp [Outcome.inst?, hjs]⟩

end Lemma.Ir
