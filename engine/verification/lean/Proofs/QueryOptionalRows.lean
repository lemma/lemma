module
public import Proofs.QueryUnavoidable
public import Proofs.QueryEmpty
public import Proofs.FiniteRequest

/-! A successful request can rule out a whole subtree of mandatory keys.
The witness may supply other rows of the same list. -/

@[expose] public section

namespace Lemma.Ir

variable {c w : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

/-- A successful computation needs no input below any row absent in this witness.
The assertion concerns the same place in both requests. -/
theorem optional_row (hs : Setup w A L) (ht : TotalLaw w (w.prog.bound A L.rows) es)
    (hp : w.prog = c.prog) (hd : w.δ = c.δ) (ha : w.ann = c.ann)
    (he : e ∈ es) {v : Value} (hv : e.outcome = .val v)
    (q : Key) (l j : Nat)
    (absent : ∀ n, w.req (q ++ [.label l]) = some (.rows n) → j > n) (rest : Key) :
    ¬ Must c A L e.place (q ++ [.label l, .position j] ++ rest) := by
  intro hm
  apply unavoidable c w A L es hs ht hp hd ha e he _ hm _ v hv
  by_contra supplied
  obtain ⟨n, hn, _, hj⟩ := hs.intake.2.1 _ q l j rest supplied rfl
  exact Nat.not_lt_of_ge hj (absent n hn)

theorem ListsNeverMissing.unchanged (lists : ListsNeverMissing c.prog c.ann)
    (ext : Extends c w) {k : Key} (key : c.evidence.ListInput c.prog k) :
    w.req k = c.req k := by
  cases h : c.req k with
  | none =>
    by_contra supplied
    exact EmptyQuery.disjoint (ext.2.2.2.2 k h supplied) (lists k key)
  | some v => exact ext.2.2.2.1 k v h

/-- No extension can start supplying data for an absent component. This
also excludes requests for a descendant several row lists further down. -/
theorem ListsNeverMissing.absent_descendants (lists : ListsNeverMissing c.prog c.ann)
    (ext : Extends c w) (intake : w.FiniteIntake) {p : Key} {l j : Nat}
    (key : c.evidence.ListInput c.prog (p ++ [.label l]))
    (absent : ∀ n, c.req (p ++ [.label l]) = some (.rows n) → j > n) (rest : Key) :
    w.req (p ++ [.label l, .position j] ++ rest) = none := by
  by_contra supplied
  obtain ⟨n, hn, _, hj⟩ := intake.made _ supplied p l j rest rfl
  rw [lists.unchanged ext key] at hn
  exact Nat.not_lt_of_ge hj (absent n hn)

end Lemma.Ir
