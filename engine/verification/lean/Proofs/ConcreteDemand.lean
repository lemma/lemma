module
public import Proofs.RequiredInputs

/-! The missing sources of a request are the keys of its pending reads themselves: the path of a read
that stands for a legal key has no unknown row (`reaches_concrete`), so it stands for that key
only. -/

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {A : Annotations} {es : List Entry} {e : Entry}

private theorem matches_snoc {k p : Key} {x : Segment} (h : Key.Matches k (p ++ [x])) :
    ∃ a s, k = a ++ [s] ∧ Key.Matches a p ∧ Segment.Matches s x := by
  induction p generalizing k with
  | nil =>
    cases h with
    | cons hs ht => cases ht; exact ⟨[], _, rfl, .nil, hs⟩
  | cons y p ih =>
    cases h with
    | cons hs ht =>
      obtain ⟨a, s, rfl, ha, hx⟩ := ih ht
      exact ⟨_ :: a, s, rfl, .cons hs ha, hx⟩

private theorem NoUnknownRow.left {a b : Key} (h : NoUnknownRow (a ++ b)) : NoUnknownRow a := by
  intro x l rest e
  exact h x l (rest ++ b) (by rw [e]; simp)

/-- A path without unknown rows stands for at most one site: itself. The position `0` of a binder in
the body of an application is no row, and no site has it. -/
theorem match_site {P : Program} {ev : Evidence} {q : Key} {d : Nat} (site : Site P ev q d)
    {p : Key} (hm : Key.Matches p q) (h : NoUnknownRow p) : p = q := by
  induction site generalizing p with
  | root => cases hm; rfl
  | @app k d n f args hs ha ih =>
    obtain ⟨a,s,rfl,matchA,matchS⟩ := matches_snoc hm
    have nonzero : s ≠ .position 0 := by
      rintro rfl
      obtain ⟨_,bad,_⟩ := matchS
      cases bad
    rw [ih matchA h.left, Segment.eq_of_matches nonzero matchS]
  | @row k d l f j D m hs hd hm' hg ht hj ih =>
    have pair : Key.Matches p ((k ++ [.label l]) ++ [.position j]) := by simpa using hm
    obtain ⟨b,t,rfl,matchB,matchT⟩ := matches_snoc pair
    obtain ⟨a,s,rfl,matchA,matchS⟩ := matches_snoc matchB
    have nonzero : s ≠ .position 0 := by
      rintro rfl
      obtain ⟨_,bad,_⟩ := matchS
      cases bad
    have eq := Segment.eq_of_matches nonzero matchS
    subst s
    have pos : t ≠ .position 0 := by
      rintro rfl
      exact h a l [] (by simp)
    rw [ih matchA h.left.left, Segment.eq_of_matches pos matchT]
    simp

/-- A legal key belongs to the explanation inputs exactly when a pending `given` of that very key is not supplied. -/
theorem source_at_site (hs : Setup c A) (ht : TotalLaw c es) (he : e ∈ es)
    {k : Key} (key : c.evidence.KeyOf c.prog k) :
    SourceDemand c A e.place k ↔
      ∃ Φ l, Pending (c.widening A) e.place ⟨Φ, .given l none⟩ ∧
        Φ.instance.argument l = none ∧ Φ.keyOf l = k ∧ c.req k = none := by
  obtain ⟨p,r,d,D,m,rfl,site,_⟩ := key
  have hsit := (c.sitesRight p d).mp site
  have here : ∀ {Φ : Frame} {l : Nat}, Pending (c.widening A) e.place ⟨Φ, .given l none⟩ →
      Key.Matches (Φ.keyOf l) (p ++ [.label r]) → Φ.keyOf l = p ++ [.label r] := by
    intro Φ l pend matchKey
    obtain ⟨a,s,eq,ha,hs'⟩ := matches_snoc matchKey
    obtain ⟨rfl,last⟩ := List.append_inj' eq rfl
    have nonzero : s ≠ .position 0 := by
      rintro rfl
      obtain ⟨_,bad,_⟩ := hs'
      cases bad
    rw [eq, Segment.eq_of_matches nonzero hs', match_site hsit ha
      (reaches_concrete hs ht he (Lemma.Ir.Pending.reaches pend)).2.2]
  constructor
  · rintro ⟨Φ,l,pend,hb,matchKey,missing,_⟩
    exact ⟨Φ,l,pend,hb,here pend matchKey,missing⟩
  · rintro ⟨Φ,l,pend,hb,eq,missing⟩
    have matchKey : Key.Matches (Φ.keyOf l) (p ++ [.label r]) := by
      rw [eq]
      exact Lemma.Ir.QueryFinitePattern.finP_matches_self (by simpa using DemandSited.site_no_zero hsit)
    exact ⟨Φ,l,pend,hb,matchKey,missing,DemandSited.reached_rowsSited hs ht he
      (Lemma.Ir.Pending.reaches pend) l matchKey⟩

end Lemma.Ir
