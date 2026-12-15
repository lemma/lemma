module
public import Specification.Ir.Theorems
public import Proofs.EvidenceOfPlan

/-! The sites of paths: the inversion of `Site` for a path that ends in an application or a row. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace FramesSitedProof

theorem site_nil {P : Program} {ev : Evidence} (hs : ev.SitesRight P) {d : Nat}
    (h : ev.site [] = some d) : d = P.root := by
  have h1 := (hs [] d).mp h
  generalize hq : ([] : Key) = q at h1
  cases h1 with
  | root => rfl
  | app _ _ => simp at hq
  | row _ _ _ _ _ _ => simp at hq

theorem site_app_inv {P : Program} {ev : Evidence} (hs : ev.SitesRight P) {p : Key} {n d' : Nat}
    (h : ev.site (p ++ [.application n]) = some d') :
    ∃ (d0 : Nat) (l : Option Nat) (args : List (Nat × Expr)), ev.site p = some d0 ∧
      ev.application d0 n = some (l, .apply d' n args) := by
  have h1 := (hs _ d').mp h
  generalize hq : p ++ [.application n] = q at h1
  cases h1 with
  | root => simp at hq
  | @app p' d0 n' f args hp ha =>
    have e1 := List.append_inj' hq (by simp)
    obtain ⟨rfl, hn⟩ := e1
    simp only [List.cons.injEq, Segment.application.injEq, and_true] at hn
    subst hn
    obtain ⟨l, hl⟩ := ha
    exact ⟨d0, l, args, (hs _ d0).mpr hp, hl⟩
  | row _ _ _ _ _ _ =>
    have h2 := congrArg List.getLast? hq
    simp at h2

theorem site_pos_none {P : Program} {ev : Evidence} (hs : ev.SitesRight P) {p : Key} {n : Nat}
    {ps : List Nat} (hps : ps ≠ []) {d' : Nat}
    (h : ev.site (p ++ [.application n] ++ ps.map Segment.position) = some d') : False := by
  have hex : ∃ (ps0 : List Nat) (x : Nat), ps = ps0 ++ [x] := by
    rcases List.eq_nil_or_concat ps with h0 | ⟨ps0, x, h0⟩
    · exact absurd h0 hps
    · exact ⟨ps0, x, by simpa using h0⟩
  obtain ⟨ps0, x, rfl⟩ := hex
  have e : p ++ [.application n] ++ (ps0 ++ [x]).map Segment.position =
      (p ++ [.application n] ++ ps0.map Segment.position) ++ [Segment.position x] := by simp
  rw [e] at h
  have h1 := (hs _ d').mp h
  generalize hq : (p ++ [.application n] ++ ps0.map Segment.position) ++ [Segment.position x] = q
    at h1
  cases h1 with
  | root => simp at hq
  | app _ _ =>
    have e1 := List.append_inj' hq (by simp)
    simp at e1
  | @row p' d0 l' f j' D m hp hD hm hg ht hj =>
    have hq' : (p ++ [.application n] ++ ps0.map Segment.position) ++ [Segment.position x] =
        (p' ++ [.label l']) ++ [Segment.position j'] := hq.trans (by simp)
    have e1 := List.append_inj' hq' (by simp)
    obtain ⟨hY, -⟩ := e1
    rcases List.eq_nil_or_concat ps0 with rfl | ⟨ps1, y, rfl⟩
    · have e2 := List.append_inj' (by simp at hY : p ++ [Segment.application n] = p' ++ [Segment.label l'])
        (by simp)
      simp at e2
    · have e3 : p ++ [Segment.application n] ++ (ps1.concat y).map Segment.position =
          (p ++ [Segment.application n] ++ ps1.map Segment.position) ++ [Segment.position y] := by simp
      rw [e3] at hY
      have e2 := List.append_inj' hY (by simp)
      simp at e2

theorem site_row_inv {P : Program} {ev : Evidence} (hs : ev.SitesRight P) {p : Key} {l j d' : Nat}
    (h : ev.site (p ++ [.label l, .position j]) = some d') :
    ∃ (d0 : Nat) (D : Definition) (m : MemberDecl), ev.site p = some d0 ∧
      P.definitions[d0]? = some D ∧ D.member l = some m ∧
      (m.ty = .list (.inst {d'}) ∨ m.ty = .list (.row d')) := by
  have h1 := (hs _ d').mp h
  generalize hq : p ++ [.label l, .position j] = q at h1
  cases h1 with
  | root => simp at hq
  | app _ _ =>
    have h2 := congrArg List.getLast? hq
    simp at h2
  | @row p' d0 l' f j' D m hp hD hm hg ht hj =>
    have e1 := List.append_inj' hq (by simp)
    obtain ⟨rfl, hn⟩ := e1
    simp only [List.cons.injEq, Segment.label.injEq, Segment.position.injEq, and_true] at hn
    obtain ⟨rfl, -⟩ := hn
    exact ⟨d0, D, m, (hs _ d0).mpr hp, hD, hm, ht⟩

end FramesSitedProof

end Lemma.Ir
