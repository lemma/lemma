module
public import Proofs.Reasons.RankingQueue
public import Proofs.Reasons.TypingSpecs
public import Proofs.Reports.ScopeWalk
public import Proofs.Reports.FailsCompleteWalk

/-! The failures of the ranking (`Ranked.FailsAt`, `Ranked.SecondaryAt`) as the positions of the walk of
`rank_paths` that are innermost, and the secondary flag of a position. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

open Classical

theorem rkKid_spec {P : Program} {p q : RPos} {i : Nat} (h : rkKid P p i = some q) :
    ∃ e' a', p.e.parts[i]? = some e' ∧ p.a.parts[i]? = some a' ∧ q.e = e' ∧ q.a = a' ∧
      q.t = p.t.parts.getD i default ∧ q.path = p.path ++ [i] ∧
      (∀ l b, p.e.bodyOp? = some (l, b) → i = 1 → ∃ E al, leastElemOf P p.Γ l = some E ∧
        p.a.parts[0]? = some al ∧ q.Γ = p.Γ.push (.elem E) ∧
        q.ops = (al.rank, al.layer) :: p.ops) ∧
      (¬ (∃ l b, p.e.bodyOp? = some (l, b) ∧ i = 1) → q.Γ = p.Γ ∧ q.ops = p.ops) ∧
      q.named = p.named := by
  unfold rkKid at h
  rcases hpe : p.e.parts[i]? with _ | e'
  · rw [hpe] at h; simp at h
  rcases hpa : p.a.parts[i]? with _ | a'
  · rw [hpe, hpa] at h; simp at h
  rw [hpe, hpa] at h
  simp only at h
  rcases hb : p.e.bodyOp? with _ | ⟨l, b⟩
  · rw [hb] at h
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨e', a', rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun _ => ⟨rfl, rfl⟩, rfl⟩
    intro l b hlb; simp at hlb
  · rw [hb] at h
    simp only at h
    by_cases hi : i = 1
    · subst hi
      simp only [↓reduceIte] at h
      rcases hE : leastElemOf P p.Γ l with _ | E
      · rw [hE] at h; simp at h
      rcases hal : p.a.parts[0]? with _ | al
      · rw [hE, hal] at h; simp at h
      rw [hE, hal] at h
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨e', a', rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
      · intro l' b' hlb _
        simp only [Option.some.injEq, Prod.mk.injEq] at hlb
        obtain ⟨rfl, rfl⟩ := hlb
        exact ⟨E, al, hE, rfl, rfl, rfl⟩
      · intro hn; exact absurd ⟨l, b, rfl, rfl⟩ hn
    · simp only [hi, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨e', a', rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun _ => ⟨rfl, rfl⟩, rfl⟩
      intro l' b' _ h1; exact absurd h1 hi

/-- `Walk` of the ranking from a position reaches the positions below it. -/
theorem rkWalk_of_reach {P : Program} {root : RPos} (hr : RItemOk P root) :
    ∀ {q : RPos}, RReach P root q → ∀ ns, q.path = root.path ++ ns →
      Walk P.RankStep ns (root.Γ, root.ops) (root.e, root.a) (q.Γ, q.ops) (q.e, q.a) := by
  intro q h
  induction h with
  | root => intro ns hns; have : ns = [] := by simpa using hns.symm
            subst this; exact ⟨rfl, rfl⟩
  | @kid p q hp hk ih =>
    intro ns hns
    obtain ⟨hok, ns0, hns0⟩ := RReach.ok hr hp
    obtain ⟨i, hi⟩ := mem_rkKidList.mp hk
    have hq := (rkKid_inv hok.1 hok.2 hi).1
    rw [hq, hns0, List.append_assoc] at hns
    have := List.append_cancel_left hns
    have hns' : ns = ns0 ++ [i] := this.symm
    subst hns'
    refine Lemma.Ir.Walk.snoc (ih ns0 hns0) ?_
    exact (rankStep_iff_rkKid P p i _ _).mpr ⟨q, hi, rfl, rfl⟩

theorem RReach.trans {P : Program} {r q1 q : RPos} (h1 : RReach P r q1) (h2 : RReach P q1 q) :
    RReach P r q := by
  induction h2 with
  | root => exact h1
  | kid _ hk ih => exact RReach.kid ih hk

theorem reach_of_rkWalk {P : Program} :
    ∀ (ns : List Nat) (r : RPos), RItemOk P r → ∀ c n,
      Walk P.RankStep ns (r.Γ, r.ops) (r.e, r.a) c n →
      ∃ q, RReach P r q ∧ q.path = r.path ++ ns ∧ (q.Γ, q.ops) = c ∧ (q.e, q.a) = n := by
  intro ns
  induction ns with
  | nil =>
    intro r _ c n hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨r, RReach.root, by simp, rfl, rfl⟩
  | cons i ns ih =>
    intro r hr c n hw
    obtain ⟨c1, n1, hs, hw'⟩ := hw
    obtain ⟨q1, hq1, rfl, rfl⟩ := (rankStep_iff_rkKid P r i c1 n1).mp hs
    have hinv := rkKid_inv hr.1 hr.2 hq1
    obtain ⟨q, hq, hpath, hc, hn⟩ := ih q1 ⟨hinv.2.2.1, hinv.2.1⟩ c n hw'
    refine ⟨q, RReach.trans (RReach.kid RReach.root (mem_rkKidList.mpr ⟨i, hq1⟩)) hq, ?_, hc, hn⟩
    rw [hpath, hinv.1]; simp

/-- The ranking at a position. -/
def RkR (P : Program) (A : Annotations) (q : RPos) : Prop := Ranked P A q.Γ q.ops q.e q.a

/-- The ranking fails at the position and holds at every child. -/
def RkInner (P : Program) (A : Annotations) (q : RPos) : Prop :=
  ¬ RkR P A q ∧ ∀ x ∈ rkKidList P q, RkR P A x

theorem innermost_iff {P : Program} {A : Annotations} {q : RPos} :
    Walk.Innermost P.RankStep (fun c n => Ranked P A c.1 c.2 n.1 n.2) (q.Γ, q.ops) (q.e, q.a) ↔
      RkInner P A q := by
  unfold Walk.Innermost RkInner RkR
  refine and_congr Iff.rfl ⟨fun h x hx => ?_, fun h i c' n' hs => ?_⟩
  · obtain ⟨i, hi⟩ := mem_rkKidList.mp hx
    exact h i (x.Γ, x.ops) (x.e, x.a) ((rankStep_iff_rkKid P q i _ _).mpr ⟨x, hi, rfl, rfl⟩)
  · obtain ⟨x, hx, rfl, rfl⟩ := (rankStep_iff_rkKid P q i c' n').mp hs
    exact h x (mem_rkKidList.mpr ⟨i, hx⟩)

/-- The root of the walk of a member or of a size. -/
noncomputable def rkRoot (d : Nat) (e : Expr) (a t : Ann) : RPos :=
  ⟨⟨d, []⟩, [], e, a, t, [], decide (Ann.Fits a e)⟩

theorem failsAt_iff {P : Program} {A : Annotations} {d : Nat} {e : Expr} {a t : Ann}
    (hr : RItemOk P (rkRoot d e a t)) (ns : List Nat) :
    Ranked.FailsAt P A ⟨d, []⟩ e a ns ↔
      ¬ Ranked P A ⟨d, []⟩ [] e a ∧ ∃ q, RReach P (rkRoot d e a t) q ∧ q.path = ns ∧ RkInner P A q := by
  unfold Ranked.FailsAt Walk.FailsAt
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c, n, hw, hin⟩
    obtain ⟨q, hq, hp, rfl, rfl⟩ := reach_of_rkWalk ns (rkRoot d e a t) hr c n hw
    exact ⟨q, hq, by simpa [rkRoot] using hp, innermost_iff.mp hin⟩
  · rintro ⟨q, hq, hp, hin⟩
    exact ⟨(q.Γ, q.ops), (q.e, q.a), rkWalk_of_reach hr hq ns (by simp [rkRoot, hp]),
      innermost_iff.mpr hin⟩

end Lemma.Link
