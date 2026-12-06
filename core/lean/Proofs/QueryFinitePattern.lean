module
public import Proofs.QueryFinitePatternReach

/-! Part Fin, the patterns of the query. `reach` and `known` are in `QueryFinitePatternReach`. Here
`needed` is reduced to one fact about the world (`finPOpenRows`): the first row at the position `0`
on the path of the instance of a `given` that a `present` source may come from is a row of a list
that the request gives no rows of. Then no request key below it is supplied (`Ctx.Intake`), so a
key of the world with a position `0` stands for keys none of which the request supplies, and the
condition `c.req k = none` of `needed` takes nothing from it. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryFinitePattern

/-- The first row at the position `0` on a path is of a list that the request gives no rows of. -/
def finPOpenRows (c : Ctx) (p : Key) : Prop :=
  ∀ q l0 rest, p = q ++ [.label l0, .position 0] ++ rest → Segment.position 0 ∉ q →
    ∀ n, c.req (q ++ [.label l0]) ≠ some (.rows n)

theorem finP_pending_reaches {w : World} {π ρ : Place} (h : Pending w π ρ) : Reaches w π ρ := by
  induction h with
  | here => exact .here
  | read _ hr _ ih => exact .read ih hr

/-- A site begins with no position. -/
theorem finP_site_head {P : Program} {ev : Evidence} {p : Key} {d : Nat} (h : Site P ev p d) :
    ∀ j, p.head? ≠ some (.position j) := by
  induction h with
  | root => simp
  | @app p _ _ _ _ _ _ ih =>
    intro j
    rw [List.head?_append]
    cases hp : p.head? with
    | none => simp
    | some s => have := ih j; rw [hp] at this; simpa using this
  | @row p _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro j
    rw [List.head?_append]
    cases hp : p.head? with
    | none => simp
    | some s => have := ih j; rw [hp] at this; simpa using this

/-- A key of a member that a request can supply begins with no position, and each of its positions
follows a label. -/
theorem finP_keyOf_shape {c : Ctx} {k : Key} (h : c.evidence.KeyOf c.prog k) :
    QuerySimBasic.LabelIdx k ∧ ∀ j, k.head? ≠ some (.position j) := by
  obtain ⟨p, l, d, rfl, hs⟩ := QuerySimBasic.keyOf_site h
  refine ⟨QuerySimBasic.labelIdx_app (QuerySimBasic.site_label hs).2 _ (fun j => by simp), ?_⟩
  intro j
  rw [List.head?_append]
  cases hp : p.head? with
  | none => simp
  | some s => have := finP_site_head hs j; rw [hp] at this; simpa using this

/-- The first occurrence of a part in a key. -/
theorem finP_first_split {x : Segment} : ∀ {l : Key}, x ∈ l → ∃ s t, l = s ++ x :: t ∧ x ∉ s
  | [], h => absurd h (by simp)
  | y :: l, h => by
    by_cases hy : y = x
    · exact ⟨[], l, by rw [hy]; rfl, by simp⟩
    · have h' : x ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hy
        · exact h
      obtain ⟨s, t, rfl, hs⟩ := finP_first_split h'
      refine ⟨y :: s, t, rfl, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hy h.symm, hs⟩

/-- No key that the key of a `given` at a path with a position `0` matches is supplied, when the
first row at the position `0` on the path is of a list the request gives no rows of. -/
theorem finP_unsupplied {c : Ctx} {N : Nat} (hI : c.Intake N) {path : Key} {l : Nat}
    (hopen : finPOpenRows c path) (hz : Segment.position 0 ∈ path) {k : Key}
    (hm : Key.Matches (path ++ [.label l]) k) : c.req k = none := by
  by_contra hk
  obtain ⟨hlab, hhead⟩ := finP_keyOf_shape (hI.1 k hk)
  obtain ⟨a, b, rfl, ha⟩ := finP_first_split hz
  have hm1 := List.forall₂_take a.length hm
  have hm2 := List.forall₂_drop a.length hm
  have e1 : (a ++ Segment.position 0 :: b ++ [Segment.label l]).take a.length = a := by simp
  have e2 : (a ++ Segment.position 0 :: b ++ [Segment.label l]).drop a.length =
      Segment.position 0 :: (b ++ [Segment.label l]) := by simp
  rw [e1] at hm1
  rw [e2] at hm2
  have hta : k.take a.length = a := Key.eq_of_matches ha hm1
  obtain ⟨t0, t', ht, hseg, -⟩ : ∃ t0 t', k.drop a.length = t0 :: t' ∧
      Segment.Matches (.position 0) t0 ∧ List.Forall₂ Segment.Matches (b ++ [.label l]) t' := by
    cases hdk : k.drop a.length with
    | nil => rw [hdk] at hm2; cases hm2
    | cons t0 t' => rw [hdk] at hm2; cases hm2 with
      | cons h1 h2 => exact ⟨t0, t', rfl, h1, h2⟩
  obtain ⟨j, rfl, hj⟩ := hseg
  have hk' : k = a ++ Segment.position j :: t' := by
    rw [← List.take_append_drop a.length k, hta, ht]
  rcases List.eq_nil_or_concat a with rfl | ⟨a0, s, rfl⟩
  · exact hhead j (by rw [hk']; rfl)
  · have hidx : k[a0.length + 1]? = some (Segment.position j) := by
      rw [hk']; simp
    obtain ⟨l0, hl0⟩ := hlab a0.length j hidx
    have hs : s = .label l0 := by
      rw [hk'] at hl0; simpa using hl0
    subst hs
    obtain ⟨n, hn, -⟩ := hI.2.1 k a0 l0 j t' hk (by rw [hk']; simp)
    exact hopen a0 l0 (b) (by simp) (fun h => ha (by simp [h])) n hn

/-- **The pattern of `needed`, from `finPOpenRows`**: when the answer for `π` reaches finitely many
places and the first row at the position `0` on the path of every `given` with no fallback that a
`present` source of it may come from is of a list that the request gives no rows of, the keys of
`needed` are those that finitely many keys of the world match. -/
theorem fin_needed_pattern_of_open {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {π : Place} (hR : {ρ | Reaches (c.widening A L) π ρ}.Finite)
    (hopen : ∀ Φ l, Pending (c.widening A L) π ⟨Φ, .given l none⟩ →
      finPOpenRows c Φ.instance.path) :
    ∃ P : Finset Key, ∀ k, Needed c A L π k ↔ ∃ p ∈ P, Key.Matches p k := by
  let G : Set Key := {p | ∃ Φ l, Pending (c.widening A L) π ⟨Φ, .given l none⟩ ∧
    Φ.instance.argument l = none ∧ p = Φ.keyOf l}
  have hG : G.Finite := by
    refine (hR.image fun ρ => ρ.frame.keyOf (match ρ.expr with | .given l _ => l | _ => 0)).subset ?_
    rintro p ⟨Φ, l, hp, -, rfl⟩
    exact ⟨⟨Φ, .given l none⟩, finP_pending_reaches hp, rfl⟩
  refine ⟨hG.toFinset.filter fun p => ∀ k, Key.Matches p k → c.req k = none, fun k => ?_⟩
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨Φ, l, hp, harg, hm, hk⟩
    refine ⟨Φ.keyOf l, ⟨⟨Φ, l, hp, harg, rfl⟩, fun k' hm' => ?_⟩, hm⟩
    by_cases hz : Segment.position 0 ∈ Φ.instance.path
    · exact finP_unsupplied hS.intake (hopen Φ l hp) hz hm'
    · have h0 : Segment.position 0 ∉ Φ.keyOf l := by
        unfold Frame.keyOf
        simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false]
        exact hz
      rw [Key.eq_of_matches h0 hm', ← Key.eq_of_matches h0 hm]
      exact hk
  · rintro ⟨p, ⟨⟨Φ, l, hp, harg, rfl⟩, hall⟩, hm⟩
    exact ⟨Φ, l, hp, harg, hm, hall k hm⟩

end QueryFinitePattern

end Lemma.Ir
