module
public import Proofs.BoundNodes

/-! The totals of the length bound (`Long`, `Program.bound`), the structure of the occurrences with their
sets of frames: the parts of an occurrence are occurrences, with the evidence of the lengths, and an
occurrence that no list operator's body holds has the frames of the root. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace BoundProof

/-- An occurrence of a root expression, with the set of the frames of its scope. -/
abbrev Nd := Expr × Nat × Bool × Ann × Finset Frame

theorem occS_proj (M : Memo) {k : Nat} {S : Finset Frame} {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    {n : Nd} (h : n ∈ Expr.occS M k S F b a e) :
    (n.1, n.2.1, n.2.2.1, n.2.2.2.1) ∈ Expr.occFuel k F b a e := by
  rw [← occS_map M k S F b a e]
  exact List.mem_map_of_mem h

theorem occS_size (M : Memo) {k : Nat} {S : Finset Frame} {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    {n : Nd} (h : n ∈ Expr.occS M k S F b a e) : SizeOf.sizeOf n.1 ≤ SizeOf.sizeOf e :=
  Expr.occFuel_size k e F b a _ (occS_proj M h)

theorem kids_size_tot (M : Memo) {S : Finset Frame} {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    {c : Expr × Ann × Nat × Bool × Finset Frame} (h : c ∈ Expr.kids M S F b a e) :
    SizeOf.sizeOf c.1 < SizeOf.sizeOf e := by
  have : (c.1, c.2.1, c.2.2.1, c.2.2.2.1) ∈ Expr.children F b a e := by
    rw [← kids_map M S F b a e]
    exact List.mem_map_of_mem h
  exact Expr.children_size this

/-- The kids of a node are its parts, with their frames. -/
theorem occS_child (M : Memo) : ∀ (k : Nat) (r : Expr) (S : Finset Frame) (F : Nat) (b : Bool)
    (a : Ann) (n : Nd), SizeOf.sizeOf r < k → n ∈ Expr.occS M k S F b a r →
    ∀ c ∈ Expr.kids M n.2.2.2.2 n.2.1 n.2.2.1 n.2.2.2.1 n.1,
      (c.1, c.2.2.1, c.2.2.2.1, c.2.1, c.2.2.2.2) ∈ Expr.occS M k S F b a r
  | 0, r, S, F, b, a, n, hn, h => by omega
  | k + 1, r, S, F, b, a, n, hn, h => by
    intro c hc
    simp only [Expr.occS] at h ⊢
    rcases List.mem_cons.mp h with rfl | h
    · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, ?_⟩)
      have : SizeOf.sizeOf c.1 < SizeOf.sizeOf r := kids_size_tot M hc
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Expr.occS]
      exact List.mem_cons_self
    · obtain ⟨c1, hc1, hx⟩ := List.mem_flatMap.mp h
      have h1 := kids_size_tot M hc1
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c1, hc1, ?_⟩)
      exact occS_child M k c1.1 _ _ _ _ n (by omega) hx c hc

theorem occS_head_or_smaller (M : Memo) : ∀ (k : Nat) (r : Expr) (S : Finset Frame) (F : Nat)
    (b : Bool) (a : Ann) (n : Nd), n ∈ Expr.occS M k S F b a r →
    n = (r, F, b, a, S) ∨ SizeOf.sizeOf n.1 < SizeOf.sizeOf r
  | 0, r, S, F, b, a, n, h => by simp [Expr.occS] at h
  | k + 1, r, S, F, b, a, n, h => by
    simp only [Expr.occS] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl rfl
    · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp h
      have h1 := kids_size_tot M hc
      have h2 := occS_size M hx
      exact Or.inr (by omega)

theorem kids_cases (M : Memo) {S : Finset Frame} {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    {c : Expr × Ann × Nat × Bool × Finset Frame} (h : c ∈ Expr.kids M S F b a e) :
    (c.2.2.2.2 = S ∧ c.2.2.1 = F ∧ c.2.2.2.1 = b) ∨ c.2.2.2.1 = true := by
  unfold Expr.kids at h
  split at h
  · split at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr rfl
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨rfl, rfl, rfl⟩

theorem occS_nobody (M : Memo) : ∀ (k : Nat) (r : Expr) (S : Finset Frame) (F : Nat)
    (b : Bool) (a : Ann) (n : Nd), n ∈ Expr.occS M k S F b a r → n.2.2.1 = false →
    b = false ∧ n.2.2.2.2 = S ∧ n.2.1 = F
  | 0, r, S, F, b, a, n, h, _ => by simp [Expr.occS] at h
  | k + 1, r, S, F, b, a, n, h, hb => by
    simp only [Expr.occS] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hb, rfl, rfl⟩
    · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp h
      obtain ⟨h1, h2, h3⟩ := occS_nobody M k c.1 _ _ _ _ n hx hb
      rcases kids_cases M hc with ⟨e1, e2, e3⟩ | e
      · exact ⟨by rw [← e3]; exact h1, by rw [← e1]; exact h2, by rw [← e2]; exact h3⟩
      · rw [e] at h1; exact absurd h1 (by simp)

/-- The kids of a list operator with a body. -/
theorem kids_body_tot (M : Memo) {S : Finset Frame} {F : Nat} {b : Bool} {a al ab : Ann} {e l body : Expr}
    (hb : e.bodyOp? = some (l, body)) (ha : a.parts = [al, ab]) :
    Expr.kids M S F b a e = [(l, al, F, b, S), (body, ab, al.total + F, true, bodyFrames M e l S)] := by
  have hpe := Expr.parts_of_bodyOp hb
  unfold Expr.kids
  rw [hb]
  simp only [hpe, ha]

/-- The kids of an expression that is no list operator with a body. -/
theorem kids_plain (M : Memo) {S : Finset Frame} {F : Nat} {b : Bool} {a : Ann} {e : Expr}
    (hb : e.bodyOp? = none) :
    Expr.kids M S F b a e = (e.parts.zip a.parts).map fun p => (p.1, p.2, F, b, S) := by
  unfold Expr.kids
  rw [hb]

/-- Each part of a node is a node: with the same frames, when it is no body. -/
theorem occS_part (M : Memo) {k : Nat} {r : Expr} {S : Finset Frame} {F : Nat} {b : Bool}
    {a : Ann} {n : Nd} (hk : SizeOf.sizeOf r < k) (h : n ∈ Expr.occS M k S F b a r)
    (hl : n.2.2.2.1.parts.length = n.1.parts.length) {i : Nat} {p : Expr} {pa : Ann}
    (hp : n.1.parts[i]? = some p) (hpa : n.2.2.2.1.parts[i]? = some pa)
    (hi : n.1.bodyOp? = none ∨ i = 0) :
    (p, n.2.1, n.2.2.1, pa, n.2.2.2.2) ∈ Expr.occS M k S F b a r := by
  have key : ∀ c ∈ Expr.kids M n.2.2.2.2 n.2.1 n.2.2.1 n.2.2.2.1 n.1,
      c = (p, pa, n.2.1, n.2.2.1, n.2.2.2.2) → (p, n.2.1, n.2.2.1, pa, n.2.2.2.2) ∈ Expr.occS M k S F b a r := by
    intro c hc hceq
    have := occS_child M k r S F b a n hk h c hc
    rw [hceq] at this
    exact this
  rcases hbo : n.1.bodyOp? with _ | ⟨l, body⟩
  · refine key _ ?_ rfl
    rw [kids_plain M hbo]
    refine List.mem_map.mpr ⟨(p, pa), ?_, rfl⟩
    exact List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hp, hpa⟩⟩
  · have hpe := Expr.parts_of_bodyOp hbo
    rw [hpe] at hl
    have hi0 : i = 0 := by
      rcases hi with hi | hi
      · rw [hbo] at hi; simp at hi
      · exact hi
    subst hi0
    rcases hap : n.2.2.2.1.parts with _ | ⟨al, _ | ⟨ab, rest⟩⟩
    · rw [hap] at hl; simp at hl
    · rw [hap] at hl; simp at hl
    · rw [hap] at hl
      have hrest : rest = [] := by simpa using hl
      subst hrest
      rw [hap] at hpa
      rw [hpe] at hp
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hpa
      subst hp; subst hpa
      refine key _ ?_ rfl
      rw [kids_body_tot M hbo hap]
      simp

/-- The kids of an occurrence with the evidence of the lengths have it. -/
theorem kids_long (M : Memo) {P : Program} {A : Annotations} {N d F : Nat} {b : Bool} {bl : List Nat}
    {e : Expr} {a : Ann} {S : Finset Frame} (hL : Long P A N d F b bl e a)
    {c : Expr × Ann × Nat × Bool × Finset Frame} (hc : c ∈ Expr.kids M S F b a e) :
    ∃ bl', Long P A N d c.2.2.1 c.2.2.2.1 bl' c.1 c.2.1 := by
  have hl : a.parts.length = e.parts.length := by cases hL with | node hl _ _ => exact hl
  rcases hbo : e.bodyOp? with _ | ⟨l, body⟩
  · rw [kids_plain M hbo] at hc
    obtain ⟨⟨p, pa⟩, hq, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    rw [List.getElem?_zip_eq_some] at hi
    have := hL.part_at hi.1 hi.2
    rw [Expr.frameAt_none hbo] at this
    exact ⟨_, this⟩
  · have hpe := Expr.parts_of_bodyOp hbo
    rw [hpe] at hl
    rcases hap : a.parts with _ | ⟨al, _ | ⟨ab, rest⟩⟩
    · rw [hap] at hl; simp at hl
    · rw [hap] at hl; simp at hl
    · rw [hap] at hl
      have hrest : rest = [] := by simpa using hl
      subst hrest
      rw [kids_body_tot M hbo hap] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · have := hL.part_at (i := 0) (p := l) (pa := al) (by simp [hpe]) (by simp [hap])
        simp [Expr.frameAt, hbo] at this
        exact ⟨_, this⟩
      · have := hL.part_at (i := 1) (p := body) (pa := ab) (by simp [hpe]) (by simp [hap])
        simp [Expr.frameAt, hbo, hap] at this
        exact ⟨_, this⟩

/-- Every occurrence of a root has the evidence of the lengths. -/
theorem occS_long (M : Memo) {P : Program} {A : Annotations} {N d : Nat} :
    ∀ (k : Nat) (e : Expr) (S : Finset Frame) (F : Nat) (b : Bool) (bl : List Nat) (a : Ann)
    (n : Nd), Long P A N d F b bl e a → n ∈ Expr.occS M k S F b a e →
    ∃ bl', Long P A N d n.2.1 n.2.2.1 bl' n.1 n.2.2.2.1
  | 0, e, S, F, b, bl, a, n, hL, h => by simp [Expr.occS] at h
  | k + 1, e, S, F, b, bl, a, n, hL, h => by
    simp only [Expr.occS] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨bl, hL⟩
    · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp h
      obtain ⟨bl', hLc⟩ := kids_long M hL hc
      exact occS_long M k c.1 _ _ _ _ _ n hLc hx

end BoundProof

end Lemma.Ir
