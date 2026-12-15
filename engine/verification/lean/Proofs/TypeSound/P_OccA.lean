module
public import Proofs.TypeSound.Spec

/-! Infrastructure lemmas about occurrences: the scope of an occurrence is that of its definition,
and an occurrence has the evidence of the lengths that the plan checked. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem occDefinition : OccDefinition := by
  intro P A d Γ ns e a h
  induction h with
  | member => rfl
  | size => rfl
  | sizeOf => rfl
  | part _ _ _ _ ih => exact ih
  | operand _ _ _ ih => exact ih
  | body _ _ _ _ _ ih => exact ih
  | fallback _ _ ih => exact ih

/-- A part of an expression at an index, with its evidence, has the evidence of its lengths. -/
theorem Long.part_at {P : Program} {A : Annotations} {N d F : Nat} {b : Bool} {bl : List Nat}
    {e p : Expr} {a pa : Ann} {i : Nat} (hL : Long P A N d F b bl e a)
    (hp : e.parts[i]? = some p) (hpa : a.parts[i]? = some pa) :
    Long P A N d (Expr.frameAt F b a e i).1 (Expr.frameAt F b a e i).2
      (Expr.ctxAt bl a e i) p pa := by
  cases hL with
  | node hl hloc h =>
    apply h ((p, pa), i)
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some]
    exact ⟨hp, hpa⟩

theorem Expr.parts_of_bodyOp {e l b : Expr} (h : e.bodyOp? = some (l, b)) : e.parts = [l, b] := by
  cases e <;> simp_all [Expr.bodyOp?, Expr.parts]

theorem Expr.ctxAt_of_bodyOp {e l b : Expr} (h : e.bodyOp? = some (l, b)) (bl : List Nat) (a : Ann)
    (i : Nat) : Expr.ctxAt bl a e i = if i = 1 then 0 :: bl else bl := by
  cases e <;> simp_all [Expr.bodyOp?, Expr.ctxAt]

theorem Expr.ctxAt_plain {e : Expr} (h : e.bodyOp? = none) (hg : ¬ e.IsGiven) (bl : List Nat)
    (a : Ann) (i : Nat) : Expr.ctxAt bl a e i = bl := by
  cases e <;> simp_all [Expr.bodyOp?, Expr.ctxAt, Expr.IsGiven]

theorem Expr.frameAt_none {e : Expr} (h : e.bodyOp? = none) (F : Nat) (b : Bool) (a : Ann)
    (i : Nat) : Expr.frameAt F b a e i = (F, b) := by
  simp [Expr.frameAt, h]

theorem occLong : OccLong := by
  intro c A L d Γ ns e a hS h
  have hlen := hS.planned.haccepted.hlengths.1
  induction h with
  | @member D m hD hm =>
    exact ⟨_, _, hlen d D hD (m.expr, A.member d m.label) (by
      unfold Definition.roots Definition.rootsOf
      simp only [List.map_append, List.mem_append, List.mem_map]
      exact Or.inl ⟨_, ⟨m, hm, rfl⟩, rfl⟩)⟩
  | @size D t r hD ht hr =>
    exact ⟨_, _, hlen d D hD (r.size, A.size d t.measure r.name) (by
      unfold Definition.roots Definition.rootsOf
      simp only [List.map_append, List.map_flatMap, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨t, ht, _, ⟨r, hr, rfl⟩, rfl⟩)⟩
  | @sizeOf D t r hD ht hr =>
    exact ⟨0, false, Long.node (by simp [Expr.parts, Ann.parts]) (by simp [Expr.LongLocal, Expr.TotalLocal, Expr.LongSelf, Ann.length]) (by simp [Expr.parts, Ann.parts])⟩
  | @part Γ ns e p a pa ho hp hn hg ih =>
    obtain ⟨F, b, hL⟩ := ih
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    rw [List.getElem?_zip_eq_some] at hi
    have := hL.part_at hi.1 hi.2
    rw [Expr.frameAt_none hn, Expr.ctxAt_plain hn hg] at this
    exact ⟨F, b, this⟩
  | @operand Γ ns e l b a al ab ho hb hp ih =>
    obtain ⟨F, bb, hL⟩ := ih
    have hpe := Expr.parts_of_bodyOp hb
    have := hL.part_at (i := 0) (p := l) (pa := al) (by simp [hpe]) (by simp [hp])
    rw [Expr.ctxAt_of_bodyOp hb] at this
    simp [Expr.frameAt, hb] at this
    exact ⟨F, bb, this⟩
  | @body Γ ns e l b a al ab E ho hb hp hT T₀ hb' ih =>
    obtain ⟨F, bb, hL⟩ := ih
    have hpe := Expr.parts_of_bodyOp hb
    have := hL.part_at (i := 1) (p := b) (pa := ab) (by simp [hpe]) (by simp [hp])
    rw [Expr.ctxAt_of_bodyOp hb] at this
    simp [Expr.frameAt, hb, hp] at this
    exact ⟨_, _, this⟩
  | @fallback Γ ns l fb a pa f ho hp ih =>
    obtain ⟨F, b, hL⟩ := ih
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
    rw [List.getElem?_zip_eq_some] at hj
    obtain ⟨h1, h2⟩ := hj
    have h1' : (Expr.given l fb).parts[j]? = some f := by simpa [Expr.parts] using h1
    have := hL.part_at h1' h2
    simp [Expr.ctxAt, Expr.frameAt, Expr.bodyOp?] at this
    exact ⟨F, b, this⟩

end Lemma.Ir
