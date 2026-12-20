module
public import Proofs.Plan.OccSize
public import Proofs.Plan.Pl2Occ
public import Proofs.TypeSound.P_OccB

/-! `Expr.occ` as a walk: an occurrence is followed by those of its children, the fuel of
`Expr.occFuel` is the size of the expression and does not matter above it, and the occurrences are
no more than the nodes of the evidence. -/

@[expose] public section

namespace Lemma.Link

open Lemma.Ir

/-- The occurrence of an expression with whether it is in the body of a list operator and its
evidence, with all the fuel it needs. -/
noncomputable def occB (b : Bool) (a : Ann) (e : Expr) :
    List (Expr × Bool × Ann) :=
  Expr.occFuel (SizeOf.sizeOf e + 1) b a e

/-- The children of an occurrence as occurrences. -/
def kidsOf (b : Bool) (a : Ann) (e : Expr) : List (Expr × Bool × Ann) :=
  (Expr.children b a e).map fun c => (c.1, c.2.2, c.2.1)

/-- The occurrences that an occurrence stands for. -/
noncomputable def occOf (o : Expr × Bool × Ann) : List (Expr × Bool × Ann) :=
  occB o.2.1 o.2.2 o.1

theorem occFuel_fuel : ∀ (n : Nat) (e : Expr) (b : Bool) (a : Ann),
    SizeOf.sizeOf e + 1 ≤ n → Expr.occFuel n b a e = occB b a e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro e b a hn
    unfold occB
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨s, hs⟩ : ∃ s, SizeOf.sizeOf e = s := ⟨_, rfl⟩
    rw [hs] at hn ⊢
    rw [Expr.occFuel_succ, Expr.occFuel_succ]
    congr 1
    apply List.flatMap_congr
    intro c hc
    have hlt : SizeOf.sizeOf c.1 < s := hs ▸ Expr.children_size hc
    have h1 := ih k (by omega) c.1 c.2.2 c.2.1 (by omega)
    have h2 := ih s (by omega) c.1 c.2.2 c.2.1 (by omega)
    rw [h1, h2]

/-- An occurrence is itself and then the occurrences of its children. -/
theorem occB_unfold (b : Bool) (a : Ann) (e : Expr) :
    occB b a e = (e, b, a) :: (kidsOf b a e).flatMap occOf := by
  unfold occB
  rw [Expr.occFuel_succ]
  congr 1
  unfold kidsOf
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro c hc
  have hlt : SizeOf.sizeOf c.1 + 1 ≤ SizeOf.sizeOf e := Expr.children_size hc
  exact occFuel_fuel _ _ _ _ hlt

theorem Expr.occ_eq (a : Ann) (e : Expr) : Expr.occ a e = occB false a e := rfl

theorem kidsOf_mem_parts {b : Bool} {a : Ann} {e : Expr}
    {k : Expr × Bool × Ann} (h : k ∈ kidsOf b a e) : k.1 ∈ e.parts := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  exact children_mem_parts b a e c hc

/-- The evidence of the children is a prefix of the evidence of the parts. -/
theorem children_anns_prefix (b : Bool) (a : Ann) (e : Expr) :
    (Expr.children b a e).map (·.2.1) <+: a.parts := by
  have hzip : ∀ (l1 : List Expr) (l2 : List Ann), (l1.zip l2).map Prod.snd <+: l2 := by
    intro l1
    induction l1 with
    | nil => intro l2; simp
    | cons x xs ih =>
      intro l2
      cases l2 with
      | nil => simp
      | cons y ys => simpa using ih ys
  unfold Expr.children
  cases hb : e.bodyOp? with
  | none =>
    simp only [List.map_map]
    exact hzip _ _
  | some _ =>
    simp only
    split
    · rename_i l body al ab hp hq
      rw [hq]
      simp
    · simp only [List.map_map]
      exact hzip _ _

theorem children_length_le (b : Bool) (a : Ann) (e : Expr) :
    (Expr.children b a e).length ≤ e.parts.length := by
  unfold Expr.children
  cases hb : e.bodyOp? with
  | none => simp
  | some _ =>
    simp only
    split
    · rename_i l body al ab hp hq
      rw [hp]
      simp
    · simp

theorem kidsOf_length_le (b : Bool) (a : Ann) (e : Expr) :
    (kidsOf b a e).length ≤ e.parts.length := by
  simpa [kidsOf] using children_length_le b a e

theorem sizeSum_prefix {l1 l2 : List Ann} (h : l1 <+: l2) :
    (l1.map Ann.size).sum ≤ (l2.map Ann.size).sum := by
  obtain ⟨t, rfl⟩ := h
  simp

theorem occFuel_length_le : ∀ (n : Nat) (e : Expr) (b : Bool) (a : Ann),
    (Expr.occFuel n b a e).length ≤ a.size := by
  intro n
  induction n with
  | zero =>
    intro e b a
    simp [Expr.occFuel]
  | succ n ih =>
    intro e b a
    rw [Expr.occFuel_succ]
    have h1 : ((Expr.children b a e).flatMap fun c =>
        Expr.occFuel n c.2.2 c.2.1 c.1).length ≤
        ((Expr.children b a e).map fun c => c.2.1.size).sum := by
      rw [List.length_flatMap]
      apply List.sum_le_sum
      intro c hc
      exact ih _ _ _
    have h2 := sizeSum_prefix (children_anns_prefix b a e)
    simp only [List.map_map] at h2
    obtain ⟨r, l, ps⟩ := a
    rw [Lemma.Ir.Typing.Ann.size_node]
    have h3 : (Ann.node r l ps).parts = ps := rfl
    rw [h3] at h2
    simp only [List.length_cons]
    have h4 : ((Expr.children b (Ann.node r l ps) e).map fun c => c.2.1.size).sum ≤
        (ps.map Ann.size).sum := by
      simpa [Function.comp_def] using h2
    omega

theorem occB_length_le (b : Bool) (a : Ann) (e : Expr) : (occB b a e).length ≤ a.size :=
  occFuel_length_le _ _ _ _

/-- The occurrences of an expression are no more than the nodes of its evidence. -/
theorem occ_length_le (a : Ann) (e : Expr) : (Expr.occ a e).length ≤ a.size :=
  occB_length_le false a e

end Lemma.Link
