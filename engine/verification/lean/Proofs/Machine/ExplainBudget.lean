module
public import Proofs.Machine.Eval
public import Proofs.Machine.ExplainStep

/-! The request-specific replay charge counts each supplied value at most once. -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Room Classical

theorem replayCostWithin {c : Ctx} {L : Limits} {E : List Entry}
    (setup : Setup c c.ann L) (det : Determinism c) (ans : IsAnswer c E)
    (all : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (count : E.length ≤ c.prog.bound c.ann L.rows) {lists shape cells : Nat}
    (hl : RootListsWithin c.prog c.ann lists) (hs : ShapesWithin c.prog c.ann shape)
    (hc : c.RequestCostWithin cells) :
    (E.map (explCost c)).sum ≤
      (16 + 4 * max (c.prog.bound c.ann L.rows) lists + 2 * shape) * c.prog.bound c.ann L.rows + cells := by
  let step := 16 + 4 * max (c.prog.bound c.ann L.rows) lists + 2 * shape
  have one : ∀ e ∈ E, explCost c e ≤ step + suppliedCost c e.place := by
    intro e he
    have := shapeCost_le_limit setup ans all hs e he
    have := stepCostWithin setup det ans all hl E ans (fun f hf => ⟨f, hf, rfl⟩) e he
    unfold explCost step
    omega
  suffices (E.map (explCost c)).sum ≤ step * E.length + supSum c E from
    this.trans (Nat.add_le_add (Nat.mul_le_mul_left step count) (supSum_le_budget setup hc ans all))
  clear count setup det ans all hl hs hc
  induction E with
  | nil => simp [supSum]
  | cons e es ih =>
    have head := one e List.mem_cons_self
    have tail := ih (fun f hf => one f (List.mem_cons_of_mem e hf))
    simp only [supSum, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at tail ⊢
    omega

theorem requestBaseWithin {P : Program} {A : Annotations}
    {N initial cells shape lists members total replay retained : Nat}
    (run : total ≤ initial + members + 1 + cells +
      ((RunRates.ofBounds (P.bound A N) lists shape cells).entry + 3) * P.bound A N +
      2 * (P.bound A N * P.bound A N))
    (explain : replay ≤ (16 + 4 * max (P.bound A N) lists + 2 * shape) * P.bound A N + cells)
    (paths : retained ≤ members * Hq P A N 0) :
    total + replay + retained ≤ requestBase P A N initial cells shape lists members +
      2 * (P.bound A N * P.bound A N) := by
  simp only [RunRates.ofBounds, requestBase, Nat.add_assoc] at run explain ⊢
  omega

end Lemma.Machine
