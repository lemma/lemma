module
public import Specification.Ir.Ranking
public import Proofs.TypeSound.P_OccA

/-! Evidence that is a ranking of an expression is of its shape (`Ranked` gives `Ann.Fits`): every
rule of `Ranked` pairs the parts of the expression with those of the evidence. -/

@[expose] public section

namespace Lemma.Ir

/-- The parts of the evidence fit their expressions when each pair of the zip of the items and the
evidence fits. -/
theorem fits_zip_map {α : Type} (xs : List α) (as : List Ann) (f : α → Expr)
    (h : ∀ p ∈ xs.zip as, Ann.Fits p.2 (f p.1)) : ∀ p ∈ as.zip (xs.map f), Ann.Fits p.1 p.2 := by
  intro p hp
  rw [List.zip_map_right, ← List.zip_swap, List.map_map] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact h q hq

theorem Ranked.fits {P : Program} {A : Annotations} {Γ : Scope} {ops : List (Nat × Nat)} {e : Expr}
    {a : Ann} (h : Ranked P A Γ ops e a) : Ann.Fits a e := by
  induction h with
  | plain hp hl hb h ih =>
    refine .node hl ?_
    have := fits_zip_map _ _ id ih
    simpa using this
  | name hp hb => exact .node (by simp [hp, Expr.parts]) (by simp [hp])
  | binder hp h => exact .node (by simp [hp, Expr.parts]) (by simp [hp])
  | project hp hb hr hd ih =>
    exact .node (by simp [hp, Expr.parts]) (by simp [hp, Expr.parts]; exact ih)
  | apply hl hb hr hk ih =>
    exact .node (by simp [hl, Expr.parts]) (by
      simp only [Expr.parts]
      exact fits_zip_map _ _ (fun x : Nat × Expr => x.2) ih)
  | unit hl hb hr hss ht hu ih =>
    exact .node (by simp [hl, Expr.parts]) (by
      simp only [Expr.parts]
      exact fits_zip_map _ _ (fun x : Expr × Nat × Nat × Int => x.1) ih)
  | given hT hl hfb hfr ih =>
    refine .node (by simp [hl, Expr.parts]) ?_
    simp only [Expr.parts]
    have := fits_zip_map _ _ id ih
    simpa using this
  | body ho hp hbl hbb hl hT hty hb ihl ihb =>
    refine .node (by rw [hp, Expr.parts_of_bodyOp ho]; rfl) ?_
    rw [hp, Expr.parts_of_bodyOp ho]
    intro p hpm
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hpm
    rcases hpm with rfl | rfl
    · exact ihl
    · exact ihb
  | keyed hx hp hb hr hT hs hk ih =>
    rcases hx with rfl | rfl
    · exact .node (by simp [hp, Expr.parts]) (by simp [hp, Expr.parts]; exact ih)
    · exact .node (by simp [hp, Expr.parts]) (by simp [hp, Expr.parts]; exact ih)

end Lemma.Ir
