module
public import Proofs.Machine.TypedFacts
public import Proofs.Machine.Run
public import Proofs.Apply.Depth

/-! `PlaceCostBound`. A place of an answer costs at most `2^29` cells to read the value
that the request supplies or to make its arguments, positions and factors: a request value is at
most `2^29` cells (`Ctx.RequestRepresentable`), an expression has at most `2^28` parts, and a frame
has a binder for some of the at most `2^28` expressions of the program that enclose the place
(`Program.Counted`); only a `given` reads a request value, and only an application or a unit has a
shape. -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

theorem placeCostBound_of_input {c : Ctx} {L : Limits} (hR : StepInput c) (hS : Setup c c.ann L)
    {E : List Entry} (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) : PlaceCostOk c E := by
  intro e he
  have hC := hR.1.2.1
  have hparts : ∀ x, c.prog.HasExpr x → x.parts.length ≤ 2 ^ 28 := hC.2.2.2.2.2.2.2.1
  have hes : ∃ es : List Expr, (∀ x, c.prog.HasExpr x → x ∈ es) ∧ es.length ≤ 2 ^ 28 := by
    obtain ⟨es, h1, -, h3⟩ := hC.2.2.2.2.2.2.2.2
    exact ⟨es, h1, h3⟩
  have hreq : ∀ k rv, c.req k = some rv → rv.cost ≤ 2 ^ 29 := hR.2.2.2.2.2.2.2.2
  have hin := placesInProgram_answer hS hE hall e he
  have hpos : (∃ m u, e.place.expr = .sizeOf m u) ∨ e.place.frame.positions.length ≤ 2 ^ 28 := by
    rcases framed_all' hS hE hall e he with ⟨d, Γ, a, ns, hF, ho, -⟩ | ⟨m, u, j, hp, -⟩
    · cases hF with
      | mk hw hi hd hl hn hb =>
        refine Or.inr ?_
        have h1 := occ_binders_le ho hes
        have : e.place.frame.positions.length = e.place.frame.binders.length := by
          simp [Frame.positions, Frame.binders]
        rw [this, hl]
        exact h1
    · exact Or.inl ⟨m, u, by rw [hp]⟩
  have hsup : suppliedCost c e.place ≤ 2 ^ 29 := by
    unfold suppliedCost
    split
    · cases hq : c.req (e.place.frame.instance.path ++ [.label _]) with
      | none => simp
      | some rv => simpa using hreq _ rv hq
    · omega
  have hshape : shapeCost e.place ≤ 2 ^ 29 := by
    unfold shapeCost
    split
    · rename_i l n args hx
      rcases hin with hh | ⟨m, u, hh⟩
      · have h1 := hparts _ hh
        rw [hx] at h1
        simp [Expr.parts] at h1
        rcases hpos with ⟨m, u, hh⟩ | hh
        · rw [hx] at hh; cases hh
        · omega
      · rw [hx] at hh; cases hh
    · rename_i fs hx
      rcases hin with hh | ⟨m, u, hh⟩
      · have h1 := hparts _ hh
        rw [hx] at h1
        simp [Expr.parts] at h1
        omega
      · rw [hx] at hh; cases hh
    · omega
  have hone : suppliedCost c e.place = 0 ∨ shapeCost e.place = 0 := by
    cases hx : e.place.expr <;> simp [suppliedCost, shapeCost, hx]
  omega

theorem placeCostBound_proof : PlaceCostBound :=
  fun _ _ hR hS _ hE hall => placeCostBound_of_input (.of_representable hR) hS hE hall

end Lemma.Machine
