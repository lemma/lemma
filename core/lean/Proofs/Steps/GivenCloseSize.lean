module
public import Proofs.F1.Units
public import Proofs.Steps.GivenAmountBase

/-! Package R6: `size_places` (`core/src/eval/units.rs`) with the growth of the heap and the cells
small, from the loop of F1 (`size_places_loop_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- What `size_places_loop_spec` gives, from the premises of `GvSizePlaces`. -/
theorem gvc_size_places (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (names : Slice (Usize × Usize)) (os : Slice eval.outcome.Outcome) (os' : List Outcome)
    (hp : GvPure ctx heap c)
    (hos : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val heap.cells.val) os.val os')
    (nl : List (Nat × Nat))
    (hn : List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) =>
        NatRep p.1 q.1 ∧ NatRep p.2 q.2) names.val nl)
    (hex : ∀ q ∈ nl, ∃ (i : Nat) (mU uU : Usize),
        ctx.program.exprs.nodes.val[i]? = some (ir.program.Node.SizeOf mU uU) ∧ NatRep mU q.1 ∧
          NatRep uU q.2)
    (hroom : heap.cells.val.length + names.val.length < Usize.max) :
    ∃ r heap', eval.units.size_places ctx heap names os = .ok (r, heap') ∧
      Lists.Grew ctx.program.exprs.nodes.val heap heap' (nl.zip os').length ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap'.cells.val) r.val
        (Ir.sizePlaces nl os') := by
  obtain ⟨-, hW, hwf, -, -⟩ := hp
  have hex' : ∀ q ∈ nl, ∃ i, ExprRep ctx.program.exprs.nodes.val i (.sizeOf q.1 q.2) := by
    intro q hq
    obtain ⟨i, mU, uU, h, hm, hu⟩ := hex q hq
    exact ⟨i, .sizeOf h hm hu⟩
  obtain ⟨⟨r, heap'⟩, hr, hg, hrep⟩ := s1_spec_exists
    (F1.size_places_loop_spec hwf hW names os nl os' hn hos hex' (by omega))
  simp only at hg hrep
  refine ⟨r, heap', ?_, hg, hrep⟩
  unfold eval.units.size_places
  exact hr

theorem gvSizePlaces_proof : GvSizePlaces := by
  intro ctx heap c names os os' hp hos nl hn hex hroom
  obtain ⟨r, heap', hr, hg, hrep⟩ := gvc_size_places ctx heap c names os os' hp hos nl hn hex hroom
  have hz : (nl.zip os').length ≤ names.val.length := by
    have := hn.length_eq; simp [List.length_zip]; omega
  exact ⟨r, heap', hr, hg.1, by have := hg.2.2.1; omega, hg.2.1, hrep⟩

theorem gvSizeSmall_proof : GvSizeSmall := by
  intro ctx heap c names os os' hp hos nl hn hex hroom r heap' hr
  obtain ⟨r1, heap1, hr1, hg, -⟩ := gvc_size_places ctx heap c names os os' hp hos nl hn hex hroom
  rw [hr] at hr1
  simp only [ok.injEq, Prod.mk.injEq] at hr1
  obtain ⟨-, rfl⟩ := hr1
  exact hg.2.2.2 hp.2.2.2.2

end Lemma.Link
