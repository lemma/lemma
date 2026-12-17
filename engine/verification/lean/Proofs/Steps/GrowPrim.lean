module
public import Proofs.F1.PrimGrowth
public import Proofs.Steps.GrowRaise

/-! The cells a primitive adds, relative to the objects it interns.

`apply_primitive` (outcomes.rs) interns the value of its result (`value_of_operand`), or, for the
fault `StepNotPositive`, the value of the step (`cause_requirement`): the objects, what
`reqInterns` lists. `prim_out` then raises the requirement of a fault (`raise`). So `prim_out`
adds no cell besides the objects of its outcome (`outObjs`), and a reading of a ratio, a `prim`
and every rule that applies a primitive pay their cells as objects. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link

open Lemma.Ir Lemma.Link.F1
open Lemma.Link.RoomLedger (SObj ObjRep)


/-- The objects of an optional outcome of a rule of the frame `Φ`. -/
noncomputable def optObjs (c : Ctx) (Φ : Frame) : Option Outcome → List SObj
  | some o => outObjs c Φ o
  | none => []

/-- **`prim_out` adds no cell besides the objects of its outcome** (`outObjs`): the value of the
result, or the objects of the raise of the fault. -/
theorem prim_out_grow {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hW : WfProgram ctx.program)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hδ : c.δ = δRust)
    (hsm : CellsSmall heap) (hroom : heap.cells.val.length + 8 ≤ Usize.max)
    {frame : Usize} {Φ : Frame}
    (hfr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (op : ir.syntax.Op) (vs : Slice Usize) (xs : List Value)
    (h2 : ∀ x ∈ xs, DimensionRoom x)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (hxb : ∀ x ∈ xs, x.DimBounded)
    (hrb : ∀ v, primOut c Φ (opIr op) xs = some (.val v) → v.DimBounded) :
    eval.outcomes.prim_out ctx heap frame op vs ⦃ r => ∀ S : List SObj,
      (∀ x ∈ optObjs c Φ (primOut c Φ (opIr op) xs), x ∈ S) →
        Grow ctx.program.exprs.nodes.val S 0 heap r.2 ⦄ := by
  have hrb' : ∀ v, Op.apply δRust op.toIr xs = some (.ok v) → v.DimBounded := by
    intro v hv
    apply hrb
    unfold primOut
    rw [hδ, opIr_eq, hv]
    rfl
  have hout : primOut c Φ (opIr op) xs =
      (Op.apply δRust op.toIr xs).map fun
        | .ok v => .val v
        | .error cause => c.raise Φ (cause.requirement op.toIr xs) := by
    unfold primOut
    rw [hδ, opIr_eq]
    rfl
  unfold eval.outcomes.prim_out
  step with grow_spec_and (apply_primitive_grow hwf (by omega) op vs xs h2 hvs hsm hxb hrb')
      (apply_primitive_spec hwf (by omega) op vs xs h2 hvs hsm hxb hrb') as ⟨p, heap1, hg, hgrew, hrep⟩
  have hext1 := hgrew.1
  have hwf1 := hgrew.2.1
  have hlen1 := hgrew.2.2.1
  rw [hout]
  cases p with
  | Value i =>
    simp only [spec_ok]
    intro S hS
    refine hg S fun x hx => hS x ?_
    cases hR : Op.apply δRust op.toIr xs with
    | none => rw [hR] at hx; simp [primInterns] at hx
    | some r =>
      rw [hR] at hx
      cases r with
      | ok v => simpa [primInterns, optObjs, outObjs] using hx
      | error cause => rw [hR] at hrep; obtain ⟨req, h, _⟩ := hrep; cases h
  | Undefined =>
    simp only [spec_ok]
    intro S hS
    refine hg S fun x hx => ?_
    cases hR : Op.apply δRust op.toIr xs with
    | none => rw [hR] at hx; simp [primInterns] at hx
    | some r =>
      rw [hR] at hrep
      cases r with
      | ok v => obtain ⟨i', h, _⟩ := hrep; cases h
      | error cause => obtain ⟨req, h, _⟩ := hrep; cases h
  | Fails req =>
    simp only at hlen1
    simp only
    cases hR : Op.apply δRust op.toIr xs with
    | none => rw [hR] at hrep; cases hrep
    | some r =>
      rw [hR] at hrep
      cases r with
      | ok v => obtain ⟨i', h, _⟩ := hrep; cases h
      | error cause =>
        obtain ⟨req', h, hreq⟩ := hrep
        cases h
        have hfr1 := Lists.frameMono hext1 hfr
        have hroom1 : heap1.cells.val.length + 4 ≤ Usize.max := by omega
        step with s1_raise_grow hp hT rfl hwf1 hW.1 hroom1 hfr1 hreq as ⟨o, heap2, h2g⟩
        intro S hS
        have hsub : ∀ x ∈ raiseObjs c Φ (cause.requirement op.toIr xs), x ∈ S := fun x hx =>
          hS x (by simpa [optObjs, outObjs_raise] using hx)
        have g1 : Grow ctx.program.exprs.nodes.val S 0 heap heap1 := hg S fun x hx => hsub x (by
          rw [hR] at hx
          simp only [primInterns, opIr_eq] at hx
          simp [raiseObjs, hx])
        exact grow_trans g1 (h2g S hsub)

end Lemma.Link
