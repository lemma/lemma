module
public import Proofs.Query.QueryTraversal

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval eval.query.table eval.query.world QueryTable WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family Lemma.Size

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place flag record row : Usize}
    {bound : Nat} {nodes : List ir.program.Node} {c : Ctx}
    {π : Place} {pi : eval.outcome.Place}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {C : Caps} {ctx : context.Ctx} {S : Start} {P fee : Nat} {rt : Rate}

open WorldStorage

variable {mach : query.machine.Machine} {i : Usize}
open plan.occurrences.Direct.Insts
open CloseLoop
open AbsStep

variable {stride : Usize} {U : Nat}

open QueryContract QueryTop

noncomputable def queryRate (c : Ctx) (S : Start) : Rate :=
  let w := c.widening c.ann
  let C := capsOf c w S
  let P := w.places c.ann S
  ⟨stepAdds C c.prog.mostParts c.requestPaths c.valueCost P (w.runs c.ann S) (w.width c.ann S)
    (w.cost c.ann S), metLen (w.width c.ann S) (w.cost c.ann S), C, c.prog.mostParts, w.runs c.ann S⟩

noncomputable def queryInitial (c : Ctx) (S : Start) (cells : Nat) : Nat :=
  let w := c.widening c.ann
  let C := capsOf c w S
  let U := c.prog.unitWork c.ann
  let rounds := weightedRoundAdds w c.ann S C c.prog.mostParts c.requestPaths c.valueCost (w.places c.ann S)
    (w.runs c.ann S) (w.width c.ann S) (w.cost c.ann S)
  cells + 1 + rounds + w.places c.ann S * (1 + walkAdds C U) +
    c.prog.memberCount * readsAdds C U

set_option maxHeartbeats 1300000 in
theorem query_start {memo : outcome.Memo} {es : List Entry}
    (hin : QueryInputs ctx heap c memo es pi π)
    (hlt : 64 * (heap.cells.val.length + queryCost c π) < 2 ^ Usize.numBits) :
    let S := π.frame.start
    let w := c.widening c.ann
    let C := capsOf c w S
    let P := w.places c.ann S
    let U := c.prog.unitWork c.ann
    let rt := queryRate c S
    let cells := queryInitial c S heap.cells.val.length
    ∃ i W, outcome.Memo.index_of memo pi = ok (some i) ∧ (es.map Entry.place)[i.val]? = some π ∧
      query.world.World.new ctx .Widening = ok W ∧
      QueryStage C ctx ctx.program.exprs.nodes.val c S P rt 1 U cells pi π W heap [] ∧
      WideEnv C ctx ctx.program.exprs.nodes.val c S P rt 1 ∧ UnitsCap ctx U ∧
      Late.MadeP (wide c) c.ann S π ∧ WideReady C ctx ctx.program.exprs.nodes.val c S P ∧
      cells + pendingCost c π P C.insts + closeAdds P ≤ heap.cells.val.length + queryCost c π := by
  dsimp only
  obtain ⟨i,ho,atTarget⟩ := hin.target_index
  have hno : ¬ Full (heap.cells.val.length + queryCost c π) := usize_max_lt hlt
  have hS : Setup c c.ann := hin.setup
  have hfin := hS.intake.finite
  have hctx := hin.rep
  have hwf := hin.wf
  have hT := hin.total
  set S := π.frame.start with hSd
  set w₀ := c.widening c.ann with hw₀
  set C := capsOf c w₀ S with hCd
  set P := w₀.places c.ann S with hP
  set U := c.prog.unitWork c.ann with hUd
  set rt : Rate := ⟨stepAdds C c.prog.mostParts c.requestPaths c.valueCost P (w₀.runs c.ann S) (w₀.width c.ann S)
    (w₀.cost c.ann S), metLen (w₀.width c.ann S) (w₀.cost c.ann S), C, c.prog.mostParts, w₀.runs c.ann S⟩
    with hrt
  have hcost : queryCost c π = 1 + (3 * P * rt.step + P * rt.path + retryCost w₀ c.ann S C c.prog.mostParts P (w₀.runs c.ann S)) +
      P * (1 + walkAdds C U) + c.prog.memberCount * readsAdds C U + pendingCost c π P C.insts + closeAdds P + (P + c.prog.definitions.length +
      3 * (c.prog.memberCount + c.prog.applicationCount c.ann) * (c.prog.definitions.length + 1) +
      (c.prog.memberCount + c.prog.applicationCount c.ann) + 2 + c.valueCost + U) := by
    unfold queryCost
    dsimp only
    rw [queryRound_countable (countable_wide hS π.frame)]
    rfl
  have hroom : ¬ Full c.valueCost := fun h => hno (h.mono (by rw [hcost]; omega))
  have V : WideEnv C ctx ctx.program.exprs.nodes.val c S P rt 1 :=
    wideEnv hS hin.representable hin.precision (seen_wide wide_table) (bounds (countable_wide hS π.frame))
      capsOf_caps (junctions_within _ _) fun k rv h => Ctx.le_values hfin ReqVal.cost h
  have hU : UnitsCap ctx U := fun d l =>
    nameable_units_size (RoomUnit.vEnv_of_rep hctx hwf hin.representable hS.planned.hshaped) d l
  have hm : Late.MadeP (wide c) c.ann S π := by
    obtain ⟨e, he, rfl⟩ := hin.entry
    exact ⟨wide_good (QueryDepthW.Rank.answer_good_widening hS _ hT e he),
      Works.hold_start (fun i h => .start h) fun Φ op t j h => .start h⟩
  have ready : WideReady C ctx ctx.program.exprs.nodes.val c S P :=
    wide_cutEnv hS hin.representable hin.precision (bounds (countable_wide hS π.frame))
      capsOf_caps (junctions_within _ _) (fun k rv h => Ctx.le_values hfin ReqVal.cost h) rfl

  obtain ⟨W,init,hWc,hWk,hW⟩ := spec_imp_exists
    (world_new_proof (heap := heap) (c := c) .Widening hctx hwf hin.small (fun h => by cases h))
  obtain ⟨hways,hglob,hprev,hkeys⟩ := (world_new_held .Widening).out init
  have R : Rest C ctx ctx.program.exprs.nodes.val c S W heap [] :=
    rested_new hctx hwf hfin hroom hW hWc hprev (fun h => h.elim) wide_table
  have hK : Keyed c W := fun e he => by rw [hkeys] at he; cases he
  have hstart : owes c S P rt (1 + walkAdds C U) (readsAdds C U) W heap [] ≤ heap.cells.val.length + 1 +
      (3 * P * rt.step + P * rt.path + retryCost w₀ c.ann S C c.prog.mostParts P (w₀.runs c.ann S)) + P * (1 + walkAdds C U) +
      c.prog.memberCount * readsAdds C U := by
    have h1 : held W heap + weightedSpare w₀ c.ann S rt.caps rt.parts P rt.runs rt.step rt.path W [] [] ≤ heap.cells.val.length + 1 +
        (3 * P * rt.step + P * rt.path + retryCost w₀ c.ann S C c.prog.mostParts P (w₀.runs c.ann S)) := due_new (w₀ := w₀) (S := S) (A := c.ann) (heap := heap) (W := W) (P := P) (C := C)
      (e := c.prog.mostParts) (q := c.requestPaths) (t := c.valueCost) (N := w₀.runs c.ann S)
      (K := w₀.cost c.ann S) (Wd := w₀.width c.ann S)
      (by rw [hW.table.1.length_eq]; rfl) hways hglob
    have h2 := Nat.mul_le_mul_right (1 + walkAdds C U) (Nat.sub_le P (W.finished.val.count true))
    unfold owes owed wideDue
    rw [hkeys, List.length_nil, Nat.sub_zero, ← hw₀]
    omega

  refine ⟨i,W,ho,atTarget,init,⟨R,hWc,hWk,hK,hin.place,hstart⟩,V,hU,hm,ready,?_⟩
  rw [hcost]
  change heap.cells.val.length + 1 + (3 * P * rt.step + P * rt.path + retryCost w₀ c.ann S C c.prog.mostParts P (w₀.runs c.ann S)) +
    P * (1 + walkAdds C U) + c.prog.memberCount * readsAdds C U + pendingCost c π P C.insts +
    closeAdds P ≤ _
  omega

end Lemma.Ir.Execution
