module
public import Proofs.Query.RustWorldRulesDemFind
public import Proofs.Query.RustWorldRulesAStep
public import Proofs.Query.RustWorldRulesGivenAll

/-! Part C9b of goal 5, run 15: the pieces of **`compute`** (world.rs).

- `compute_loop`: the ids of the reads of the abstract step inserted into the set of reads
  (**`compute_loop_spec`**). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool}

/-! ## The reads of the abstract step -/

/-- The fields of a world, as `compute_loop` returns them, with the set of reads. -/
def worldFields (W : eval.query.world.World) (reads : eval.query.table.IdSet) :
    ir.program.Program × ir.annotations.Annotations × eval.context.Tables × eval.request.Request ×
    eval.query.world.Kind × Usize × Usize × eval.query.table.PlaceTable ×
    alloc.vec.Vec (Option Usize) × alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap) ×
    alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
    alloc.vec.Vec eval.outcome.Place × Usize × Usize × eval.table.KeyTable × eval.table.KeyTable ×
    eval.query.canon.Renamer × eval.query.table.DepthTable × eval.table.KeyTable ×
    alloc.vec.Vec eval.query.world.Globals × eval.query.table.IdSet :=
  (W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind, W.rows_limit,
    W.depth_limit, W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, W.wanted, W.runs,
    W.gives, W.classes, W.reached, W.renamer, W.depths, W.globals, W.global_sets, reads)

/-- The invariant of `compute_loop` after `i` reads `rds` of the abstract step. -/
def CLoopInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (rds : List Place)
    (x : eval.query.world.World × eval.query.table.IdSet × Usize) : Prop :=
  x.2.2.val ≤ rds.length ∧ ∃ ps', StpR nodes w wid T W heap ps x.1 heap ps' ∧
    PlacesOf ps' x.2.1 (· ∈ rds.take x.2.2.val) ∧ load x.1 heap ps' ≤ load W heap ps + x.2.2.val

/-- The post of `compute_loop`: a world kept, with the same heap, whose set of reads holds the
places `rds`, the load grown by at most one per read. -/
def CLoopPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (rds : List Place)
    (r : ir.program.Program × ir.annotations.Annotations × eval.context.Tables ×
      eval.request.Request × eval.query.world.Kind × Usize × Usize ×
      eval.query.table.PlaceTable × alloc.vec.Vec (Option Usize) ×
      alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap) × alloc.vec.Vec Bool ×
      alloc.vec.Vec Bool × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
      alloc.vec.Vec eval.outcome.Place × Usize × Usize × eval.table.KeyTable ×
      eval.table.KeyTable × eval.query.canon.Renamer × eval.query.table.DepthTable ×
      eval.table.KeyTable × alloc.vec.Vec eval.query.world.Globals × eval.query.table.IdSet) :
    Prop :=
  ∃ W' reads', r = worldFields W' reads' ∧ ∃ ps', StpR nodes w wid T W heap ps W' heap ps' ∧
    PlacesOf ps' reads' (· ∈ rds) ∧ load W' heap ps' ≤ load W heap ps + rds.length

/-- **`compute_loop`**: the id of each read of the abstract step inserted into the set of
reads. -/
theorem compute_loop_spec (hwe : WfExprs nodes) {T : List Key} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place}
    {v : alloc.vec.Vec eval.outcome.Place} {rds : List Place}
    (hv : List.Forall₂ (PlaceRep nodes heap) v.val rds)
    (hroom : load W heap ps + rds.length + 2 ≤ Usize.max)
    (x : eval.query.world.World × eval.query.table.IdSet × Usize)
    (hx : CLoopInv nodes w wid T W heap ps rds x) :
    loop (fun (s1, r1, i1) => eval.query.world.World.compute_loop.body v s1 r1 i1) x ⦃
      CLoopPost nodes w wid T W heap ps rds ⦄ := by
  have hvl : v.val.length = rds.length := hv.length_eq
  apply loop.spec_decr_nat
    (measure := fun (q : eval.query.world.World × eval.query.table.IdSet × Usize) =>
      rds.length - q.2.2.val)
    (inv := CLoopInv nodes w wid T W heap ps rds)
  · rintro ⟨Wk, rk, i⟩ ⟨hi, ps', hS, hP, hl⟩
    dsimp only at hi hS hP hl ⊢
    unfold eval.query.world.World.compute_loop.body
    simp only [alloc.vec.Vec.len]
    split_ifs with hlt
    · have hil : i.val < rds.length := by scalar_tac
      step as ⟨p, hp⟩
      have hpρ : PlaceRep nodes heap p rds[i.val] := by
        have := (List.forall₂_iff_get.mp hv).2 i.val (by omega) hil
        simpa [hp] using this
      have hwk := hS.1.wf
      have hrk := hS.1.rep
      have hpk : PlaceRep nodes heap p rds[i.val] := hpρ
      have hps' : ps'.length ≤ load Wk heap ps' := by unfold load; omega
      step with id_R hwe hwk hrk hpk (by omega) as ⟨id, W2, ps2, hS2, hid, hl2⟩
      have hpre := hS2.1.pre
      have hl2' : ps2.length ≤ load W2 heap ps2 := by unfold load; omega
      step with placesOf_insert (placesOf_mono hpre hP) hid (by omega) as ⟨b, r2, hr2⟩
      step as ⟨i3, hi3⟩
      refine ⟨⟨by scalar_tac, ps2, hS.trans hS2, ?_, by scalar_tac⟩, by scalar_tac⟩
      refine placesOf_iff hr2 fun ρ => ?_
      rw [hi3, List.take_add_one, List.getElem?_eq_getElem hil, Option.toList_some]
      simp only [List.mem_append, List.mem_singleton]
    · simp only [spec_ok]
      have he : i.val = rds.length := by scalar_tac
      rw [he, List.take_length] at hP
      rw [he] at hl
      exact ⟨Wk, rk, rfl, ps', hS, hP, hl⟩
  · exact hx

end Lemma.Link.QueryWorld
