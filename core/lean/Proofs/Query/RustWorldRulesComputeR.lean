module
public import Proofs.Query.RustWorldRulesCongr
public import Proofs.Query.RustWorldRulesHyp

/-! Part C9b of goal 5, run 16: **`World::compute`** (world.rs) as a chain of its parts: `astep`, the
reads of the abstract step (`compute_loop`), `given_rules`, `element_rules`, `pick_rules`,
`body_rules`, `key_rules`, `elements`, and the family of a `Top` record. Each part's model is stated
at the map of the world it leaves; the places each part finishes keep their records
(`recOf_agree`), so every model is the same at the map of the end (`*_congr` of
RustWorldRulesCongr.lean). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Ir.RecordJoin Lemma.Ir.Record

variable {nodes : List ir.program.Node} {w : World} {wid : Bool}

/-! ## Bounds -/

theorem grows_keyRulesF {g : Nat → Nat} (hg : Grows g) (K : Nat) : Grows (keyRulesF g K) := by
  have hB := grows_keyF hg K
  have hR := grows_recF hg
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold keyRulesF
    exact (iterate_mono hB _ (hR.1 hab)).trans (iterate_le_iterate hB (hR.1 hab) _)
  · exact (hR.2 n).trans (le_iterate hB _ _)

theorem grows_elemsF {g : Nat → Nat} (hg : Grows g) : Grows (elemsF g) := by
  have hE := grows_elsF hg
  have hF := grows_findF hg
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold elemsF
    exact hF.1 (hE.1 (hE.1 (hE.1 (hE.1 (by
      have := Nat.mul_le_mul hab hab
      omega)))))
  · unfold elemsF
    have h1 := hE.2 (n + 4 * (n * n))
    have h2 := hE.2 (elsF g (n + 4 * (n * n)))
    have h3 := hE.2 (elsF g (elsF g (n + 4 * (n * n))))
    have h4 := hE.2 (elsF g (elsF g (elsF g (n + 4 * (n * n)))))
    have h5 := hF.2 (elsF g (elsF g (elsF g (elsF g (n + 4 * (n * n))))))
    omega

theorem grows_astepB {g ga : Nat → Nat} (hg : Grows g) (hga : Grows ga) (K : Nat) :
    Grows (astepB g ga K) := by
  have hH := grows_roundH hg hga
  have hR := grows_recF hg
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold astepB
    exact (iterate_mono hH _) ((iterate_mono hR _) (by omega))
  · unfold astepB
    have h1 := le_iterate hR K (n + 1)
    have h2 := le_iterate hH (K + 1) ((recF g)^[K] (n + 1))
    omega

/-- The bound of the load after `compute` at a place that demands at most `Fc` places, with request
values of cost at most `Kq` and keys of at most `Kk` places: `astep`, the reads of the step, then
each rule, then `rows_given` and the id of the place. -/
def compB (g ga : Nat → Nat) (Kq Kk Fc L : Nat) : Nat :=
  elemsF g (keyRulesF g Kk (bodyF g (pickF g (pickF g (givF g Kq (astepB g ga Fc L + Fc)))))) + 3

theorem grows_compB {g ga : Nat → Nat} (hg : Grows g) (hga : Grows ga) (Kq Kk Fc : Nat) :
    Grows (compB g ga Kq Kk Fc) := by
  have h1 := grows_astepB hg hga Fc
  have h2 := grows_givF hg Kq
  have h3 := grows_pickF hg
  have h4 := grows_bodyF hg
  have h5 := grows_keyRulesF hg Kk
  have h6 := grows_elemsF hg
  refine ⟨fun a b hab => ?_, fun n => ?_⟩
  · unfold compB
    have := h6.1 (h5.1 (h4.1 (h3.1 (h3.1 (h2.1 (show astepB g ga Fc a + Fc ≤
      astepB g ga Fc b + Fc by have := h1.1 hab; omega))))))
    omega
  · unfold compB
    have a1 := h1.2 n
    have a2 := h2.2 (astepB g ga Fc n + Fc)
    have a3 := h3.2 (givF g Kq (astepB g ga Fc n + Fc))
    have a4 := h3.2 (pickF g (givF g Kq (astepB g ga Fc n + Fc)))
    have a5 := h4.2 (pickF g (pickF g (givF g Kq (astepB g ga Fc n + Fc))))
    have a6 := h5.2 (bodyF g (pickF g (pickF g (givF g Kq (astepB g ga Fc n + Fc)))))
    have a7 := h6.2 (keyRulesF g Kk (bodyF g (pickF g (pickF g (givF g Kq
      (astepB g ga Fc n + Fc))))))
    omega

/-- The room of `compute`: that of `given_rules` at the bound of the end (`walkG` grows). -/
def compRoom (g ga : Nat → Nat) (Kq Kk Fc L : Nat) : Nat :=
  12 * walkG g (compB g ga Kq Kk Fc L) + 2 ^ 34 + 8

/-! ## The world of `compute_loop` -/

theorem world_eta (W : eval.query.world.World) :
    eval.query.world.World.mk (eval.context.Ctx.mk W.ctx.program W.ctx.annotations W.ctx.tables
      W.ctx.request) W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished W.waiting
      W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths W.globals
      W.global_sets = W := rfl

/-! ## Sets from the Rust sets -/

theorem placesOf_nil {ps : List Place} {s : eval.query.table.IdSet} (h : IdSetRep s []) :
    PlacesOf ps s (fun _ => False) :=
  ⟨[], h, fun _ hx => (List.not_mem_nil hx).elim, fun σ => by simp⟩

theorem thunksOf_nil {heap : eval.heap.Heap} {s : eval.query.table.IdSet} (h : IdSetRep s []) :
    ThunksOf nodes heap s (fun _ => False) :=
  ⟨[], h, fun _ hx => (List.not_mem_nil hx).elim, fun t => by simp⟩

/-- The places of a set are places of the table. -/
theorem placesOf_mem {ps : List Place} {s : eval.query.table.IdSet} {S : Place → Prop}
    (h : PlacesOf ps s S) {σ : Place} (hσ : S σ) : σ ∈ ps := by
  obtain ⟨xs, -, -, hS⟩ := h
  obtain ⟨x, -, hx⟩ := (hS σ).mp hσ
  exact List.mem_of_getElem? hx

/-! ## The post -/

/-- The places whose records `compute` reads: those each rule finishes. -/
noncomputable def cFin (w : World) (R : Place → ARec) (π : Place) (rd : List Place) :
    List Place :=
  elemFin R π ++ pickFin R π ++ bodyFin R π ++ keyFin π ++ fallbackFin w π ++ elemsFin w R π rd

/-- The places that the units of a supplied value name read, among the places of the table. -/
noncomputable def urOf (w : World) (π : Place) (ps : List Place) : List Place :=
  ps.filter fun σ => decide (SupRead w π σ)

/-- What a record `rc` that `compute` returns for `π` is, in the world `W` of the places `ps` it
leaves, with the map `R` of that world: the rep the same as `aComputeRep`, the elements, families,
reads and global reads of `aCompute` with the rep `C` and the reads `rds` of the abstract step, and
the places that the rules read finished, the pending elements of a `Top` list of `unique`/`index`
exact. -/
def CompOk (nodes : List ir.program.Node) (w : World) (π : Place) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (C : ARep) (rds : List Place)
    (rc : eval.query.table.Record) : Prop :=
  (∃ C', RepRep nodes heap rc.rep C' ∧
    ARep.Same C' (aComputeRep w C (recOf nodes W heap ps) π)) ∧
  ThunksOf nodes heap rc.elems
    (fun t => t ∈ (aCompute w C rds (urOf w π ps) (recOf nodes W heap ps) π).elems) ∧
  PlacesOf ps rc.families
    (fun σ => σ ∈ (aCompute w C rds (urOf w π ps) (recOf nodes W heap ps) π).families) ∧
  PlacesOf ps rc.reads
    (fun σ => σ ∈ readsOf w rds (urOf w π ps) (recOf nodes W heap ps) π) ∧
  rc.global = decide (OpenGiven w π) ∧
  (∀ σ ∈ cFin w (recOf nodes W heap ps) π (readsOf w rds (urOf w π ps) (recOf nodes W heap ps) π),
    ∃ a, FinRec nodes W heap ps σ a) ∧
  KeyExact w (recOf nodes W heap ps) π ∧ (∀ σ, SupRead w π σ → σ ∈ ps)

/-- **What `compute` at `π` gives** from the world `W` of the places `ps`: the world kept but for the
places asked for by the id of `π` and the places wanted (`AStp`), within the bound `B`; a record
(`CompOk`, for a result `C`, `rds` of the abstract step, `AStepSets`) with the places wanted kept
and the places asked for by `π` finished; or a place not finished that `π` demands or, at an
unknown element, its list place (`DemE`), with the places wanted, each demanded by `π`, and every
place asked for by `π` finished, the place or one of the places wanted. -/
def CompPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key) (π : Place)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (B : Nat)
    (r : core.result.Result eval.query.table.Record eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap) : Prop :=
  ∃ (id : Nat) (ps' : List Place), ps'[id]? = some π ∧
    AStp nodes w wid T id W heap ps { r.2.1 with wanted := W.wanted } r.2.2 ps' ∧
    CellsSmall r.2.2 ∧ load r.2.1 r.2.2 ps' ≤ B ∧
    match r.1 with
    | .Ok rc => r.2.1.wanted = W.wanted ∧
        (∀ v : alloc.vec.Vec eval.outcome.Place, r.2.1.asked.val[id]? = some v →
          AllFin nodes r.2.2 r.2.1 ps' v.val) ∧
        ∃ C rds, QueryAStep.AStepSets w π C rds ∧ CompOk nodes w π r.2.1 r.2.2 ps' C rds rc
    | .Err x => (∃ σ, PlaceRep nodes r.2.2 x σ ∧ DemE w π σ ∧ Unfin r.2.1 ps' σ) ∧
        (∀ y ∈ r.2.1.wanted.val, ∃ σ', PlaceRep nodes r.2.2 y σ' ∧ Demands w π σ') ∧
        r.2.1.wanted.val.length ≤ B ∧
        ∀ v : alloc.vec.Vec eval.outcome.Place, r.2.1.asked.val[id]? = some v →
          FinOr nodes r.2.2 r.2.1 ps' v.val (x :: r.2.1.wanted.val)

/-- **Premise (part C9d, `rows_given_spec` of RustWorldGlobalReq.lean): `World::rows_given` keeps the
heap small** (it interns one path cell, `gv_path_push_small`). -/
def RowsGivenSmall (nodes : List ir.program.Node) (w : World) : Prop :=
  ∀ (W : eval.query.world.World) (heap : eval.heap.Heap) (pi : eval.outcome.Place) (π : Place),
    nodes = W.ctx.program.exprs.nodes.val → Encode.CtxAgree W.ctx w.ctx.prog w.ctx.ann →
    WfHeap nodes heap → RequestRep heap W.ctx.request w.ctx.req → PlaceRep nodes heap pi π →
    heap.cells.val.length + 2 ≤ Usize.max → CellsSmall heap →
    eval.query.world.World.rows_given W heap pi ⦃ r => CellsSmall r.2 ⦄

end Lemma.Link.QueryWorld
