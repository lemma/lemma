module
public import Proofs.Query.RustCloseLoopInv
public import Proofs.Query.RustCloseOrd
public import Proofs.Plan.MeasuresBuiltin

/-! Part C10a of goal 5, run 7: **the loop of `close`** (`close_loop_specL`).

The loop takes the last pair `(node, c)` of the work list and visits the place `π` of `c` in
`node` (`visit_specL`). It keeps `CloseInv`: the place visited is `Met` (so every premise of
`visit_specL` about it holds: `canon_facts` for `GoodP`, `Region`, `NoZ`), every place met new is
`Met` (from `VisitNew`: a read of `π` routed, its entry, or a place of the `Globals`), and the pair
popped is now `Visited`. It ends: `|work| + 2 * (metBound D - pcount a)` falls by `1 + |xs|` at each
visit (`WorkMet`), and `pcount a ≤ metBound D` at every state (`pcount_le`), a number of the
finite set `D` alone. The rooms of `visit_specL` are a premise on the states of the loop
(`VRoomL`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {L : Limits} {wid : Bool}

/-- A machine with fewer pairs on its work list keeps the representation. -/
theorem machRep_work {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {M : eval.query.machine.Machine} {a : AClosed} (h : MachRep vals heap ps M a)
    {v : alloc.vec.Vec (Usize × Usize)} (hv : ∀ q ∈ v.val, q ∈ M.work.val) :
    MachRep vals heap ps { M with work := v } a :=
  ⟨h.out, h.nodesWf, h.nodesGet, h.nodesAll, h.classesWf, h.classesGet, h.classesAll, h.edgesWf,
    h.edgesGet, h.ctx0, fun q hq => h.work q (hv q hq), h.classesNz, h.edgesNd⟩

/-- A place met is on the stack of the run, so in `D`. -/
theorem met_inD {π₀ : Place} {D : Finset Place} {G : List Key → Prop}
    (hAO : AskOk w A wid G (GA w π₀) D) {T : List Key} (hG : G T) {ps : List Place}
    {W : eval.query.world.World} {a : AClosed} {n : Nat} {σ : Place}
    (h : Met w π₀ T ps W a n σ) : σ ∈ D :=
  let ⟨ρ, h1, h2⟩ := h.1
  hAO.inD T σ hG (Or.inr ⟨ρ, h1, h2⟩)

/-- A pair of the work list: a node of the closure and a place met in it. -/
theorem work_place {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    {M : eval.query.machine.Machine} {a : AClosed} (h : MachRep vals heap ps M a)
    {x : Usize × Usize} (hx : x ∈ M.work.val) :
    x.1.val < a.nodes ∧ ∃ π, ps[x.2.val]? = some π ∧ π ∈ a.places x.1.val := by
  obtain ⟨s, xs, hs, hxs, hc⟩ := h.work x hx
  obtain ⟨πs, hπs, hids⟩ := h.out.places _ _ hs
  refine ⟨?_, ?_⟩
  · rw [← h.out.placesLen]; exact (List.getElem?_eq_some_iff.mp hs).1
  · have e : πs = xs := hπs.1.symm.trans hxs.1
    subst e
    obtain ⟨π, hπ, hr⟩ := forall₂_mem_left hids hc
    exact ⟨π, hr, hπ⟩

end Lemma.Link.QueryClose
