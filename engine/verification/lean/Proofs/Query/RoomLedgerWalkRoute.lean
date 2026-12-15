module
public import Proofs.Query.RustCloseBaseL
public import Proofs.Query.RoomLedgerWalkAllocation

/-! The room of the walks, route B (rw-run-8, job 1): **the keys `Machine::route` interns at a node
whose root is the empty key** (`base_len = 0`, `b = 0`) are held by the heap.

`route` (machine.rs 203) interns `path_of(segs[base_len..len])`, the part of the path of the read
`q` after the root of its node up to its innermost root. At `b = 0` that part is
`ρ.path.take n`, a prefix of the path of the instance of the read, which the heap holds
(`PlaceRep`: the frame of the read is a cell, its instance a cell, its path a path of the heap), and
every prefix of a path the heap holds is held (`Encode.pathRep_prefixes`). So at `b = 0` `route`
adds no cell, and no cover of the universe is asked (`path_of_route_L`, through `path_of_heldL`).
At `0 < b` the part is a key from the empty key, not a prefix of the read's path, and its prefixes
are asked of the universe (`path_of_specL`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {wid : Bool} {G : List Key → Prop}

/-- The path of the instance of a frame of the heap is a path of the heap. -/
theorem frameRep_pathRep {heap : eval.heap.Heap} {i : Nat} {Φ : Frame}
    (h : FrameRep nodes heap i Φ) : ∃ j, PathRep heap j Φ.instance.path := by
  cases h with
  | root _ hj =>
    cases hj with
    | mk _ _ hp => exact ⟨_, hp⟩
  | cons _ hj =>
    cases hj with
    | mk _ _ hp => exact ⟨_, hp⟩

/-- **The path of the instance of a place of the heap is held.** -/
theorem placeRep_pathRep {heap : eval.heap.Heap} {q : eval.outcome.Place} {ρ : Place}
    (h : PlaceRep nodes heap q ρ) : ∃ j, PathRep heap j ρ.frame.instance.path :=
  frameRep_pathRep h.1

/-- **The key `route` interns at a node whose root is the empty key is held** (`b = 0`): it is
`(ρ.path.drop 0).take (n - 0)`, a prefix of the path of the instance of the read, which the heap
holds. -/
theorem route_key_held_zero {heap : eval.heap.Heap} {q : eval.outcome.Place} {ρ : Place}
    (hp : PlaceRep nodes heap q ρ) (n : Nat) :
    ∃ j, PathRep heap j ((ρ.frame.instance.path.drop 0).take (n - 0)) := by
  obtain ⟨i, hi⟩ := placeRep_pathRep hp
  refine pathRep_prefix_held hi ?_
  simp only [List.drop_zero, Nat.sub_zero]
  exact List.take_prefix _ _

/-- **`path_of` of the key `route` interns, in the ledger** (the step of `route_specL`): from a node
whose root is `b` parts long, the key `(ρ.path.drop b).take (n - b)` of the read `ρ` of the heap.
At `b = 0` it is held (`route_key_held_zero`, `path_of_heldL`: no cell added, no cover asked);
at `0 < b` its prefixes are covered (`hU`, `path_of_specL`). -/
theorem path_of_route_L {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {T : List Key} (hM : MWorldL nodes Λ ctx w wid G W heap ps T) {q : eval.outcome.Place}
    {ρ : Place} (hp : PlaceRep nodes heap q ρ) (b n : Nat) (segs : Slice eval.heap.Seg)
    (hs : List.Forall₂ SegRep segs.val ((ρ.frame.instance.path.drop b).take (n - b)))
    (hroom : heap.cells.val.length + segs.val.length < Usize.max)
    (hU : 0 < b → KeysCover Λ.U T ((ρ.frame.instance.path.drop b).take (n - b))) :
    eval.query.canon.path_of heap segs ⦃ r =>
      PathRep r.2 r.1.val ((ρ.frame.instance.path.drop b).take (n - b)) ∧
      MStepL nodes Λ ctx w wid G W heap ps T W r.2 ps T ⦄ := by
  rcases Nat.eq_zero_or_pos b with h0 | hb
  · subst h0
    exact path_of_heldL hM segs _ hs hroom (route_key_held_zero hp n)
  · exact path_of_specL hM segs _ hs hroom (hU hb)

/-- A previous edge holds its label. Hash-consing still reuses it after the heap grows,
including when the second close starts with a fresh edge index. -/
theorem route_prior_edge_no_cells {vals : List eval.request.ReqVal} {h heap : eval.heap.Heap}
    {ps : List Place} {cl : eval.query.machine.Closed} {a : AClosed}
    (hc : ClosedRep vals h ps cl a) (he : HeapExtends h heap) {src dst : Nat} {k : Key}
    (hedge : (src, k, dst) ∈ a.edges) (hw : WfHeap nodes heap)
    (segs : Slice eval.heap.Seg) (hs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + segs.val.length < Usize.max) :
    eval.query.canon.path_of heap segs ⦃ r => PathRep r.2 r.1.val k ∧
      r.2.cells.val.length = heap.cells.val.length ⦄ := by
  obtain ⟨edge, -, hr⟩ := Encode.List.Forall₂.exists_of_mem_right' hc.edges hedge
  refine spec_mono (path_of_new_spec heap hw segs k hs hroom) ?_
  rintro ⟨p, heap'⟩ ⟨ext, wf, hp, -, -, hn⟩
  exact ⟨hp, newPrefixes_held_len wf ext hn ⟨edge.path.val, heapExtends_path he hr.2.1⟩⟩

end Lemma.Link.QueryClose
