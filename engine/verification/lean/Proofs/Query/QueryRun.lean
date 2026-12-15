module
public import Proofs.Query.RustCloseRecord
public import Proofs.Query.RustCloseGiven
public import Proofs.Query.RustCloseNoZero
public import Proofs.Query.RustCloseCompose
public import Proofs.Query.RustCloseGlobalDone
public import Proofs.Query.RustCloseMet
public import Proofs.Query.RustCloseWork
public import Proofs.Query.RustCloseVisitLoop
public import Proofs.Query.RustCloseVisit
public import Proofs.Query.RustCloseGlobalsRun
public import Proofs.Query.RustWorldGlobalFirst
public import Proofs.Query.RustCloseGlobalRead
public import Proofs.Query.RustCloseVisitGlobal
public import Proofs.Query.RustCloseVisitFull
public import Proofs.Query.RustCloseSem
public import Proofs.Query.RustCloseRouteClass
public import Proofs.Query.RustCloseOrd
public import Proofs.Query.RustCloseClosed
public import Proofs.Query.RustCloseTab
public import Proofs.Query.RoomLedgerWorld

/-! Part C10a of goal 5, run 1: **the run model `QueryRun`** (proof plan section 6, RO1), defined
from the state that `close` keeps, not as a parallel model. A run of `query` (`close` over the
widening world) or of `must` (the accepting world) is a sequence of states of the world of the Rust,
its heap and the Lean data that stand for them: the places of the table `ps`, the roots met `T`
(a table of the run `G`: `QRun` for `query`, `MRun` for `must`), and, for `close`, the machine with
the Lean closure `a` built so far. Every field is a premise or a post of a proven spec (`EnsureAt`,
`global_reads_spec`, `meet_spec`, `class_node_spec`, `node_of_specL`, `machRep_edge`, run 2:
`canonical_of_specC`, `route_specL`, `record_specC`), so a state of the run is exactly a state that
those specs carry from one call to the next. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Link.QueryTable Lemma.Link.QueryWorld

/-- A state of a run: the world of the Rust and its heap, the places of its table and the roots
met, and the machine of `close` with the Lean closure built so far. -/
structure RunState where
  W : eval.query.world.World
  heap : eval.heap.Heap
  ps : List Place
  T : List Key
  M : eval.query.machine.Machine
  a : AClosed

/-- **The world part of a run** (shared by `query` and `must`): from the heap `heap0` that the run
starts from (the heap after `total`), the heap extended, and the world between two calls of the
machine (`CWorld`: the context kept, the request of the context standing for that of the world `w`
on a well formed heap with small cells, the world of the Rust standing for `w` over `ps` and `T`,
`T` a table of the run `G`, no place waiting and none wanted). -/
structure WorldRun (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (wid : Bool)
    (G : List Key → Prop) (heap0 : eval.heap.Heap) (st : RunState) : Prop where
  ext : HeapExtends heap0 st.heap
  cw : CWorld nodes ctx w wid G st.W st.heap st.ps st.T

/-- **`QueryRun`**: a state of `close` in the run of the entry `e` of `query`: the world part over
the widening world and the tables of the run (`QRun`), and the machine standing for the closure
`a` built so far, each node with an entry at the innermost root of its entry, the roots of the nodes
fixed by the table `T` (`NodesFixed`). -/
structure QueryRun (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (c : Lemma.Ir.Ctx)
    (A : Annotations) (L : Limits) (e : Lemma.Ir.Entry) (heap0 : eval.heap.Heap) (st : RunState) :
    Prop where
  world : WorldRun nodes ctx (c.widening A L) true (QRun c A L e) heap0 st
  mach : MachRep ctx.request.values.val st.heap st.ps st.M st.a
  entryBase : EntryBase st.a
  fixed : NodesFixed (c.widening A L) st.T st.a

/-- The world part of a run of `must` (the accepting world, the tables `MRun`): what C10b's
machine keeps besides its own stack. -/
abbrev MustRun (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (c : Lemma.Ir.Ctx)
    (A : Annotations) (L : Limits) (e : Lemma.Ir.Entry) (heap0 : eval.heap.Heap) (st : RunState) :
    Prop :=
  WorldRun nodes ctx (c.accepting A L) false (MRun c A L e) heap0 st

/-! ## What a state of the run gives at once -/

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {c : Lemma.Ir.Ctx}
  {A : Annotations} {L : Limits} {e : Lemma.Ir.Entry} {heap0 : eval.heap.Heap} {st : RunState}

/-- The places of the table of a state are distinct. -/
theorem QueryRun.nodup (h : QueryRun nodes ctx c A L e heap0 st) : st.ps.Nodup :=
  h.world.cw.rep.table.2.1

/-- Node 0 of a state has the empty root and no entry. -/
theorem QueryRun.node0 (h : QueryRun nodes ctx c A L e heap0 st) :
    0 < st.a.nodes ∧ st.a.base 0 = [] ∧ st.a.entry 0 = none :=
  QueryClose.node0 h.mach h.world.cw.wf

/-- Every place met in a node of a state is a place of the table. -/
theorem QueryRun.places_mem (h : QueryRun nodes ctx c A L e heap0 st) {n : Nat} {π : Place}
    (hn : n < st.a.nodes) (hπ : π ∈ st.a.places n) : π ∈ st.ps := by
  have hl : n < st.M.out.places.val.length := by rw [h.mach.out.placesLen]; exact hn
  obtain ⟨xs, -, hids⟩ := h.mach.out.places n _ (List.getElem?_eq_getElem hl)
  obtain ⟨i, -, hi⟩ := forall₂_mem_right hids hπ
  exact List.mem_of_getElem? hi

end Lemma.Link.QueryClose
