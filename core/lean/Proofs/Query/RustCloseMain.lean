module
public import Proofs.Query.RustCloseLoop

/-! Part C10a of goal 5, run 7: **`close`** (`close_specL`).

`close` makes node 0 (no entry, the empty root), follows the entry when the closure has it
(`starts_specL`), routes it from node 0 (`route_specL`, node 0 needs no place: its root is empty),
and runs the loop (`close_loop_specL`). At the end the work list is empty and `CloseInv` holds:
`MachRep` gives `ClosedRep` of the closure returned, `CWorld` gives `WfHeap` of the heap returned
(what `needed_graph_closed` consumes), and every place met is `Visited`. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {L : Limits} {wid : Bool}

/-- The closure of `close` before any place: node 0 alone, with the empty root and no entry. -/
def aInit (kind : ClosureKind) : AClosed :=
  ⟨kind, 1, fun _ => [], fun _ => none, [], fun _ => [], []⟩

/-- **The machine `close` starts with** stands for `aInit`. -/
theorem machRep_init {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {ps : List Place}
    (hw : WfHeap nodes heap) {k : eval.query.machine.Closure} {kind : ClosureKind}
    (hk : KindRep k kind) {kt : eval.table.KeyTable} (hkt : kt.entries.val = [])
    (hwk : WfKeyTable kt) {s : eval.query.table.IdSet} (hs : IdSetRep s [])
    {cs : alloc.vec.Vec eval.query.machine.Context} {x0 : eval.query.machine.Context}
    (hcs : cs.val = [x0]) (hx0 : x0.entry = none) (hb0 : x0.base = 0#usize)
    (hl0 : x0.base_len = 0#usize) {pl : alloc.vec.Vec eval.query.table.IdSet}
    (hpl : pl.val = [s]) :
    MachRep vals heap ps
      { out :=
          { closure := k, contexts := cs, edges := alloc.vec.Vec.new _,
            givens := alloc.vec.Vec.new _, places := pl },
        nodes := kt, edge_index := kt, classes := kt, work := alloc.vec.Vec.new _ }
      (aInit kind) := by
  have hctx : ∀ n x, cs.val[n]? = some x → n = 0 ∧ x = x0 := by
    intro n x h
    rw [hcs] at h
    cases n with
    | zero => simp at h; exact ⟨rfl, h.symm⟩
    | succ n => simp at h
  refine ⟨⟨hk, by simp [hcs, aInit], by simp [hpl, aInit], fun n x h => ?_, List.Forall₂.nil,
    fun n s' h => ?_, List.Forall₂.nil⟩, hwk, ?_, ?_, hwk, ?_, ?_, hwk, ?_, ?_, ?_, ?_,
    List.nodup_nil⟩
  · obtain ⟨-, rfl⟩ := hctx n x h
    refine ⟨?_, by simp [hl0, aInit], ?_⟩
    · rw [hb0]; exact PathRep.nil hw.1
    · simp only [hx0, aInit]; exact trivial
  · rw [hpl] at h
    cases n with
    | zero =>
      simp at h
      subst h
      exact ⟨[], hs, List.Forall₂.nil⟩
    | succ n => simp at h
  · intro c b d n h; rw [keyGet_nil hkt] at h; cases h
  · intro n x c h he
    rw [(hctx n x h).2, hx0] at he
    cases he
  · intro r b d n h; rw [keyGet_nil hkt] at h; cases h
  · intro n x hn h
    exact absurd (hctx n x h).1 hn
  · intro f p t
    rw [keyGet_nil hkt]
    simp
  · exact ⟨x0, by rw [hcs]; rfl, hx0, by rw [hb0]; rfl⟩
  · intro q hq; simp at hq
  · intro r b d n h; rw [keyGet_nil hkt] at h; cases h

/-- **The order before the loop when the entry is not followed**: nothing met. -/
theorem closeOrd_init {π₀ : Place} {kind : ClosureKind} (hnf : ¬ Follows w kind π₀) :
    CloseOrd w π₀ kind (aInit kind) (fun _ _ => 0) (fun _ => 0) 0 := by
  refine ⟨fun hf => absurd hf hnf, fun _ _ _ _ => le_rfl, fun e he => by simp [aInit] at he,
    fun n p _ hp => by simp [aInit] at hp, fun e he => by simp [aInit] at he,
    fun n p _ hp => by simp [aInit] at hp⟩

/-- **The entry routed from node 0 is met in node 0** when its path has no position `0` (no root):
its innermost root is the root of node 0. -/
theorem routeStep_entry {π₀ π' : Place} {kind : ClosureKind} {a' : AClosed}
    (hP0 : Segment.position 0 ∉ π₀.frame.instance.path) (h : RouteStep (aInit kind) 0 π₀ π' a') :
    π' = π₀ ∧ a' = cMeet (aInit kind) 0 π₀ := by
  rcases h with ⟨-, h1, h2⟩ | ⟨len, a1, t, hl, hinn, -⟩
  · exact ⟨h1, h2⟩
  · exfalso
    have hl' : 0 < len := by simpa [aInit] using hl
    rcases hinn with ⟨h0, -⟩ | ⟨hr, -⟩
    · omega
    · obtain ⟨-, l, -, hp⟩ := hr
      exact hP0 (List.mem_of_getElem? hp)

/-- **The order before the loop when the entry is followed**: the entry met in node 0 at the time
`0`. -/
theorem closeOrd_entry {π₀ : Place} {kind : ClosureKind} (hf : Follows w kind π₀) :
    CloseOrd w π₀ kind (cMeet (aInit kind) 0 π₀) (fun _ _ => 0) (fun _ => 0) 0 := by
  have hpl : ∀ n p, p ∈ (cMeet (aInit kind) 0 π₀).places n → n = 0 ∧ p = π₀ := by
    intro n p hp
    rcases mem_cMeet_cases hp with h | h
    · simp [aInit] at h
    · exact h
  refine ⟨fun _ => mem_cMeet _ _ _, fun _ _ _ _ => le_rfl, fun e he => ?_, fun n p _ hp => ?_,
    fun e he => ?_, fun n p _ hp => ?_⟩
  · simp [cMeet, aInit] at he
  · obtain ⟨rfl, rfl⟩ := hpl n p hp
    exact Or.inl ⟨rfl, rfl, hf⟩
  · simp [cMeet, aInit] at he
  · obtain ⟨rfl, rfl⟩ := hpl n p hp
    exact ⟨[], [], CWalk.nil 0, fun x hx => by cases hx⟩

end Lemma.Link.QueryClose
