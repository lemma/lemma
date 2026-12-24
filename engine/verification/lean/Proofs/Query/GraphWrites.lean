module
public import Proofs.Query.GraphStart
public import Proofs.Query.RustGraphCore

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryTable QueryGraph HeapSpec TableSpec eval.query.graph
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry pat edge : Usize} {bound : Nat}

abbrev graphOps (host : storage.Storage M) : EdgeBuffer M :=
  ⟨table.IndexBuffer.Blanket host, plan.typing.Slot.Blanket _ host, plan.typing.Slot.Blanket _ host⟩

structure GraphHost (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (word entry pat edge : Usize) (bound : Nat) : Prop where
  width : m.bits = Usize.numBits
  merge : MergeHost host m live word entry
  pats : SlotsAt eval.query.graph.SegPat host m live pat
  edges : SlotsAt (Usize × Usize × Usize) host m live edge
  room : bound + 2 ≤ Usize.max
  cells : (bound + 1) * 96 < 2 ^ (m.bits - 1)
  start : 16 * 8 < 2 ^ (m.bits - 1)
  patternBytes : bound * pat.val < 2 ^ (m.bits - 1)
  edgeBytes : bound * edge.val < 2 ^ (m.bits - 1)

/-- A hit allocates nothing. A miss stores the pattern before registering
its position, preserving that write even if the table cannot grow. -/
theorem GraphHost.pattern (b : GraphHost host m live word entry pat edge bound)
    (here : live state prior) (paid : Passed m prior)
    {g : GraphBuilder} (ht : GraphTables g) (few : g.pats.val.length < bound)
    (p : eval.query.graph.SegPat) :
    GraphBuilder.try_pat (graphOps host) g p state ⦃ r =>
      WorldEnded m live prior id
        (do let (x,dst,_) ← GraphBuilder.try_pat directEdges g p (); ok (x,dst)) r ⦄ := by
  unfold GraphBuilder.try_pat
  obtain ⟨o, ho, -⟩ := spec_imp_exists (get_spec g.pat_index (patKeyU p) ht.pat_index)
  simp only [pat_key_eq,bind_ok,ho]
  cases o with
  | some i =>
    simp only [uncurry,bind_ok,spec_ok]
    exact WorldEnded.granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | none =>
    obtain ⟨xs,a,t,⟨dst,store,push,h1,p1⟩ | ⟨reason,store,stop⟩⟩ :=
      SlotsAt.write_bounded b.pats b.width here paid p few b.room b.patternBytes
    case inr =>
      simp only [store,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    simp only [store,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      Lemma_irPlanTypingSlot.store,push]
    refine WorldEnded.after_writes a paid ?_
    have room := b.room
    obtain ⟨v,hv,hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec g.pats p (by omega))
    rw [push,ok.injEq] at hv
    subst v
    obtain ⟨i,hi,-⟩ := usize_sub_ok (x := alloc.vec.Vec.len dst) (y := 1#usize)
      (by rw [alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length,hvv])
    have entries := ht.pat_entries.trans_lt few
    obtain ⟨⟨added,kt⟩,ins,-⟩ := spec_imp_exists (insert_spec g.pat_index (patKeyU p)
      i ht.pat_index (fun _ => by omega))
    obtain ⟨ys,c,u,⟨mark,h2,p2⟩ | ⟨reason,mark,stop⟩⟩ :=
      b.merge.mark b.width h1 p1 entries ins
    · simp only [hi,table.IndexBuffer.Blanket.remember,mark,
        Lemma_irEvalTableIndexBuffer.remember,ins,uncurry,bind_ok,spec_ok]
      exact WorldEnded.granted (c.layout b.cells b.start) h2 p2 rfl
    · simp only [hi,table.IndexBuffer.Blanket.remember,mark,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped p1 (c.layout b.cells b.start) stop rfl

/-- The pattern, index and edge vector consume a single ordered host
history. An existing edge never asks for a second vector slot. -/
theorem GraphHost.link (b : GraphHost host m live word entry pat edge bound)
    (here : live state prior) (paid : Passed m prior)
    {g : GraphBuilder} (ht : GraphTables g) (few : g.pats.val.length < bound)
    (small : g.edges.val.length < bound) {x y : Usize} (hx : x.val < g.nodes.val)
    (hy : y.val < g.nodes.val) (p : eval.query.graph.SegPat) :
    GraphBuilder.try_edge (graphOps host) g x p y state ⦃ r =>
      WorldEnded m live prior id
        (do let (added,dst) ← GraphBuilder.edge g x p y; ok (.Ok added,dst)) r ⦄ := by
  unfold GraphBuilder.edge GraphBuilder.try_edge
  simp only [(massert_ok (¬ x >= g.nodes)).mpr (by scalar_tac),
    (massert_ok (¬ y >= g.nodes)).mpr (by scalar_tac), bind_ok]
  obtain ⟨⟨r,t,s⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.pattern here paid ht few p)
  case inr =>
    change r = .Err reason at eq
    subst r
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  have room := b.room
  obtain ⟨_,d,i,dst,rfl,_,_,_,edges,_,_,_,_,_,_,tables,_⟩ :=
    spec_imp_exists (pat_spec ht p (by omega))
  simp only [d,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  simp only [directEdges] at d
  simp only [run,d,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes a paid ?_
  have size : dst.edges.val.length < bound := by rwa [edges]
  have entries := tables.edge_entries.trans_lt size
  obtain ⟨⟨added,kt⟩,ins,-⟩ := spec_imp_exists (insert_spec dst.edge_index (x,i,y)
    (alloc.vec.Vec.len dst.edges) tables.edge_index (fun _ => by omega))
  obtain ⟨ys,c,u,⟨mark,h2,p2⟩ | ⟨reason,mark,stop⟩⟩ :=
    b.merge.mark b.width h1 p1 entries ins
  case inr =>
    simp only [table.IndexBuffer.Blanket.remember,mark,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p1 (c.layout b.cells b.start) stop rfl
  simp only [table.IndexBuffer.Blanket.remember,mark,Lemma_irEvalTableIndexBuffer.remember,
    ins,uncurry,bind_ok]
  cases added
  · simp only [Bool.false_eq_true,ite_false,uncurry,bind_ok,plan.types.copied,spec_ok]
    exact WorldEnded.granted (c.layout b.cells b.start) h2 p2 rfl
  refine WorldEnded.after_writes (c.layout b.cells b.start) p1 ?_
  obtain ⟨zs,fit,v,⟨out,store,push,h3,p3⟩ | ⟨reason,store,stop⟩⟩ :=
    SlotsAt.write_bounded b.edges b.width h2 p2 (x,i,y) size b.room b.edgeBytes
  · simp only [ite_true,store,Lemma_irPlanTypingSlot.store,push,uncurry,bind_ok,
      plan.types.copied,spec_ok]
    exact WorldEnded.granted fit h3 p3 rfl
  · simp only [ite_true,store,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p2 fit stop rfl

/-- A cached terminal is returned without allocating. The first terminal
only needs an insertion into the end set. -/
theorem GraphHost.terminal (b : GraphHost host m live word entry pat edge bound)
    (here : live state prior) (paid : Passed m prior)
    {g : GraphBuilder} {ends : List Nat} (rep : IdSetRep g.ends ends)
    (few : ends.length < bound) (space : g.nodes.val + 1 ≤ Usize.max) :
    GraphBuilder.try_end_node (table.IndexBuffer.Blanket host) g state ⦃ r =>
      WorldEnded m live prior id
        (do let (n,dst) ← GraphBuilder.end_node g; ok (.Ok n,dst)) r ⦄ := by
  unfold GraphBuilder.end_node GraphBuilder.try_end_node
  cases g.last with
  | some n =>
    simp only [uncurry,bind_ok,plan.types.copied,spec_ok]
    exact WorldEnded.granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | none =>
    obtain ⟨⟨n,dst⟩,fresh,hn,count,_,_,_,_,_,_,preserved⟩ :=
      spec_imp_exists (fresh_spec g space)
    simp only at hn count preserved
    have room := b.room
    have endsRep : IdSetRep dst.ends ends := by rwa [preserved]
    obtain ⟨xs,a,t,⟨added,out,run,h1,p1,direct⟩ | ⟨reason,out,run,stop⟩⟩ :=
      b.merge.decision_insert b.width here paid endsRep few (by omega) n
    · simp only [fresh,uncurry,bind_ok,GraphBuilder.try_end]
      rw [(massert_ok _).mpr (by scalar_tac)]
      simp only [run,direct_insert_id,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        plan.types.copied,spec_ok]
      exact WorldEnded.granted (a.layout b.cells b.start) h1 p1 rfl
    · simp only [fresh,uncurry,bind_ok,GraphBuilder.try_end]
      rw [(massert_ok _).mpr (by scalar_tac)]
      simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid (a.layout b.cells b.start) stop rfl

end Lemma.Ir.Execution
