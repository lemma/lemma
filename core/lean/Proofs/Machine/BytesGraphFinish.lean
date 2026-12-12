module
public import Proofs.Machine.BytesGraphLoops

/-! Storage of the raw and pruned graphs. Counts are logical lengths.
Capacities use the same per-allocation growth assumption as VecFits. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Link.HeapSpec
open Lemma.Link.QueryGraph Lemma.Link.QueryGraphKnown Lemma.eval.query.graph Lemma.eval.table

namespace Lemma.Machine

/-- Either allocation may still be live. For a stack the length parameter
is its high water, including earlier pushes. The byte-vector minimum is eight. -/
def GraphRoom (n width : Nat) : Prop :=
  VecFits n width ∧ ∀ old next : Nat, old ≤ max 8 (2*n+4) → next ≤ max 8 (2*n+4) →
    old * width ≤ isizeMax ∧ next * width ≤ isizeMax

theorem graphRoom {n width} (fit : VecFits n width) (small : width ≤ 40) : GraphRoom n width := by
  have cap : max 8 (2*n+4) * width ≤ isizeMax := by
    rcases max_choice 8 (2*n+4) with h | h <;> rw [h]
    · unfold isizeMax; omega
    · exact fit
  exact ⟨fit,fun _ _ h k => ⟨(Nat.mul_le_mul_right _ h).trans cap,
    (Nat.mul_le_mul_right _ k).trans cap⟩⟩

theorem graphFit {n width} (count : n ≤ graphLimit) (small : width ≤ 40) : VecFits n width :=
  VecFits.mono (show VecFits graphLimit 40 by unfold VecFits; decide) count small

/-- Old slots, new slots and entries at every insert, including a lookup
hit that retained an earlier allocation. -/
structure GraphIndex (t : KeyTable) : Prop where
  room : IndexRoom t
  entries : GraphRoom t.entries.val.length keyEntryBytes
  slots : GraphRoom t.slots.val.length slotBytes

def IndexHistory (first last : KeyTable) : Prop :=
  Inserts first last ∧ GraphIndex last ∧ ∀ t, Inserts first t → Inserts t last → GraphIndex t

theorem graphIndex {first t : KeyTable} (word : Usize.max = 2 ^ 64 - 1) (new : KeyTable.new = ok first)
    (path : Inserts first t) (cap : t.entries.val.length ≤ graphLimit) : GraphIndex t := by
  have entry := graphFit cap (show keyEntryBytes ≤ 40 by decide)
  have size : VecFits (max 16 (4 * t.entries.val.length)) slotBytes := by
    unfold graphLimit at cap
    unfold VecFits slotBytes isizeMax
    omega
  have slots := (path.slots new cap word).2
  exact ⟨⟨entry,size⟩,graphRoom entry (by decide),graphRoom (VecFits.mono size slots le_rfl) (by decide)⟩

theorem indexHistory {first t : KeyTable} (word : Usize.max = 2 ^ 64 - 1) (new : KeyTable.new = ok first)
    (path : Inserts first t) (cap : t.entries.val.length ≤ graphLimit) : IndexHistory first t :=
  ⟨path,graphIndex word new path cap,fun _ pre post => graphIndex word new pre (post.length.trans cap)⟩

structure RawStorage (start b : GraphBuilder) : Prop where
  growth : Growth start b
  keys : IndexHistory start.keys b.keys
  patIndex : IndexHistory start.pat_index b.pat_index
  edgeIndex : IndexHistory start.edge_index b.edge_index
  endIndex : IndexHistory start.ends.index b.ends.index
  pats : GraphRoom b.pats.val.length 24
  triples : GraphRoom b.edges.val.length 24
  ends : GraphRoom b.ends.items.val.length idBytes

theorem RawStorage.prefix {start b : GraphBuilder} (h : RawStorage start b) (x : GraphBuilder)
    (pre : Growth start x) (post : Growth x b) : BuilderBytes x := by
  exact ⟨(h.keys.2.2 _ pre.keys post.keys).room,VecFits.mono h.pats.1 post.patterns le_rfl,
    (h.patIndex.2.2 _ pre.patIndex post.patIndex).room,VecFits.mono h.triples.1 post.edges le_rfl,
    (h.edgeIndex.2.2 _ pre.edgeIndex post.edgeIndex).room,
    VecFits.mono h.ends.1 post.ends le_rfl,(h.endIndex.2.2 _ pre.endIndex post.endIndex).room⟩

theorem rawStorage {start b : GraphBuilder} {A : Built} (word : Usize.max = 2 ^ 64 - 1)
    (new : GraphBuilder.new = ok start) (path : Growth start b) (rep : BuilderRep b A)
    (sz : Sz b graphLimit) (ends : A.ends.length ≤ 1) : RawStorage start b := by
  unfold GraphBuilder.new at new
  obtain ⟨t,kt,new⟩ := (bind_eq_ok ..).mp new
  obtain ⟨set,ids,new⟩ := (bind_eq_ok ..).mp new
  cases Result.ok_injective new
  unfold eval.query.table.IdSet.new at ids
  obtain ⟨index,ke,ids⟩ := (bind_eq_ok ..).mp ids
  cases Result.ok_injective ids
  have tables := builderRep_tables rep
  have one : A.ends.length ≤ graphLimit := ends.trans (by decide)
  have items : b.ends.items.val.length = A.ends.length := by rw [← rep.ends.1,List.length_map]
  exact ⟨path,indexHistory word kt path.keys ((Nat.le_add_right ..).trans sz.keys),
    indexHistory word kt path.patIndex (tables.pat_entries.trans sz.pats),
    indexHistory word kt path.edgeIndex (tables.edge_entries.trans sz.edges),
    indexHistory word ke path.endIndex ((QueryTable.idSetRep_entries rep.ends).trans one),
    graphRoom (graphFit sz.pats (by decide)) (by decide),
    graphRoom (graphFit sz.edges (by decide)) (by decide),
    graphRoom (graphFit (items.le.trans one) (by decide)) (by decide)⟩

/-- Both directions of adjacency, both visits sharing one stack, and
the renumbering pass use the unpruned counts. -/
structure Pruning (b : GraphBuilder) : Prop where
  headers : GraphRoom b.nodes.val chunkBytes
  neighbors : GraphRoom b.edges.val.length idBytes
  adjacency : ∀ out adj i, i ≤ b.edges.val.length → AdjOf b.edges.val out adj b.nodes.val i →
    VecFits adj.length chunkBytes ∧ ChunksFit adj idBytes
  flags : GraphRoom b.nodes.val 1
  stack : GraphRoom b.nodes.val idBytes
  visit : ∀ adj marks st x, DfsInv adj b.nodes.val marks st x →
    VecFits marks.length 1 ∧ VecFits st.length idBytes
  numbers : GraphRoom b.nodes.val optUsizeBytes
  numbering : ∀ ahead behind num kept x, NumInv ahead behind b.nodes.val num kept x →
    VecFits num.length optUsizeBytes
  edges : GraphRoom b.edges.val.length 40
  ends : GraphRoom b.ends.items.val.length idBytes

theorem pruning {start b : GraphBuilder} (raw : RawStorage start b) (sz : Sz b graphLimit) :
    Pruning b := by
  have nodes := (Nat.le_add_right ..).trans sz.nodes
  have flag := graphFit nodes (show 1 ≤ 40 by decide)
  have numbers := graphFit nodes (show optUsizeBytes ≤ 40 by decide)
  have stack := graphFit nodes (show idBytes ≤ 40 by decide)
  have headers := graphFit nodes (show chunkBytes ≤ 40 by decide)
  have ids := graphFit sz.edges (show idBytes ≤ 40 by decide)
  refine ⟨graphRoom headers (by decide),graphRoom ids (by decide),?_,graphRoom flag (by decide),
    graphRoom stack (by decide),?_,graphRoom numbers (by decide),?_,
    graphRoom (graphFit sz.edges le_rfl) le_rfl,raw.ends⟩
  · intro out adj i hi inv
    refine ⟨inv.1.symm ▸ headers,?_⟩
    intro w hw
    obtain ⟨j,hj⟩ := List.getElem?_of_mem hw
    exact VecFits.mono ids ((inv.2 j w hj).1.trans hi) le_rfl
  · intro adj marks st x inv
    exact ⟨inv.1.symm ▸ flag,VecFits.mono stack ((Nat.le_add_right ..).trans inv.2.2.2) le_rfl⟩
  · intro ahead behind num kept x inv
    exact inv.1.symm ▸ numbers

/-- The current and next flags of spells are allocated by the same
from_elem call, once initially and then once per input segment. -/
def FlagStorage (g : eval.query.graph.KeyGraph) : Prop :=
  ∃ flags, alloc.vec.from_elem core.clone.CloneBool false g.nodes = ok flags ∧
    flags.val = List.replicate g.nodes.val false ∧ GraphRoom flags.val.length 1

structure Finished (start b : GraphBuilder) (g : eval.query.graph.KeyGraph) : Prop where
  raw : RawStorage start b
  prefixes : ∀ x, Growth start x → Growth x b → BuilderBytes x
  scratch : Pruning b
  trace : FinishTrace b g
  call : b.finish = ok g
  nodes : g.nodes.val ≤ b.nodes.val
  keptEdges : g.edges.val.length ≤ b.edges.val.length
  keptEnds : g.ends.val.length ≤ b.ends.items.val.length
  edges : GraphRoom g.edges.val.length 40
  ends : GraphRoom g.ends.val.length idBytes
  spelling : GraphRoom g.nodes.val 1
  flags : FlagStorage g
  wf : GraphWf g

theorem finished {start b : GraphBuilder} {A : Built} {g} (word : Usize.max = 2 ^ 64 - 1)
    (new : GraphBuilder.new = ok start) (path : Growth start b) (rep : BuilderRep b A)
    (sz : Sz b graphLimit) (ends : A.ends.length ≤ 1) (call : b.finish = ok g) :
    Finished start b g := by
  have raw := rawStorage word new path rep sz ends
  have scratch := pruning raw sz
  obtain ⟨g',eq,ns,es,ke,trace,wf,-⟩ := spec_imp_exists (finish_counts rep)
  rw [call,Result.ok.injEq] at eq
  subst g'
  have flags := graphRoom (VecFits.mono scratch.flags.1 ns le_rfl) (by decide)
  obtain ⟨v,hv,len,-⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneBool false g.nodes (by rfl))
  exact ⟨raw,raw.prefix,scratch,trace,call,ns,es,ke,graphRoom (VecFits.mono scratch.edges.1 es le_rfl) le_rfl,
    graphRoom (VecFits.mono scratch.ends.1 ke le_rfl) (by decide),
    flags,⟨v,hv,len,by rw [len,List.length_replicate]; exact flags⟩,wf⟩

end Lemma.Machine
