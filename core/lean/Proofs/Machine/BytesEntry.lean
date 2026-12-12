module
public import Proofs.Machine.BytesQueryKeyed
public import Proofs.Query.QueryRefines

/-! Storage along both entry machines, with the ledger parameters of the
production calls. All plan and stack inequalities follow from setup and total. -/

@[expose] public section

open Lemma.Proofs Classical Aeneas Aeneas.Std Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Ir.Closure
open Lemma.Link.QueryMust Lemma.Link.QueryClose Lemma.Link.QueryTop Lemma.Link.QueryWorld
open Lemma.Link.RoomLedger Lemma.Ir.Demand

namespace Lemma.Machine

/-- Per turn of World.ensure. Reordering an id retains the allocation.
Every distinct id names a slot in the current physical table. -/
def EnsureBuffers (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (w : World) (base : eval.heap.Heap) : Prop :=
  ∀ {U Dr wid G Ask D π SD W0 heap1 ps1 T1 a0 id0 W heap stack m},
    StaticFits P A N U Dr base → SlotBound P A N U →
    EnsInv nodes w A wid G Ask D π
      (classRoom nodes P A N U base w SD ⟨[id0],ps1,T1⟩ π W0.ctx wid G)
      W0 heap1 ps1 T1 a0 id0 (W,heap,stack) m →
    PrefixBytes heap ∧ VecFits stack.val.length idBytes ∧ VecFits (Pid P A N) idBytes

theorem ensureBuffers {P : Program} {A : Annotations} {N : Nat} (plan : P.queryRoom A N ≤ roomCap)
    (nodes w base) : EnsureBuffers nodes P A N w base := by
  intro U Dr wid G Ask D π SD W0 heap1 ps1 T1 a0 id0 W heap stack m fits bound inv
  obtain ⟨st,ps,T,aw,e,len,state,-⟩ := inv
  obtain ⟨rs,ob,eg,ledger,-⟩ := state.room.1
  have cells := ledger_cells ledger state.wf (fits.current bound T).toStaticFits
  have slots := (RoomLedger.length_le_card ledger.psNodup ledger.places).trans (bound T)
  have size := nodup_lt_length_le state.nodup (n := ps.length) fun i hi => by
    obtain ⟨σ,found,-⟩ := state.entries i hi
    exact (List.getElem?_eq_some_iff.mp found).1
  have bytes := recordVecFits ((RoomCount.queryRoom_terms P A N).2.2.1.trans plan)
  have eq : stack.val = st := len
  rw [eq]
  exact ⟨prefixBytes state.wf state.cs (VecFits.mono (ledgerIndexFits plan) cells le_rfl),
    VecFits.mono bytes (size.trans slots) (by decide), VecFits.mono bytes le_rfl (by decide)⟩

/-- At every global_reads result (including a memo hit) with the two
counts of GlobLedger. The places have a separate private index. -/
def GlobalBuffers (P : Program) (A : Annotations) (N : Nat) : Prop :=
  ∀ {heap g ids es}, GlobalsRep heap g ids es → es.length ≤ Sw P A N → ids.length ≤ Dc P A N →
    SetRoom g.places ∧ VecFits g.edges.val.length bClassEdge

theorem globalBuffers {P : Program} {A : Annotations} {N : Nat} (plan : P.queryRoom A N ≤ roomCap) :
    GlobalBuffers P A N := by
  intro heap g ids es rep edges places
  have dc := (RoomCount.close_terms_lt plan).2.2.2.2.2.1
  have sw := RoomCount.sw_le_dc P A N
  refine ⟨setRoom_of_count rep.1 (by omega),?_⟩
  rw [rep.2.length_eq]
  unfold VecFits isizeMax bClassEdge
  omega

/-- A depth stack grows only on a push raising the active high water.
The depth table only pushes while its length is below the cell count.
For grow, a table that already covers the heap makes no new allocation. -/
def DepthBuffers : Prop :=
  ∀ {heap : eval.heap.Heap}, HeapBytes heap →
    (∀ {nodes ds id q}, QueryTable.DepthLoopInv nodes heap ds id q →
      VecFits q.2.2.val pairBytes ∧
        (q.2.2.val = q.2.1.val.length → VecFits (q.2.1.val.length + 1) pairBytes)) ∧
    ∀ {d d' n}, n.val = heap.cells.val.length → eval.query.table.DepthTable.grow d n = .ok d' →
      d.depths.val.length < n.val → VecFits d'.depths.val.length optUsizeBytes

theorem depthBuffers : DepthBuffers := by
  intro heap bytes
  have cells := cells_le_of_bytes bytes
  constructor
  · intro nodes ds id q inv
    have top : q.2.2.val ≤ heap.cells.val.length := by
      by_contra! h
      have len : heap.cells.val.length < (q.2.1.val.take q.2.2.val).length := by
        rw [List.length_take]
        exact lt_min h (h.trans_le inv.1)
      have := (inv.2.2.2.2.1 _ _ (List.getElem?_eq_getElem len)).1
      omega
    unfold VecFits pairBytes isizeMax
    exact ⟨by omega,fun eq => by omega⟩
  · intro d out n len call grows
    obtain ⟨v,eq,val⟩ := spec_imp_exists (QueryTable.grow_spec d n)
    rw [call,Result.ok.injEq] at eq
    subst v
    rw [val,List.length_append,List.length_replicate]
    unfold VecFits optUsizeBytes isizeMax
    omega

def EntryStates (nodes : List ir.program.Node) (c : Ctx) (L : Limits) (e : Entry) (base : eval.heap.Heap) : Prop :=
  EnsureBuffers nodes c.prog c.ann L.rows (c.widening c.ann L) base ∧
  EnsureBuffers nodes c.prog c.ann L.rows (c.accepting c.ann L) base ∧
  GlobalBuffers c.prog c.ann L.rows ∧
  KeyedCalls c.prog c.ann L.rows (c.widening c.ann L) ∧
  KeyedCalls c.prog c.ann L.rows (c.accepting c.ann L) ∧
  SearchCalls c.prog c.ann L.rows (c.widening c.ann L) ∧
  SearchCalls c.prog c.ann L.rows (c.accepting c.ann L) ∧
  (∀ {U Dr ctx kind W heap ps T M a},
    CloseInvL nodes (lΛ (c.widening c.ann L) c.ann L.rows U base Dr) ctx
      (c.widening c.ann L) true e.place ctx.request.values.val kind W heap ps T M a →
    WorldBytes W heap ∧ ClosureBytes M ∧
      ∀ cl, ClosedRep ctx.request.values.val heap ps cl a → ClosedBytes cl) ∧
  ∀ {U Dr ctx} {β : Type} [Preorder β] {m : Place → β}
    {D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T},
    LIL nodes (lΛ (c.accepting c.ann L) c.ann L.rows U base Dr) ctx (c.accepting c.ann L)
      c.ann (MRun c c.ann L e) (fun t => AskedMust (c.accepting c.ann L) t e.place)
      m D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T →
    MustLoopBytes W heap kt sets wt st ∧
      VecFits (Dc c.prog c.ann L.rows + Cm * rrSum c.prog c.ann L.rows) idBytes

/-- Actual rehashes of tables covered by an IndexRoom, including tables
inside records, global results, and the graph builder. -/
def RehashBytes : Prop :=
  ∀ {t u : eval.table.KeyTable} {key value added}, IndexRoom u → WfKeyTable t →
    ((∀ e ∈ t.entries.val, e.key ≠ key) → t.entries.val.length + 1 ≤ Usize.max) →
    eval.table.KeyTable.insert t key value = .ok (added,u) →
    t.slots.val.length ≠ u.slots.val.length →
    VecFits t.slots.val.length slotBytes ∧ VecFits u.slots.val.length slotBytes

theorem rehashBytes : RehashBytes := by
  intro t u key value added room
  exact room.insert

def EntryBytes : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap base : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L → eval.total ctx heap = .ok (memo, base) →
    MemoRep c ctx.program.exprs.nodes.val base memo es →
    HeapBytes base ∧ VecFits memo.entries.val.length entryBytes ∧
      VecFits memo.slots.val.length slotBytes ∧ ∀ e ∈ es, EntryStates ctx.program.exprs.nodes.val c L e base

theorem entryBytes_of_step (sr : StepRefines) (cursor : StepCursor) (det : ∀ c, Determinism c) :
    EntryBytes := by
  intro ctx heap base c L memo es rep wf init hc delta setup run mem
  have law := (total_facts sr cursor det rep wf init hc delta setup run mem).1
  obtain ⟨m,h,eq,bytes,entries,slots⟩ := total_bytes sr cursor det ctx heap c L rep wf init hc delta setup
  rw [run] at eq
  obtain ⟨rfl,rfl⟩ : memo = m ∧ base = h := by simpa using eq
  have plan := setup.planned.hroom
  refine ⟨bytes,entries,slots,?_⟩
  intro e he
  refine ⟨ensureBuffers plan _ _ _,ensureBuffers plan _ _ _,globalBuffers plan,
    keyedCalls plan _,keyedCalls plan _,searchCalls plan _,searchCalls plan _,?_,?_⟩
  · intro U Dr context kind W current ps T M a inv
    exact closureBytes setup law he wf.1.1 hc inv plan
  · intro U Dr context β order m D W0 heap0 ps0 T0 c0 W current kt sets wt st ps T inv
    exact mustLoopBytes setup law he (mustRoom_of (K := 0) (hS := setup) (hT := law)
      (he := he) (Nat.zero_le _)).1 wf.1.1 (representable_none hc) inv plan

end Lemma.Machine
