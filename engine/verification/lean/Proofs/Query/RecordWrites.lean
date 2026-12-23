module
public import Proofs.Query.DecisionJoin

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable Lemma.eval.query.table

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}

private def buildRecord {S : Type} (outcome : MergeCall S Rep)
    (elements families reads ways : MergeCall S IdSet) (global : Bool) : MergeCall S Record :=
  thenMerge outcome fun rep => thenMerge elements fun elems => thenMerge families fun fs =>
  thenMerge reads fun rs => thenMerge ways fun ws => fun s =>
    ok (.Ok ⟨rep,elems,fs,rs,ws,global⟩,s)

private theorem MergeRun.record {rep : MergeCall M Rep} {r : MergeCall Unit Rep}
    {elems families reads ways : MergeCall M IdSet} {e f p q : MergeCall Unit IdSet}
    (result : MergeRun m live bound rep r) (elements : MergeRun m live bound elems e)
    (family : MergeRun m live bound families f) (sources : MergeRun m live bound reads p)
    (paths : MergeRun m live bound ways q) (global : Bool) :
    MergeRun m live bound (buildRecord rep elems families reads ways global)
      (buildRecord r e f p q global) :=
  result.chain fun v => elements.chain fun es => family.chain fun fs =>
    sources.chain fun rs => paths.chain fun ws => MergeRun.pure (Record.mk v es fs rs ws global)

local macro "record_calls" : tactic =>
  `(tactic| (intro s
             simp only [Record.try_empty,Record.try_copy,Record.try_join,
               buildRecord,thenMerge]
             repeat' (congr 1; funext ⟨r,t⟩; cases r <;>
               simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok])))

/-- The three representation indexes and four record indexes have separate
    allocation requests even when each one starts out empty. -/
theorem MergeHost.empty_record_run (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) :
    MergeRun m live bound (Record.try_empty (table.IndexBuffer.Blanket host))
      (Record.try_empty directIds) := by
  have empty := b.start_run (bound := bound) width
  have init : MergeRun m live bound (Rep.try_empty (table.IndexBuffer.Blanket host))
      (Rep.try_empty directIds) :=
    ((b.start_parts width).wrap (Rep.Plain false)).transfer (by intro s; unfold Rep.try_empty thenMerge; congr 1; funext ⟨r,t⟩; cases r <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch])
      (by intro s; unfold Rep.try_empty thenMerge; congr 1; funext ⟨r,t⟩; cases r <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch])
  exact (init.record empty empty empty empty false).transfer
    (by record_calls) (by record_calls)

variable {nodes : List ir.program.Node} {h : heap.Heap} {ps : List Place} {ws : query.ways.Ways}
    {r t : Record} {a d : ARec}

/-- Each independent copy starts after all previous fields have been paid for. -/
theorem MergeHost.record_copy_run (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (rep : RecordRep nodes h ps ws r a)
    (size : a.rep.size ≤ bound) (elems : r.elems.items.val.length ≤ bound)
    (families : r.families.items.val.length ≤ bound) (reads : r.reads.items.val.length ≤ bound)
    (ways : r.ways.items.val.length ≤ bound) (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound (Record.try_copy (table.IndexBuffer.Blanket host) r)
      (Record.try_copy directIds r) := by
  have out : MergeRun m live bound (Rep.try_copy (table.IndexBuffer.Blanket host) r.rep)
      (Rep.try_copy directIds r.rep) :=
    fun {_ _} here paid => b.replica width here paid rep.1 size room
  have copy : ∀ s : IdSet, s.items.val.length ≤ bound →
      MergeRun m live bound (IdSet.try_copy (table.IndexBuffer.Blanket host) s)
        (IdSet.try_copy directIds s) :=
    fun s count {_ _} here paid => b.decision_copy width here paid s count room
  exact (out.record (copy _ elems) (copy _ families) (copy _ reads) (copy _ ways) r.global).transfer
    (by record_calls) (by record_calls)

/-- A join uses the sum of the two source lengths for each set, even when
    the two sets overlap and the result is shorter. -/
theorem MergeHost.record_join_run (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (left : RecordRep nodes h ps ws r a)
    (right : RecordRep nodes h ps ws t d) (size : a.rep.size + d.rep.size ≤ bound)
    (elems : r.elems.items.val.length + t.elems.items.val.length ≤ bound)
    (families : r.families.items.val.length + t.families.items.val.length ≤ bound)
    (reads : r.reads.items.val.length + t.reads.items.val.length ≤ bound)
    (ways : r.ways.items.val.length + t.ways.items.val.length ≤ bound)
    (room : bound + 2 ≤ Usize.max) :
    MergeRun m live bound (Record.try_join (table.IndexBuffer.Blanket host) r t)
      (Record.try_join directIds r t) := by
  obtain ⟨rx,⟨_,re,_⟩,⟨_,rf,_⟩,⟨_,_,rr,rw',_⟩,_⟩ := left
  obtain ⟨tx,⟨_,te,_⟩,⟨_,tf,_⟩,⟨_,_,tr,tw,_⟩,_⟩ := right
  have pair : ∀ {i j : IdSet} {is js : List Nat}, IdSetRep i is → IdSetRep j js →
      i.items.val.length + j.items.val.length ≤ bound →
      MergeRun m live bound (IdSet.try_union (table.IndexBuffer.Blanket host) i j)
        (IdSet.try_union directIds i j) := by
    intro i j is js l r count
    exact b.union_run width l r (by rw [← l.1,← r.1]; simpa using count) room
  exact ((b.join_reps width rx tx size room).record (pair re te elems) (pair rf tf families)
    (pair rr tr reads) (pair rw' tw ways) (r.global || t.global)).transfer
    (by record_calls; cases r.global <;> simp) (by record_calls; cases r.global <;> simp)

end Lemma.Ir.Execution
