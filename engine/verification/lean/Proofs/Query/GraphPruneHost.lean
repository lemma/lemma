module
public import Proofs.Query.GraphOutput
public import Proofs.Query.UnitVectorStages

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval QueryGraph eval.query.graph HeapSpec
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {header flag word index edge : Usize} {bound : Nat}

abbrev pruneOps (host : storage.Storage M) : PruneBuffer M :=
  ⟨plan.premises.TableBuffer.Blanket _ host, plan.premises.TableBuffer.Blanket _ host,
   plan.premises.TableBuffer.Blanket _ host, plan.premises.TableBuffer.Blanket _ host,
   plan.typing.Slot.Blanket _ host, plan.typing.Slot.Blanket _ host⟩

structure PruneHost (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (header flag word index edge : Usize) (bound : Nat) : Prop where
  width : m.bits = Usize.numBits
  headers : FreshHost (alloc.vec.Vec Usize) host m live header
  marks : FreshHost Bool host m live flag
  stack : FreshHost Usize host m live word
  numbers : FreshHost (Option Usize) host m live index
  positions : SlotsAt Usize host m live word
  output : SlotsAt (Usize × eval.query.graph.SegPat × Usize) host m live edge
  room : bound + 2 ≤ Usize.max
  headerBytes : bound * header.val < 2 ^ (m.bits - 1)
  flagBytes : bound * flag.val < 2 ^ (m.bits - 1)
  wordBytes : bound * word.val < 2 ^ (m.bits - 1)
  indexBytes : bound * index.val < 2 ^ (m.bits - 1)
  edgeBytes : bound * edge.val < 2 ^ (m.bits - 1)

private theorem vacant {n : Nat} {xs : alloc.vec.Vec (alloc.vec.Vec Usize)}
    (empty : xs.val = List.replicate n (alloc.vec.Vec.new Usize))
    (b : GraphBuilder) (forward : Bool) : AdjOf b.edges.val forward xs.val n 0 := by
  refine ⟨by simp [empty],fun i v h => ?_⟩
  rw [empty,List.getElem?_replicate] at h
  split at h
  · rw [← Option.some.inj h]; simp
  · cases h

/-- Pruning preserves the caller's grants through both adjacency tables,
the two searches and the ordered result. Stack capacity is shared by the
two searches. A node is marked before its first push in each search. -/
theorem PruneHost.finish (storage : PruneHost host m live header flag word index edge bound)
    (here : live state prior) (paid : Passed m prior)
    (b : GraphBuilder) (ht : GraphTables b) (positive : 0 < b.nodes.val)
    (ends : ∀ x ∈ b.ends.items.val, x.val < b.nodes.val)
    (nn : b.nodes.val ≤ bound) (ne : b.edges.val.length ≤ bound)
    (nt : b.ends.items.val.length ≤ bound) :
    GraphBuilder.try_finish (pruneOps host) b state ⦃ r =>
      WorldEnded m live prior id (do let g ← GraphBuilder.finish b; ok (.Ok g,()))
        (r.1,(),r.2) ⦄ := by
  obtain ⟨g,ordinary,_,_,_,trace,_⟩ := spec_imp_exists (finish_counts ht positive ends)
  obtain ⟨outs,ins,forward,backward,blank,st,ahead,empty,seeded,marked,behind,initial,number,
    init,links,_,_,marks,zero,push,_,dfs,ha,_,seeds,_,reverse,hb,reached,num,ren,valid,edges,term⟩ := trace
  obtain ⟨r,init',out0,in0⟩ := spec_imp_exists (lists_new_spec b.nodes)
  rw [init,ok.injEq] at init'
  subst r
  have roots : ∃ c, blank.val[(0#usize : Usize).val]? = some c :=
    ⟨_,List.getElem?_eq_getElem (by rw [zero]; simpa using positive)⟩
  obtain ⟨c,root⟩ := roots
  have size := fun {n : Nat} (fits : bound * n < 2 ^ (m.bits - 1)) =>
    lt_of_le_of_lt (Nat.mul_le_mul_right n nn) fits
  have reach : ∀ x ∈ b.ends.items.val, x.val < b.nodes.val ∧ behind.val[x.val]? = some true :=
    fun x hx => ⟨ends x hx,reached x hx⟩
  have counts : NumInv ahead.deref.val behind.deref.val b.nodes.val number.deref.val g.nodes.val b.nodes.val :=
    by simpa only [deref_val] using valid
  rw [ordinary,bind_ok]
  unfold GraphBuilder.try_finish
  refine WorldEnded.stage paid (WorldEnded.reserve_row storage.headers storage.width here paid
    b.nodes (size storage.headerBytes)) rfl (by
    intros
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]) ?_
  intro mid history here paid
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.stage paid (WorldEnded.reserve_row storage.headers storage.width here paid
    b.nodes (size storage.headerBytes)) rfl (by
    intros
    simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history here paid
  simp only [uncurry,bind_ok,init]
  refine WorldEnded.stage paid (SlotsAt.graph_neighbors storage.positions storage.width storage.room
    storage.wordBytes b ht ne b.edges.val.length outs ins 0#usize (by simp)
    (vacant out0 b true) (vacant in0 b false) here paid) links (by
    intros
    simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history here paid
  simp only [uncurry,bind_ok]
  refine WorldEnded.stage paid (WorldEnded.reserve_row storage.marks storage.width here paid
    b.nodes (size storage.flagBytes)) rfl (by
    intros
    simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history here paid
  simp only [uncurry,bind_ok,marks,vec_index_mut_ok root]
  refine WorldEnded.stage paid (WorldEnded.reserve_row storage.stack storage.width here paid
    b.nodes (size storage.wordBytes)) rfl (by
    intros
    simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history here paid
  simp only [uncurry,bind_ok,push,dfs]
  refine WorldEnded.stage paid (WorldEnded.reserve_row storage.marks storage.width here paid
    b.nodes (size storage.flagBytes)) rfl (by
    intros
    simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history here paid
  simp only [uncurry,bind_ok,marks,seeds,reverse]
  refine WorldEnded.stage paid (WorldEnded.reserve_row storage.numbers storage.width here paid
    b.nodes (size storage.indexBytes)) rfl (by
    intros
    simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history here paid
  simp only [uncurry,bind_ok,num,ren]
  refine WorldEnded.stage paid (SlotsAt.graph_edges storage.output storage.width storage.room
    storage.edgeBytes b ne ahead.deref behind.deref number.deref
    (by simpa only [deref_val] using ha) (by simpa only [deref_val] using hb)
    ht counts b.edges.val.length (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) here paid) edges (by
    intros
    simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history here paid
  simp only [uncurry,bind_ok]
  refine WorldEnded.stage paid (SlotsAt.graph_ends storage.positions storage.width storage.room
    storage.wordBytes b nt ahead.deref behind.deref.val number.deref
    (by simpa only [deref_val] using ha) (by simpa only [deref_val] using reach)
    counts b.ends.items.val.length (alloc.vec.Vec.new _) 0#usize (by simp) (by simp) here paid) term (by
    intros
    simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history here paid
  simp only [uncurry,bind_ok,spec_ok]
  exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl

end Lemma.Ir.Execution
