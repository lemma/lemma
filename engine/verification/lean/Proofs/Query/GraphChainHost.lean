module
public import Proofs.Query.GraphAfter

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph eval.query.graph HeapSpec
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat} {state : M} {prior : List Event}

theorem GraphHost.chain_part (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    {g : GraphBuilder} {keys : List (Usize × Usize)} {c : Nat} (h : TrieRep heap g keys c)
    {p : Usize} {κ : Key} (hp : PathRep heap p.val κ) {s : eval.heap.Seg} {sp : eval.query.graph.SegPat}
    (part : of_segment s = ok sp)
    (space : heap.cells.val.length + c + κ.length + 3 ≤ bound) :
    GraphBuilder.try_chain_part (graphOps host) (paths.PathBuffer.Blanket host)
        g heap p s state ⦃ r =>
      WorldEnded m live prior id
        (do let dst ← (do
              let (answer,dst,_) ← GraphBuilder.try_chain_part
                Lemma_irEvalQueryGraphEdgeBuffer Lemma_irEvalPathsPathBuffer g heap p s ()
              plan.types.copied answer
              ok dst)
            ok (.Ok (),dst)) r ⦄ := by
  have room := b.room
  unfold GraphBuilder.try_chain_part
  obtain ⟨⟨r,t,u⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.after_path cache cells here paid hw h hp (by omega))
  case inr =>
    change r = .Err reason at eq
    subst r
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      WorldId.from_err,spec_ok]
    exact WorldEnded.stopped paid a stop rfl
  obtain ⟨⟨nd,g1⟩,ordinary,more,_,rep,_,_,found⟩ :=
    spec_imp_exists (after_spec hw h p hp (by omega))
  have ra := direct_builder_result
    (call := GraphBuilder.try_after directEdges Lemma_irEvalPathsPathBuffer g heap p ()) ordinary
  simp only [ra,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  simp only [directEdges] at ra
  simp only [run,ra,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine WorldEnded.after_writes a paid ?_
  change TrieRep heap g1 more c at rep
  have count := rep.length_le
  have ns := rep.nodes_le
  have last : (if g1.last.isSome then 1 else 0) ≤ 1 := by split <;> omega
  obtain ⟨ends,es,few⟩ : ∃ ends, IdSetRep g1.ends ends ∧ ends.length < bound := by
    have term := rep.last
    cases eq : g1.last <;> rw [eq] at term
    · exact ⟨[],term.1,by simp; omega⟩
    · exact ⟨_,term.2.1,by simp; omega⟩
  obtain ⟨⟨r,t,v⟩,term,ys,fit,⟨h2,p2,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.terminal h1 p1 es few (by omega))
  case inr =>
    change r = .Err reason at eq
    subst r
    simp only [term,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p1 fit stop rfl
  obtain ⟨⟨e,g2⟩,ordinary,rep2,last2,_⟩ :=
    spec_imp_exists (end_node_spec rep (List.ne_nil_of_mem found) (by omega))
  simp only [ordinary,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  have re := direct_builder_result
    (call := GraphBuilder.try_end_node Lemma_irEvalTableIndexBuffer g1 ()) ordinary
  simp only [term,re,part,uncurry,bind_ok]
  refine WorldEnded.after_writes fit p1 ?_
  simp only at rep2 last2 found
  have valid : nd.val < g2.nodes.val := (rep2.held _ found).2
  have finish := rep2.last
  rw [last2] at finish
  have pats := rep2.pats_le
  have edges := rep2.edges_le
  obtain ⟨⟨r,t,w⟩,edgeRun,zs,bytes,⟨h3,p3,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.link h2 p2 rep2.tables (by omega) (by omega) valid finish.1 sp)
  case inr =>
    change r = .Err reason at eq
    subst r
    simp only [edgeRun,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped p2 bytes stop rfl
  obtain ⟨⟨added,dst⟩,ordinary,_⟩ := spec_imp_exists
    (edge_raw_spec rep2.tables valid finish.1 sp (by omega) (by omega))
  simp only [ordinary,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  have rd := direct_builder_result
    (call := GraphBuilder.try_edge Lemma_irEvalQueryGraphEdgeBuffer g2 nd sp e ()) ordinary
  simp only [edgeRun,rd,uncurry,bind_ok,plan.types.copied,spec_ok]
  exact WorldEnded.granted bytes h3 p3 rfl

/-- A nonempty path supplies its own final segment. All intermediate
writes, including allocations for a shared prefix, precede the terminal
and final edge in the same reservation history. -/
theorem GraphHost.chain (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    {g : GraphBuilder} {keys : List (Usize × Usize)} {c : Nat} (h : TrieRep heap g keys c)
    {path : Usize} {κ : Key} (hp : PathRep heap path.val κ) (ne : κ ≠ [])
    (space : heap.cells.val.length + c + κ.length + 2 ≤ bound) :
    GraphBuilder.try_chain (graphOps host) (paths.PathBuffer.Blanket host) g heap path state ⦃ r =>
      WorldEnded m live prior id
        (do let dst ← GraphBuilder.chain g heap path; ok (.Ok (),dst)) r ⦄ := by
  generalize hi : path.val = i at hp
  cases hp with
  | nil _ => exact absurd rfl ne
  | @push _ p s key seg hc hp hs =>
    subst hi
    simp only [List.length_append,List.length_singleton] at space
    unfold GraphBuilder.chain GraphBuilder.try_chain
    simp only [vec_index_ok hc,bind_ok]
    obtain ⟨sp,part,_⟩ := spec_imp_exists (of_segment_spec hs)
    exact b.chain_part cache cells here paid hw h hp part (by omega)

end Lemma.Ir.Execution
