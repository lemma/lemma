module
public import Proofs.Query.GraphPaths

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph eval.query.graph HeapSpec
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat}

theorem graph_position {ix : paths.PathIndex} {keys : List (Usize × Usize)} (index : IxMap ix keys)
    (p n : Usize) (room : keys.length + 1 ≤ Usize.max) :
    ∃ added dst more, ix.insert p 0#usize n = ok (added,dst) ∧ IxMap dst more ∧
      more.length ≤ keys.length + 1 := by
  by_cases mem : p ∈ keys.map (·.1)
  · obtain ⟨⟨a,t⟩,ins,_,eq⟩ := spec_imp_exists (ix_insert_map_held index p n mem)
    change t = ix at eq
    subst t
    exact ⟨_,_,_,ins,index,by omega⟩
  obtain ⟨⟨a,t⟩,ins,_,rep⟩ := spec_imp_exists (ix_insert_map index p n mem room)
  exact ⟨_,_,_,ins,rep,by simp⟩

/-- At each step down the path, a node, a pattern, an edge and a
path position can each increase their count by at most one. -/
theorem GraphHost.descend (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    (steps : PathSteps) {heap : heap.Heap} {κ : Key} (way : WayRep heap κ steps.val) :
    ∀ n : Nat, ∀ (g : GraphBuilder) (keys : List (Usize × Usize)) (x i : Usize),
      i.val = n → n ≤ steps.val.length → GraphTables g → IxMap g.paths keys →
      x.val < g.nodes.val → g.nodes.val + n ≤ bound → keys.length + n ≤ bound →
      g.pats.val.length + n ≤ bound → g.edges.val.length + n ≤ bound →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      GraphBuilder.try_after_loop (graphOps host) (paths.PathBuffer.Blanket host)
        g.nodes g.last g.paths g.pats g.pat_index g.edges g.edge_index g.ends state x steps i ⦃ r =>
        WorldEnded m live prior id
          (do let (answer,dst,_) ← GraphBuilder.try_after_loop directEdges Lemma_irEvalPathsPathBuffer
                g.nodes g.last g.paths g.pats g.pat_index g.edges g.edge_index g.ends () x steps i
              ok (answer,dst)) r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro g keys x i hi len ht ix valid nodes paths pats edges state prior here paid
    unfold GraphBuilder.try_after_loop
    conv in (loop _ (_,_,_,_,_,_,_,_,(),x,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have stop : ¬ i > 0#usize := by scalar_tac
    simp only [uncurry,GraphBuilder.try_after_loop.body,stop,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ n ih =>
    intro g keys x i hi len ht ix valid nodes paths pats edges state prior here paid
    unfold GraphBuilder.try_after_loop
    conv in (loop _ (_,_,_,_,_,_,_,_,(),x,i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have pos : i > 0#usize := by scalar_tac
    obtain ⟨j,sub,js⟩ := usize_sub_ok (x := i) (y := 1#usize) (by scalar_tac)
    have jn : j.val = n := by rw [js,hi]; simp
    obtain ⟨⟨p,q,s⟩,get⟩ : ∃ st, steps.val[j.val]? = some st :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨_,_,_,⟨seg,_,hs⟩,_,_⟩ := way.2 j.val _ get
    obtain ⟨sp,part,_⟩ := spec_imp_exists (of_segment_spec hs)
    have room := b.room
    obtain ⟨⟨node,g1⟩,fresh,hnode,count,_,hp,pp,pk,ee,ek,_⟩ :=
      spec_imp_exists (fresh_spec g (by omega))
    simp only at hnode count hp pp pk ee ek
    have tables : GraphTables g1 := tables_of ht (by omega) pp pk ee ek
    have hx : x.val < g1.nodes.val := by omega
    have hn : node.val < g1.nodes.val := by rw [hnode]; omega
    have a1 : g1.pats.val.length < bound := by rw [pp]; omega
    have a2 : g1.edges.val.length < bound := by rw [ee]; omega
    simp only [uncurry,GraphBuilder.try_after_loop.body,pos,↓reduceIte,sub,bind_ok,
      vec_index_ok get,fresh,part]
    obtain ⟨⟨r,t,u⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
      spec_imp_exists (b.link here paid tables a1 a2 hx hn sp)
    case inr =>
      change r = .Err reason at eq
      subst r
      simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        WorldId.from_err,spec_ok]
      exact WorldEnded.stopped paid a stop rfl
    obtain ⟨⟨added,dst⟩,d,hc,_,pathsEq,_,_,pl,_,el,ht2,_⟩ :=
      spec_imp_exists (edge_raw_spec tables hx hn sp (by omega) (by omega))
    simp only [d,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl⟩ := same
    simp only at hc pathsEq pl el ht2
    have de := direct_builder_result
      (call := GraphBuilder.try_edge directEdges g1 x sp node ()) d
    simp only [run,de,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine WorldEnded.after_writes a paid ?_
    have index : IxMap dst.paths keys := by rw [pathsEq,hp]; exact ix
    obtain ⟨new,pi,more,ins,index2,ml⟩ := graph_position index p node (by omega)
    obtain ⟨ys,space,v,⟨write,h2,p2⟩ | ⟨reason,other,write,stop⟩⟩ :=
      cache.graph_register cells h1 p1 index (by omega) ins
    case inr =>
      simp only [write,uncurry,bind_ok,WorldId.from_err,spec_ok]
      exact WorldEnded.stopped p1 space stop rfl
    simp only [write,Lemma_irEvalPathsPathBuffer.register,ins,uncurry,bind_ok]
    refine WorldEnded.after_writes space p1 ?_
    exact ih { dst with paths := pi } more node j jn (by omega)
      (tables_of ht2 le_rfl rfl rfl rfl rfl) index2 (by dsimp; rw [hc]; omega) (by dsimp; rw [hc]; omega)
      (by omega) (by dsimp; rw [pp] at pl; omega) (by dsimp; rw [ee] at el; omega) h2 p2

end Lemma.Ir.Execution
