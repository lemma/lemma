module
public import Proofs.Query.GraphChainHost
public import Proofs.Query.GraphPruneHost
public import Proofs.Query.NeededGraph
public import Proofs.Steps.GivenAt

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval PathsSpec QueryGraph eval.query.graph HeapSpec QueryTable
open plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry pat edge : Usize} {bound : Nat}

/-- Each step skips an already supplied or defaulted input, or writes its
path and label before passing the updated history to the next step. -/
theorem GraphHost.needed_keys (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    (cl : query.machine.Closed)
    (hg : ∀ g ∈ cl.givens.val, ∃ κ, PathRep heap g.instance.val κ)
    (space : 2 * heap.cells.val.length + cl.givens.val.length + 3 ≤ bound) :
    ∀ n : Nat, ∀ (g : GraphBuilder) (keys : List (Usize × Usize)) (i : Usize),
      i.val + n = cl.givens.val.length → TrieRep heap g keys i.val →
      ∀ {state : M} {prior : List Event}, live state prior → Passed m prior →
      try_needed_keys_loop (graphOps host) (paths.PathBuffer.Blanket host) heap cl g state i ⦃ r =>
        WorldEnded m live prior id
          (do let (answer,dst,_) ← try_needed_keys_loop directEdges Lemma_irEvalPathsPathBuffer
                heap cl g () i
              ok (answer,dst)) r ⦄ := by
  intro n
  induction n with
  | zero =>
    intro g keys i hi rep state prior here paid
    unfold try_needed_keys_loop
    conv in (loop _ (g,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have stop : ¬ i < alloc.vec.Vec.len cl.givens := by simpa using Nat.not_lt_of_ge (le_of_eq hi.symm)
    simp only [uncurry,try_needed_keys_loop.body,stop,↓reduceIte,bind_ok,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  | succ n ih =>
    intro g keys i hi rep state prior here paid
    unfold try_needed_keys_loop
    conv in (loop _ (g,(),i)) => rw [loop.eq_1]
    rw [loop.eq_1]
    have lt : i.val < cl.givens.val.length := by omega
    have more : i < alloc.vec.Vec.len cl.givens := by simpa using lt
    obtain ⟨item,get⟩ : ∃ t, cl.givens.val[i.val]? = some t :=
      ⟨_,List.getElem?_eq_getElem lt⟩
    have room := b.room
    obtain ⟨j,inc,js⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
    have next : j.val = i.val + 1 := by rw [js]; simp
    have step := ih g keys j (by omega) (rep.mono (by omega)) here paid
    simp only [try_needed_keys_loop.body,more,↓reduceIte,vec_index_ok get,bind_ok,inc]
    cases hf : item.fallback
    · cases hs : item.supplied with
      | some x =>
        simp only [Bool.false_eq_true,↓reduceIte,core.option.Option.is_none,Option.isNone_some,bind_ok]
        exact step
      | none =>
        simp only [Bool.false_eq_true,↓reduceIte,core.option.Option.is_none,Option.isNone_none]
        obtain ⟨κ,path⟩ := hg item (List.mem_of_getElem? get)
        have len := pathRep_length_le hw path
        have index := path.lt
        obtain ⟨⟨r,dst,t⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
          spec_imp_exists (b.chain_part cache cells here paid hw rep path
            (s := .Label item.label) (sp := .Label item.label) rfl (by omega))
        case inr =>
          change r = .Err reason at eq
          subst r
          simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
            WorldId.from_err,spec_ok]
          exact WorldEnded.stopped paid a stop rfl
        obtain ⟨out,ordinary,newKeys,_,valid,_⟩ :=
          spec_imp_exists (end_given_spec hw rep item path (by omega))
        have direct := direct_unit_result ordinary
        simp only [direct,uncurry,bind_ok,plan.types.copied,ok.injEq,Prod.mk.injEq] at same
        obtain ⟨rfl,rfl⟩ := same
        simp only [directEdges,run,direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        refine WorldEnded.after_writes a paid ?_
        exact ih out newKeys j (by omega) (next.symm ▸ valid) h1 p1
    · simp only [↓reduceIte,bind_ok]
      exact step

/-- Construction and pruning of Pending's output share the caller's
history. Both room checks precede the first request for storage. -/
theorem GraphHost.needed_graph (b : GraphHost host m live word entry pat edge bound)
    (cache : StrictHost host m live) (cells : (bound + 3) * 96 < 2 ^ (m.bits - 1))
    {header flag index out : Usize} (prune : PruneHost host m live header flag word index out bound)
    {nodes : List ir.program.Node} {heap : heap.Heap} (hw : WfHeap nodes heap)
    (cl : query.machine.Closed) (pending : cl.closure = .Pending)
    (hg : ∀ g ∈ cl.givens.val, ∃ κ, PathRep heap g.instance.val κ)
    (space : 2 * heap.cells.val.length + cl.givens.val.length + 3 ≤ bound)
    {state : M} {prior : List Event} (here : live state prior) (paid : Passed m prior) :
    try_needed_graph (graphOps host) (paths.PathBuffer.Blanket host) (pruneOps host)
      heap cl state ⦃ r => WorldEnded m live prior id
        (do let ans ← eval.query.graph.needed_graph heap cl; ok (ans,())) (r.1,(),r.2) ⦄ := by
  have cmp : core.cmp.PartialEq.ne.trait_default
      query.machine.Closure.Insts.CoreCmpPartialEqClosure cl.closure .Pending = ok false := by
    rw [pending]
    obtain ⟨v,run,eq⟩ := spec_imp_exists (core.cmp.PartialEq.ne.trait_default.spec
      query.machine.Closure.Insts.CoreCmpPartialEqClosure .Pending .Pending (by
        show query.machine.Closure.Insts.CoreCmpPartialEqClosure.eq .Pending .Pending ⦃ _ ⦄
        simp [query.machine.Closure.Insts.CoreCmpPartialEqClosure.eq]))
    simpa [show v = false by simpa using eq] using run
  unfold eval.query.graph.needed_graph try_needed_graph
  simp only [cmp,massert,Bool.false_eq_true,not_false_eq_true,↓reduceIte,bind_ok]
  obtain ⟨⟨⟩ | why,room1,_⟩ := spec_imp_exists (Lemma.Machine.room_spec heap.cells.len)
  case Err =>
    simp only [room1,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  obtain ⟨⟨⟩ | why,room2,_⟩ := spec_imp_exists (Lemma.Machine.room_spec cl.givens.len)
  case Err =>
    simp only [room1,room2,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,uncurry,spec_ok]
    exact .granted (writes := []) (by simp [Addressable]) (by simpa) (by simpa) rfl
  simp only [room1,room2,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨g,init,tables,hn,hl,ix,hp,he,ends⟩ := spec_imp_exists graphBuilder_new_spec
  have start := trie_new (heap := heap) tables hn hl ix he hp ends
  have empty : ∀ k, ¬ EndLang heap g [] k := by
    rintro k ⟨n,last,-⟩
    rw [hl] at last
    cases last
  have room := b.room
  obtain ⟨_,keys,dst,ks,rfl,rep,_⟩ :=
    spec_imp_exists (needed_loop_spec hw cl hg (by omega) start empty hl)
  have init' := direct_copy_result (call := GraphBuilder.try_new QueryTable.directIds ()) init
  simp only [QueryTable.directIds] at init'
  simp only [directEdges] at keys
  simp only [init',keys,uncurry,bind_ok]
  refine WorldEnded.stage paid (b.merge.first_graph b.width b.start here paid)
    (by rw [init,bind_ok]) (by intros; simp only [uncurry,bind_ok,WorldId.from_err]) ?_
  intro mid history active pass
  simp only [uncurry,bind_ok]
  obtain ⟨⟨r,val,t⟩,run,xs,a,⟨h1,p1,same⟩ | ⟨reason,eq,stop,-⟩⟩ :=
    spec_imp_exists (b.needed_keys cache cells hw cl hg space cl.givens.val.length g [] 0#usize
      (by simp) start active pass)
  case inr =>
    change r = .Err reason at eq
    subst r
    simp only [try_needed_keys,run,uncurry,bind_ok,WorldId.from_err,spec_ok]
    exact WorldEnded.stopped pass a stop rfl
  unfold try_needed_keys at keys
  simp only [directEdges,keys,uncurry,bind_ok,ok.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  simp only [try_needed_keys,run,uncurry,bind_ok]
  refine WorldEnded.after_writes a pass ?_
  have len := rep.length_le
  have n := rep.nodes_le
  have e := rep.edges_le
  have last : (if dst.last.isSome then 1 else 0) ≤ 1 := by split <;> omega
  have count : dst.ends.items.val.length ≤ 1 := by
    have term := rep.last
    cases eq : dst.last <;> rw [eq] at term
    · have h := term.1.1; have len := congrArg List.length h; simp at len; simp [len]
    · have h := term.2.1.1; have len := congrArg List.length h; simp at len; simp [len]
  obtain ⟨kg,finish,_⟩ := spec_imp_exists (finish_spec rep.tables rep.start rep.ends_lt)
  have result := direct_copy_result (call := GraphBuilder.try_finish
    Lemma_irEvalQueryGraphPruneBuffer dst ()) finish
  simp only [result,uncurry,bind_ok]
  refine spec_mono (prune.finish h1 p1 dst rep.tables rep.start rep.ends_lt
    (by omega) (by omega) (by omega)) ?_
  intro r done
  simpa only [finish,bind_ok] using done

end Lemma.Ir.Execution
