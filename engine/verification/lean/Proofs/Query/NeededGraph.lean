module
public import Proofs.Query.GraphTrie
public import Proofs.Machine.PlaceRoom

/-! `needed_graph` of `engine/src/core/eval/query/graph.rs`: with room for its heap and its closure,
the graph it returns spells exactly the keys that the key of some `given` of the closure matches,
of each `given` with no fallback that the request does not supply (`needed_graph_trie`); its edges
and its ends are between its nodes, and it has no end exactly when it spells no key
(`needed_graph_shape`); without room it stops with `Stop::Index`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable
  Lemma.Link.PathsSpec

/-- The keys that the `given`s of a list before `i` chain: of each with no fallback that the request
does not supply, the path of its instance, then its label. -/
def NeededBefore (heap : eval.heap.Heap) (gs : List eval.query.machine.GivenAt) (i : Nat)
    (k : Key) : Prop :=
  ∃ j < i, ∃ g, gs[j]? = some g ∧ g.fallback = false ∧ g.supplied = none ∧
    ∃ κ, PathRep heap g.instance.val κ ∧ Key.Matches (κ ++ [Segment.label g.label.val]) k

theorem trie_new {heap : eval.heap.Heap} {b : eval.query.graph.GraphBuilder} (ht : GraphTables b)
    (hn : b.nodes.val = 1) (hl : b.last = none) (hix : IxMap b.paths [])
    (he : b.edges.val = []) (hp : b.pats.val = []) (hends : IdSetRep b.ends []) :
    TrieRep heap b [] 0 := by
  have hnoE : ∀ e, e ∉ (builderGraph b).edges := by
    intro e h
    simp [builderGraph, he] at h
  refine
    { tables := ht
      ix := hix
      start := by omega
      held := fun q hq => by simp at hq
      root := fun h => absurd rfl h
      apart := fun q hq => by simp at hq
      from_held := fun e h => absurd h (hnoE e)
      into_start := fun e h => absurd h (hnoE e)
      into_held := fun x pat q h => absurd h (hnoE _)
      parent := fun q hq => by simp at hq
      last := ?_
      nodes_le := by rw [hl]; simp [hn]
      edges_le := by simp [he]
      pats_le := by simp [hp] }
  rw [hl]
  exact ⟨hends, fun e h => absurd h (hnoE e)⟩

theorem TrieRep.ends_lt {heap : eval.heap.Heap} {b : eval.query.graph.GraphBuilder}
    {m : List (Usize × Usize)} {c : Nat} (h : TrieRep heap b m c) :
    ∀ x ∈ b.ends.items.val, x.val < b.nodes.val := by
  intro x hx
  have hlast := h.last
  have hxm : x.val ∈ b.ends.items.val.map (·.val) := List.mem_map_of_mem hx
  cases hl : b.last with
  | none =>
    rw [hl] at hlast
    rw [hlast.1.1] at hxm
    simp at hxm
  | some n =>
    rw [hl] at hlast
    rw [hlast.2.1.1] at hxm
    simp only [List.mem_singleton] at hxm
    rw [hxm]
    exact hlast.1

theorem direct_unit_result
    {call : Result (core.result.Result Unit eval.storage.Stop × eval.query.graph.GraphBuilder × Unit)}
    {dst : eval.query.graph.GraphBuilder}
    (h : (do let (r,b,_) ← call; plan.types.copied r; ok b) = ok dst) :
    call = ok (.Ok (),dst,()) := by
  obtain ⟨⟨r,b,⟨⟩⟩,run,eq⟩ := (bind_eq_ok ..).mp h
  cases r <;> simp [uncurry,plan.types.copied] at eq
  subst b
  exact run

/-- Every key of the world matches a key of a request. -/
theorem matches_exists (κ : Key) : ∃ k, Key.Matches κ k := by
  induction κ with
  | nil => exact ⟨[], .nil⟩
  | cons s κ ih =>
    obtain ⟨k, hk⟩ := ih
    have : ∃ s', Segment.Matches s s' := by
      cases s with
      | label l => exact ⟨_, rfl⟩
      | application n => exact ⟨_, rfl⟩
      | position j =>
        cases j with
        | zero => exact ⟨.position 1, 1, rfl, le_rfl⟩
        | succ j => exact ⟨_, rfl⟩
    obtain ⟨s', hs'⟩ := this
    exact ⟨s' :: k, .cons hs' hk⟩

/-- A graph that spells a key from a node has an end. -/
theorem ends_ne_nil_of_from {g : KeyGraph} {n : Nat} {k : Key} (h : g.From n k) :
    g.ends ≠ [] := by
  induction h with
  | stop h => exact List.ne_nil_of_mem h
  | edge _ _ _ ih => exact ih

/-- **The loop of `needed_graph`**: the chain of the key of each `given` with no fallback that the
request does not supply. A builder that starts with no end has an end afterwards only when some
`given` is chained. -/
theorem needed_loop_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (cl : eval.query.machine.Closed)
    (hg : ∀ g ∈ cl.givens.val, ∃ κ, PathRep heap g.instance.val κ)
    (hroom : heap.cells.val.length + cl.givens.val.length + 4 ≤ Usize.max)
    {b : eval.query.graph.GraphBuilder} (h : TrieRep heap b [] 0)
    (hlang : ∀ k, ¬ EndLang heap b [] k) (hlast : b.last = none) :
    eval.query.graph.try_needed_keys directEdges
        plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer heap cl b () ⦃ r =>
        ∃ dst m, r = (.Ok (),dst,()) ∧ TrieRep heap dst m cl.givens.val.length ∧
          (∀ k, EndLang heap dst m k ↔ NeededBefore heap cl.givens.val cl.givens.val.length k) ∧
          (dst.last = none ∨ ∃ k, NeededBefore heap cl.givens.val cl.givens.val.length k) ⦄ := by
  unfold eval.query.graph.try_needed_keys eval.query.graph.try_needed_keys_loop
  apply loop.spec_decr_nat
    (measure := fun (s : eval.query.graph.GraphBuilder × Unit × Usize) => cl.givens.val.length - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ cl.givens.val.length ∧ ∃ m, TrieRep heap s.1 m s.2.2.val ∧
      (∀ k, EndLang heap s.1 m k ↔ NeededBefore heap cl.givens.val s.2.2.val k) ∧
      (s.1.last = none ∨ ∃ k, NeededBefore heap cl.givens.val s.2.2.val k))
  · rintro ⟨b1, ⟨⟩, i⟩ ⟨hi, m, h1, hl1, hne1⟩
    simp only at hi h1 hl1 hne1 ⊢
    unfold eval.query.graph.try_needed_keys_loop.body
    by_cases hc : i < alloc.vec.Vec.len cl.givens
    · have hil : i.val < cl.givens.val.length := by simpa using hc
      simp only [hc, ↓reduceIte]
      obtain ⟨g, hgi⟩ : ∃ g, cl.givens.val[i.val]? = some g := ⟨_, List.getElem?_eq_getElem hil⟩
      rw [vec_index_ok hgi, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      have e2 : i2.val = i.val + 1 := by rw [hi2v]; simp
      have hstep : ∀ b2 m2, TrieRep heap b2 m2 (i.val + 1) →
          (∀ k, EndLang heap b2 m2 k ↔ NeededBefore heap cl.givens.val (i.val + 1) k) →
          (b2.last = none ∨ ∃ k, NeededBefore heap cl.givens.val (i.val + 1) k) →
          (i2.val ≤ cl.givens.val.length ∧ ∃ m, TrieRep heap b2 m i2.val ∧
            (∀ k, EndLang heap b2 m k ↔ NeededBefore heap cl.givens.val i2.val k) ∧
            (b2.last = none ∨ ∃ k, NeededBefore heap cl.givens.val i2.val k)) ∧
          cl.givens.val.length - i2.val < cl.givens.val.length - i.val := by
        intro b2 m2 h2 hl2 hne2
        rw [e2]
        exact ⟨⟨by omega, m2, h2, hl2, hne2⟩, by omega⟩
      rw [hi2]
      -- the keys before `i + 1` are those before `i` and the key of the `given` `i`
      have hsucc : ∀ k, NeededBefore heap cl.givens.val (i.val + 1) k ↔ NeededBefore heap cl.givens.val i.val k ∨
          (g.fallback = false ∧ g.supplied = none ∧ ∃ κ, PathRep heap g.instance.val κ ∧
            Key.Matches (κ ++ [Segment.label g.label.val]) k) := by
        intro k
        constructor
        · rintro ⟨j, hj, g', hg', hf, hs, hk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact Or.inl ⟨j, hj, g', hg', hf, hs, hk⟩
          · rw [hgi] at hg'
            obtain rfl := Option.some.inj hg'
            exact Or.inr ⟨hf, hs, hk⟩
        · rintro (⟨j, hj, g', hg', hf, hs, hk⟩ | ⟨hf, hs, hk⟩)
          · exact ⟨j, by omega, g', hg', hf, hs, hk⟩
          · exact ⟨i.val, by omega, g, hgi, hf, hs, hk⟩
      have hne' : b1.last = none ∨ ∃ k, NeededBefore heap cl.givens.val (i.val + 1) k :=
        hne1.imp id (fun ⟨k, hk⟩ => ⟨k, (hsucc k).mpr (Or.inl hk)⟩)
      cases hf : g.fallback
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hs : g.supplied with
        | none =>
          simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
          obtain ⟨κ, hκ⟩ := hg g (List.mem_of_getElem? hgi)
          obtain ⟨b2, step, m2, -, h2, hl2⟩ := spec_imp_exists (end_given_spec hw h1 g hκ (by omega))
          have run := direct_unit_result
            (call := eval.query.graph.GraphBuilder.try_chain_part directEdges
              plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer b1 heap g.instance
              (.Label g.label) ()) step
          simp only [run,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,spec_ok]
          have hne2 : b2.last = none ∨ ∃ k, NeededBefore heap cl.givens.val (i.val + 1) k := by
            obtain ⟨k, hk⟩ := matches_exists (κ ++ [Segment.label g.label.val])
            exact Or.inr ⟨k, (hsucc k).mpr (Or.inr ⟨hf, hs, κ, hκ, hk⟩)⟩
          refine hstep b2 m2 h2 (fun k => ?_) hne2
          rw [hl2 k, hl1 k, hsucc k]
          apply or_congr_right
          constructor
          · intro hk; exact ⟨hf, hs, κ, hκ, hk⟩
          · rintro ⟨-, -, κ', hκ', hk⟩
            obtain rfl := given_pathRep_functional hκ hκ'
            exact hk
        | some v =>
          simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte, bind_ok, spec_ok]
          refine hstep b1 m (h1.mono (by omega)) (fun k => ?_) hne'
          rw [hl1 k, hsucc k]
          simp [hs]
      · simp only [↓reduceIte, bind_ok, spec_ok]
        refine hstep b1 m (h1.mono (by omega)) (fun k => ?_) hne'
        rw [hl1 k, hsucc k]
        simp [hf]
    · simp only [hc, ↓reduceIte, spec_ok]
      have : i.val = cl.givens.val.length := by
        have : ¬ i.val < cl.givens.val.length := by simpa using hc
        omega
      rw [this] at h1 hl1 hne1
      exact ⟨b1,m,rfl,h1,hl1,hne1⟩
  · refine ⟨by simp, [], h, fun k => ⟨fun hk => absurd hk (hlang k), ?_⟩, Or.inl hlast⟩
    rintro ⟨j, hj, -⟩
    simp at hj

/-- **`needed_graph`**: with room for the heap and the closure, the graph spells exactly the keys
that the key of a `given` of the closure with no fallback that the request does not supply
matches, its edges and its ends are between its nodes, and it has no end exactly when it spells no
key; without room, `Stop::Index`. -/
theorem needed_graph_shape {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (cl : eval.query.machine.Closed)
    (hcl : cl.closure = .Pending)
    (hg : ∀ g ∈ cl.givens.val, ∃ κ, PathRep heap g.instance.val κ) :
    eval.query.graph.needed_graph heap cl ⦃ r => match r with
      | .Ok kg => (∀ k, (decodeGraph kg).Spells k ↔ ∃ g ∈ cl.givens.val, g.fallback = false ∧
          g.supplied = none ∧ ∃ κ, PathRep heap g.instance.val κ ∧
            Key.Matches (κ ++ [Segment.label g.label.val]) k) ∧ GraphWf kg ∧
          (kg.ends.val = [] ↔ ∀ k, ¬ (decodeGraph kg).Spells k)
      | .Err s => s = .Index ∧
          heapRoom < max heap.cells.val.length cl.givens.val.length ⦄ := by
  unfold eval.query.graph.needed_graph eval.query.graph.try_needed_graph
  simp only [Std.bind_assoc]
  rw [hcl]
  refine spec_bind (core.cmp.PartialEq.ne.trait_default.spec _ _ _ ?_) ?_
  · show eval.query.machine.Closure.Insts.CoreCmpPartialEqClosure.eq .Pending .Pending ⦃ _ ⦄
    simp [eval.query.machine.Closure.Insts.CoreCmpPartialEqClosure.eq]
  intro bb hbb
  have hbb' : bb = false := by simpa using hbb
  subst hbb'
  simp only [massert, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
  refine spec_bind (Machine.room_spec _) ?_
  rintro (u | s) hr
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc]
    refine spec_bind (Machine.room_spec _) ?_
    rintro (u2 | s2) hr2
    · simp only
      rw [alloc.vec.Vec.len_val] at hr hr2
      simp only [alloc.vec.Vec.length] at hr hr2
      obtain ⟨b, hb, ht, hn, hl, hix, hp, he, hends⟩ := spec_imp_exists graphBuilder_new_spec
      have init := direct_copy_result (call := eval.query.graph.GraphBuilder.try_new directIds ()) hb
      simp only [directIds] at init
      simp only [init, bind_ok, uncurry]
      have h0 := trie_new (heap := heap) ht hn hl hix he hp hends
      have hlang0 : ∀ k, ¬ EndLang heap b [] k := by
        rintro k ⟨n, hl', -⟩
        rw [hl] at hl'
        cases hl'
      obtain ⟨_,keys,b2,m2,rfl,h2,hl2,hne2⟩ := spec_imp_exists (needed_loop_spec hw cl hg (by
        have : 8 ≤ Usize.max := by scalar_tac
        omega) h0 hlang0 hl)
      obtain ⟨kg,finish,-,-,hlen,-,wf,hsp⟩ := spec_imp_exists (finish_counts h2.tables h2.start h2.ends_lt)
      have done := direct_copy_result (call := eval.query.graph.GraphBuilder.try_finish
        plan.occurrences.Direct.Insts.Lemma_irEvalQueryGraphPruneBuffer b2 ()) finish
      simp only [directEdges] at keys
      simp only [keys, done, uncurry, bind_ok, spec_ok]
      refine ⟨?_, wf, fun hnil k hk => ends_ne_nil_of_from hk (by simp [decodeGraph, hnil]),
        fun none => ?_⟩
      rotate_left
      · by_contra hne
        have hpos : 0 < b2.ends.items.val.length :=
          lt_of_lt_of_le (List.length_pos_of_ne_nil hne) hlen
        have hlast := h2.last
        rcases hne2 with hn | ⟨k, hk⟩
        · rw [hn] at hlast
          have := congrArg List.length hlast.1.1
          rw [List.length_map, List.length_nil] at this
          omega
        · exact none k ((hsp k).mpr ((h2.spells_iff hw k).mpr ((hl2 k).mpr hk)))
      intro k
      rw [hsp k, h2.spells_iff hw k, hl2 k]
      constructor
      · rintro ⟨j, -, g, hgj, hf, hs, hk⟩
        exact ⟨g, List.mem_of_getElem? hgj, hf, hs, hk⟩
      · rintro ⟨g, hgm, hf, hs, hk⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hgm
        exact ⟨j, hj, _, List.getElem?_eq_getElem hj, hf, hs, hk⟩
    · simp only [bind_ok]
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact ⟨hr2.1, by have := hr2.2; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this; omega⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact ⟨hr.1, by have := hr.2; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at this; omega⟩

/-- **`needed_graph`**: with room for the heap and the closure, the graph spells exactly the keys
that the key of a `given` of the closure with no fallback that the request does not supply
matches; without room, `Stop::Index`. -/
theorem needed_graph_trie {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (cl : eval.query.machine.Closed)
    (hcl : cl.closure = .Pending)
    (hg : ∀ g ∈ cl.givens.val, ∃ κ, PathRep heap g.instance.val κ) :
    eval.query.graph.needed_graph heap cl ⦃ r => match r with
      | .Ok kg => ∀ k, (decodeGraph kg).Spells k ↔ ∃ g ∈ cl.givens.val, g.fallback = false ∧
          g.supplied = none ∧ ∃ κ, PathRep heap g.instance.val κ ∧
            Key.Matches (κ ++ [Segment.label g.label.val]) k
      | .Err s => s = .Index ∧
          heapRoom < max heap.cells.val.length cl.givens.val.length ⦄ := by
  refine spec_mono (needed_graph_shape hw cl hcl hg) ?_
  rintro (kg | s) h
  · exact h.1
  · exact h

end Lemma.Link.QueryGraph
