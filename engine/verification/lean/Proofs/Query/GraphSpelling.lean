module
public import Proofs.Query.GraphFollow
public import Proofs.Query.GraphIndexBuild

/-! The keys of the request that a key graph spells (`Spelling` and `known_entries` of
`engine/src/core/eval/query/graph.rs`): the out-edges of each node (`out_edges`), the nodes an edge
spelling a part leads to from a set (`follow`), the start (`start`), whether a set holds an end
(`ends_in`), and the sets of the nodes reached along the paths asked about, shared with the paths
above them (`Spelling::at`, `Spelling::spells`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryGraph

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.PathsSpec
  Lemma.Link.QueryTable
open plan.occurrences.Direct.Insts

/-! ## `Spelling` -/

/-- A spelling of the graph `kg`: its out-edges, and for each path held (`m`, each with the position
of its set) the nodes reached along its key. -/
structure SpellRep (heap : eval.heap.Heap) (kg : eval.query.graph.KeyGraph)
    (sp : eval.query.graph.Spelling) (m : List (Usize × Usize)) : Prop where
  graph : sp.graph = kg
  outs : OutsRep kg sp.outs.val
  indexed : RowIndex kg sp.outs.val (some sp.dense)
  ix : IxMap sp.index m
  root : (0#usize, 0#usize) ∈ m
  held : ∀ q ∈ m, ∃ κ st, PathRep heap q.1.val κ ∧ sp.sets.val[q.2.val]? = some st ∧
    NodeSet kg st (Reached kg κ)
  len : sp.sets.val.length = m.length

section Spelling

variable {heap : eval.heap.Heap} {kg : eval.query.graph.KeyGraph}
  {sp : eval.query.graph.Spelling} {m : List (Usize × Usize)}

/-- The paths held are paths of the heap, each once. -/
theorem SpellRep.length_le (h : SpellRep heap kg sp m) : m.length ≤ heap.cells.val.length := by
  have hn : (m.map fun q => q.1.val).Nodup := by
    have := h.ix.nodup
    rw [show (m.map fun q => q.1.val) = (m.map (·.1)).map (·.val) by simp [List.map_map,
      Function.comp_def]]
    exact this.map (fun a b e => UScalar.eq_of_val_eq e)
  have hsub : (m.map fun q => q.1.val) ⊆ List.range heap.cells.val.length := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    obtain ⟨κ, -, hκ, -⟩ := h.held q hq
    exact List.mem_range.mpr hκ.lt
  have := (hn.subperm hsub).length_le
  simpa using this

/-- **`Spelling::new`**: the empty path, with the start. -/
theorem spelling_new_spec {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    (hwg : GraphWf kg) (hroom : kg.nodes.val + 2 ≤ Usize.max) :
    eval.query.graph.Spelling.try_new QueryTable.directIds Lemma_irEvalPathsPathBuffer
      (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _) kg () ⦃ r =>
        ∃ sp, r = (.Ok sp,()) ∧ SpellRep heap kg sp [(0#usize, 0#usize)] ⦄ := by
  unfold eval.query.graph.Spelling.try_new
  obtain ⟨ix,empty,hix⟩ := spec_imp_exists ix_new_map
  obtain ⟨⟨a,ix1⟩,put,-,hix1⟩ := spec_imp_exists
    (ix_insert_map hix 0#usize 0#usize (by simp) (by simp; scalar_tac))
  simp only [List.nil_append] at hix1
  obtain ⟨st,start,hst⟩ := spec_imp_exists (start_spec kg hroom)
  obtain ⟨outs,rows,houts⟩ := spec_imp_exists (out_edges_spec kg hwg)
  have stRun := direct_copy_result (call := eval.query.graph.KeyGraph.try_start QueryTable.directIds kg ()) start
  have outRun := direct_copy_result (call := eval.query.graph.KeyGraph.try_out_edges
    (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanTypingSlot _) kg ()) rows

  obtain ⟨_,ixRun,dense,ordered,rfl,good,marked⟩ := spec_imp_exists
    (index_positions_spec kg hroom outs.slice (by simpa [alloc.vec.Vec.val] using houts))
  obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
    (alloc.vec.Vec.new eval.query.table.IdSet) st (by simp; scalar_tac))
  simp only [empty,Lemma_irEvalPathsPathBuffer.register,put,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,stRun,outRun,alloc.vec.Vec.deref_mut,lift,ixRun,Lemma_irPlanTypingSlot.store,hv,spec_ok]
  refine ⟨_,rfl,rfl, good, marked, hix1, List.mem_singleton_self _, ?_, ?_⟩

  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    refine ⟨[], st, PathRep.nil hw.1, ?_, hst⟩
    show v.val[0]? = some st
    rw [hvv]
    rfl
  · show v.val.length = 1
    rw [hvv]
    rfl

/-- **The loop of `Spelling::at`**: from the nearest path above that the spelling holds, down the
way to the path, the set of each path on the way, from the set of the path above it. -/
theorem at_loop_spec (hwg : GraphWf kg) (hroom : kg.nodes.val + 2 ≤ Usize.max ∧
      heap.cells.val.length + 2 ≤ Usize.max)
    (steps : alloc.vec.Vec (Usize × Usize × eval.heap.Seg)) {κ : Key}
    (hway : WayRep heap κ steps.val) (h1 : SpellRep heap kg sp m)
    (hnot : ∀ st ∈ steps.val, st.1 ∉ m.map (·.1)) {k0 p0 : Usize} (hat : (p0, k0) ∈ m)
    (hp0 : PathRep heap p0.val (κ.take (κ.length - steps.val.length))) :
    eval.query.graph.Spelling.try_at_loop QueryTable.directIds Lemma_irEvalPathsPathBuffer
      (Lemma_irPlanTypingSlot _) sp.graph sp.outs sp.dense sp.index sp.sets () k0 steps
      (alloc.vec.Vec.len steps) ⦃ r =>
        ∃ pos pi sets m', r = (.Ok pos,pi,sets,()) ∧ m <+: m' ∧
          SpellRep heap kg { sp with index := pi, sets := sets } m' ∧
          ∃ p, (p, pos) ∈ m' ∧ PathRep heap p.val κ ⦄ := by

  have hg := h1.graph
  subst hg
  unfold eval.query.graph.Spelling.try_at_loop
  have hsl : steps.val.length ≤ κ.length := hway.1
  apply loop.spec_decr_nat
    (measure := fun (s : eval.paths.PathIndex × alloc.vec.Vec eval.query.table.IdSet × Unit × Usize ×
      Usize) => s.2.2.2.2.val)
    (inv := fun s => s.2.2.2.2.val ≤ steps.val.length ∧
      ∃ m', m <+: m' ∧ SpellRep heap sp.graph { sp with index := s.1, sets := s.2.1 } m' ∧
        (∃ p, (p, s.2.2.2.1) ∈ m' ∧ PathRep heap p.val (κ.take (κ.length - s.2.2.2.2.val))) ∧
        ∀ (j : Nat) st, j < s.2.2.2.2.val → steps.val[j]? = some st → st.1 ∉ m'.map (·.1))
  · rintro ⟨pi, sets, ⟨⟩, k, i⟩ ⟨hi, m', hpre, hrep, ⟨pa, hpa, hpak⟩, hfree⟩
    simp only at hi hpa hpak hfree ⊢
    unfold eval.query.graph.Spelling.try_at_loop.body
    by_cases hc : i > 0#usize
    · have hi0 : 0 < i.val := by simpa using hc
      simp only [hc, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi2, bind_ok]
      have hi2l : i2.val < steps.val.length := by rw [hi2v]; simp; omega
      obtain ⟨⟨p, before, sg⟩, hst⟩ : ∃ st, steps.val[i2.val]? = some st :=
        ⟨_, List.getElem?_eq_getElem hi2l⟩
      rw [vec_index_ok hst, bind_ok]
      simp only [uncurry]
      obtain ⟨hpk, -, -, ⟨g, hg, hsg⟩, -, -⟩ := hway.2 i2.val _ hst
      simp only at hpk hsg
      have hkey : κ.take (κ.length - i2.val) = κ.take (κ.length - i.val) ++ [g] := by
        obtain ⟨j, hj1, hj2⟩ : ∃ j, κ.length - i2.val = j + 1 ∧ κ.length - i.val = j :=
          ⟨κ.length - i.val, by rw [hi2v]; simp; omega, rfl⟩
        have hjl : j < κ.length := by omega
        have hgj : κ[j]? = some g := by
          rw [← hg]; congr 1; rw [hi2v]; simp; omega
        rw [hj1, hj2, List.take_succ_eq_append_getElem hjl]
        rw [List.getElem?_eq_getElem hjl] at hgj
        simp [Option.some.inj hgj]
      rw [hkey] at hpk
      have hpnot : p ∉ m'.map (·.1) := hfree i2.val _ (by rw [hi2v]; simp; omega) hst
      have hml := hrep.length_le
      -- the set of the path above
      obtain ⟨κa, sta, hκa, hsta, hNa⟩ := hrep.held _ hpa
      obtain rfl := given_pathRep_functional hpak hκa
      rw [vec_index_ok hsta, bind_ok]
      have houts : OutsRep sp.graph (alloc.vec.Vec.deref sp.outs).val := by
        simpa [alloc.vec.Vec.deref] using hrep.outs
      have indexed : RowIndex sp.graph sp.outs.deref.val (some sp.dense) := by
        simpa [alloc.vec.Vec.deref] using hrep.indexed
      obtain ⟨next,follow,hnext⟩ := spec_imp_exists
        (indexedFollow_spec hwg hroom.1 hsg _ houts indexed sta hNa)
      have found := direct_copy_result (call := eval.query.graph.KeyGraph.try_follow
        QueryTable.directIds sp.graph sp.outs.deref (some sp.dense) sta sg ()) follow

      have hlen : sets.val.length = m'.length := hrep.len
      have hroomix : m'.length + 1 ≤ Usize.max := by omega
      obtain ⟨⟨added2, pi1⟩, hins, -, hix⟩ :=
        spec_imp_exists (ix_insert_map hrep.ix p (alloc.vec.Vec.len sets) hpnot hroomix)

      obtain ⟨v2, hv2, hv2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec sets next
        (by rw [hlen]; omega))
      simp only [found,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        Lemma_irEvalPathsPathBuffer.register,hins,Lemma_irPlanTypingSlot.store,hv2,spec_ok]

      refine ⟨⟨by rw [hi2v]; simp; omega, m' ++ [(p, alloc.vec.Vec.len sets)],
        hpre.trans (List.prefix_append _ _), ?_, ⟨p, ?_, ?_⟩, ?_⟩, by rw [hi2v]; simp; omega⟩
      · refine ⟨hrep.graph, hrep.outs, hrep.indexed, hix, List.mem_append_left _ hrep.root, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · obtain ⟨κq, stq, hκq, hstq, hNq⟩ := hrep.held q hq
            refine ⟨κq, stq, hκq, ?_, hNq⟩
            show v2.val[q.2.val]? = some stq
            rw [hv2v, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hstq).1]
            exact hstq
          · simp only [List.mem_singleton] at hq
            subst hq
            refine ⟨_, next, hpk, ?_, ?_⟩
            · show v2.val[(alloc.vec.Vec.len sets).val]? = some next
              rw [hv2v]
              simp
            · obtain ⟨ys, h1, h2, h3⟩ := hnext
              refine ⟨ys, h1, h2, fun z => (h3 z).trans ?_⟩
              rw [reached_snoc hwg]
        · show v2.val.length = (m' ++ [(p, alloc.vec.Vec.len sets)]).length
          rw [hv2v]
          simp [hlen]
      · simp
      · show PathRep heap p.val (κ.take (κ.length - i2.val))
        rw [hkey]; exact hpk
      · intro j st hj hjs
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton, not_or]
        refine ⟨hfree j st (by omega) hjs, ?_⟩
        intro e
        have := hway.ne (i := j) (j := i2.val) (by omega) hjs hst
        exact this (by simp only; exact e.symm)
    · simp only [hc, ↓reduceIte, spec_ok]
      have hi0 : i.val = 0 := by
        have : ¬ 0 < i.val := by simpa using hc
        omega
      rw [hi0, Nat.sub_zero, List.take_length] at hpak
      exact ⟨k,pi,sets,m',rfl,hpre, hrep, pa, hpa, hpak⟩
  · refine ⟨by simp, m, List.prefix_refl _, h1, ⟨p0, hat, ?_⟩, ?_⟩
    · simpa using hp0
    · intro j st _ hjs
      exact hnot st (List.mem_of_getElem? hjs)

/-- **`Spelling::at`**: the position of the set of the nodes reached along the key of the path. -/
theorem at_spec {nodes : List ir.program.Node} (hw : WfHeap nodes heap) (hwg : GraphWf kg)
    (hroom : kg.nodes.val + 2 ≤ Usize.max ∧ heap.cells.val.length + 2 ≤ Usize.max)
    (h : SpellRep heap kg sp m) (path : Usize) {κ : Key} (hp : PathRep heap path.val κ) :
    eval.query.graph.Spelling.try_at QueryTable.directIds Lemma_irEvalPathsPathBuffer
      (Lemma_irPlanTypingSlot _) sp heap path () ⦃ r =>
      ∃ pos dst m', r = (.Ok pos,dst,()) ∧ m <+: m' ∧ SpellRep heap kg dst m' ∧
        ∃ st, dst.sets.val[pos.val]? = some st ∧ NodeSet kg st (Reached kg κ) ⦄ := by
  unfold eval.query.graph.Spelling.try_at
  obtain ⟨⟨k,steps⟩,known,hway,hnot,p0,hp0,hpr0,-⟩ := spec_imp_exists
    (known_above_spec_of hw (fun p => p ∈ m.map (·.1)) (fun p v => (p,v) ∈ m)
      (ix_get_map h.ix) (List.mem_map.mpr ⟨_,h.root,rfl⟩) path κ hp)
  have ha : eval.paths.ascend_to_known Lemma_irEvalPathsPathBuffer heap sp.index 0#usize path () =
      ok (.Ok (k,steps),()) := by
    unfold eval.paths.known_above at known
    obtain ⟨⟨r,⟨⟩⟩,run,eq⟩ := (bind_eq_ok ..).mp known
    cases r <;> simp [uncurry] at eq
    subst_vars
    exact run
  obtain ⟨_,loopRun,k1,pi,sets,m',rfl,hpre,hrep,p,hpm,hpk⟩ :=
    spec_imp_exists (at_loop_spec hwg hroom steps hway h hnot hp0 hpr0)
  simp only [ha,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,loopRun,spec_ok]
  refine ⟨k1,_,m',rfl,hpre,hrep,?_⟩

  obtain ⟨κ', st, hκ', hst, hN⟩ := hrep.held _ hpm
  obtain rfl := given_pathRep_functional hpk hκ'
  exact ⟨st, hst, hN⟩

/-- **`Spelling::spells`**: the graph spells the key of the path. -/
theorem spelling_spells_spec {nodes : List ir.program.Node} (hw : WfHeap nodes heap)
    (hwg : GraphWf kg)
    (hroom : kg.nodes.val + 2 ≤ Usize.max ∧ heap.cells.val.length + 2 ≤ Usize.max)
    (h : SpellRep heap kg sp m) (path : Usize) {κ : Key} (hp : PathRep heap path.val κ) :
    eval.query.graph.Spelling.try_spells QueryTable.directIds Lemma_irEvalPathsPathBuffer
      (Lemma_irPlanTypingSlot _) sp heap path () ⦃ r =>
      ∃ answer dst, r = (.Ok answer,dst,()) ∧ (∃ m', m <+: m' ∧ SpellRep heap kg dst m') ∧
        (answer = true ↔ (decodeGraph kg).Spells κ) ⦄ := by
  unfold eval.query.graph.Spelling.try_spells
  obtain ⟨_,run,k,sp1,m',rfl,hpre,hrep,st,hst,hN⟩ :=
    spec_imp_exists (at_spec hw hwg hroom h path hp)
  simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]

  rw [vec_index_ok hst, bind_ok]
  rw [hrep.graph]
  refine spec_bind (ends_in_spec kg hN) ?_
  intro b hb
  rw [spec_ok]
  refine ⟨b,sp1,rfl,⟨m', hpre, hrep⟩, ?_⟩
  rw [hb, spells_iff_walk]
  constructor
  · rintro ⟨n, hn, hw', -⟩
    exact ⟨n.val, hw', by simp only [decodeGraph, List.mem_map]; exact ⟨n, hn, rfl⟩⟩
  · rintro ⟨z, hwz, hz⟩
    simp only [decodeGraph, List.mem_map] at hz
    obtain ⟨n, hn, rfl⟩ := hz
    exact ⟨n, hn, hwz, hwg.2 n hn⟩

end Spelling

end Lemma.Link.QueryGraph
