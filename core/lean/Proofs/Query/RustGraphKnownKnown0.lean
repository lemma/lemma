module
public import Proofs.Query.RustGraphKnownReach

/-! Part C6b of goal 5: the first loop of `known_graph` (`known_loop0_spec`). For every `given` of
the closure: the key at the root of its node followed by its own key (`whole_loop_spec`), the chain
of its own key when that key, with every position `0` made `1`, is of a member with a fallback
(`key_of_fallback`, `knownSel`), then what `consults_rows` adds with the fallback ends
(`Ends::Fallback`). The loop keeps `LP` with `sel := knownSel`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable
  Lemma.Link.QueryGraph Lemma.Link.RoomUnit Lemma.Link.QueryClose

/-- **The key at the root of the node followed by the own key**: the inner loop of `known_graph`
appends `own` to `whole`. -/
theorem whole_loop_spec (own whole : alloc.vec.Vec eval.heap.Seg)
    (hroom : whole.val.length + own.val.length ≤ Usize.max) :
    eval.query.graph.known_graph_loop0_loop0 own whole 0#usize ⦃ r =>
      r.val = whole.val ++ own.val ⦄ := by
  unfold eval.query.graph.known_graph_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.heap.Seg × Usize => own.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ own.val.length ∧ q.1.val = whole.val ++ own.val.take q.2.val)
  · rintro ⟨s, j⟩ ⟨hj, he⟩
    dsimp only at hj he ⊢
    unfold eval.query.graph.known_graph_loop0_loop0.body
    by_cases hlt : j < alloc.vec.Vec.len own
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < own.val.length := by simpa [alloc.vec.Vec.len] using hlt
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      have hsl : s.val.length = whole.val.length + j.val := by
        rw [he]; simp; omega
      refine spec_bind (alloc.vec.Vec.push_spec s _ (by omega)) ?_
      intro s1 hs1
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
      rw [hj1, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by simp at hj1v; omega, ?_⟩, by simp at hj1v; omega⟩
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      rw [hs1, he, hj1', List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some,
        List.append_assoc]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : j.val = own.val.length := by
        have : ¬ j.val < own.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      rw [he, this, List.take_length]
  · exact ⟨Nat.zero_le _, by simp⟩

/-- The visit that emitted a given has already interned its whole key and its
normalized whole key. Both passes can read them from the inherited heap. -/
def OwnKeysHeld (heap : eval.heap.Heap) (a : AClosed) : Prop :=
  ∀ g ∈ a.givens, (∃ i, PathRep heap i (a.base g.node ++ ownKey g)) ∧
    ∃ i, PathRep heap i (Demand.zeroToOne (a.base g.node ++ ownKey g))

theorem OwnKeysHeld.mono {heap heap' : eval.heap.Heap} {a : AClosed}
    (h : OwnKeysHeld heap a) (ext : HeapExtends heap heap') : OwnKeysHeld heap' a := by
  intro g hg
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h g hg
  exact ⟨⟨i, heapExtends_path ext hi⟩, j, heapExtends_path ext hj⟩

section Loop

variable {nodes : List ir.program.Node} {W : eval.query.world.World} {w : World} {L : Limits}
  {heap : eval.heap.Heap} {ps : List Place} {cl : eval.query.machine.Closed} {a : AClosed}

/-- **The loop over the `given`s of `known_graph`.** -/
theorem known_loop0_spec (hC : CEnv nodes W w L heap ps) (held : OwnKeysHeld heap a)
    (hrep : ClosedRep W.ctx.request.values.val heap ps cl a)
    (hlab : ∀ g ∈ a.givens, g.label < nameLimit)
    (hgd : ∀ g ∈ a.givens, g.place.frame.instance.definition = g.definition)
    (hgc : ∀ g ∈ a.givens, ∀ rv, g.supplied = some rv → ∃ k, w.ctx.req k = some rv)
    {av : alloc.vec.Vec Usize} (hat : av.val.map (·.val) = List.range a.nodes) {N0 : Nat}
    (hroom : N0 + givenBudget allSel w.ctx (TW W w.ctx L.rows) a.givens + rowBudget w.ctx L a + 6 ≤ Usize.max)
    (hheap : heap.cells.val.length < Usize.max)
    {b0 : eval.query.graph.GraphBuilder} {walked0 : eval.table.KeyTable}
    (I0 : LP nodes w L heap a (knownSel w.ctx a) .Fallback (TW W w.ctx L.rows) N0 0 heap b0
      walked0) :
    eval.query.graph.known_graph_loop0 W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths W.globals W.global_sets heap cl W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request b0 av walked0 0#usize ⦃ y =>
      ∃ heap' b' walked', y = RD W heap' b' ∧
        LP nodes w L heap a (knownSel w.ctx a) .Fallback (TW W w.ctx L.rows) N0 a.givens.length
          heap' b' walked' ∧
        Consultations nodes W w L heap cl a .Fallback walked0 (fun _ => True) a.givens.length
          heap' walked' ⦄ := by
  have hGl : cl.givens.val.length = a.givens.length := hrep.givens.length_eq
  have hnl : a.givens.length ≤ givenBudget allSel w.ctx (TW W w.ctx L.rows) a.givens :=
    by unfold givenBudget; omega
  unfold eval.query.graph.known_graph_loop0
  apply loop.spec_decr_nat
    (measure := fun s => a.givens.length - s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val)
    (inv := fun s => ∃ (heap' : eval.heap.Heap) (b' : eval.query.graph.GraphBuilder)
      (walked' : eval.table.KeyTable) (i : Usize), s = RS W heap' b' walked' i ∧
      LP nodes w L heap a (knownSel w.ctx a) .Fallback (TW W w.ctx L.rows) N0 i.val heap' b'
        walked' ∧
      Consultations nodes W w L heap cl a .Fallback walked0 (fun _ => True) i.val heap' walked')
  · rintro s ⟨heap', b', walked', i, rfl, hI, visits⟩
    simp only [RS]
    unfold eval.query.graph.known_graph_loop0.body
    have hmax : 4294967295 ≤ Usize.max := by scalar_tac
    obtain ⟨hle, hx, hw, hcl, ⟨direct, walks, A, E, I, hS, hD, hW⟩, hwk⟩ := hI
    by_cases hc : i < alloc.vec.Vec.len cl.givens
    · simp only [hc, ↓reduceIte]
      have hc' : i.val < a.givens.length := by
        rw [← hGl]; simpa [alloc.vec.Vec.len] using hc
      obtain ⟨x, hxg⟩ : ∃ x, cl.givens.val[i.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hrep' := closedRep_mono hx hrep
      obtain ⟨g, hgi, hg⟩ := forall₂_getElem? hrep'.givens hxg
      have hgm : g ∈ a.givens := List.mem_of_getElem? hgi
      rw [vec_index_ok hxg, bind_ok]
      have htk := take_succ_of hgi
      have hsG := givenBudget_snoc (knownSel w.ctx a) w.ctx (TW W w.ctx L.rows) (a.givens.take i.val) g rfl hwk
      rw [← htk] at hsG
      have hlG := givenBudget_take (knownSel w.ctx a) w.ctx (TW W w.ctx L.rows) a.givens (i.val + 1)
      have cap : rowParts (emittedPool w.ctx L a) direct ≤ rowBudget w.ctx L a := rowParts_le _
      have hfil := filter_take_succ' hgi (knownSel w.ctx a)
      have hgn : g.node < a.nodes := I.parts.ok.2.2 g hgm
      have hxn : x.node.val = g.node := hg.1
      -- the own key
      have path := QueryCanon.pathRep_length_le hw hg.2.2.1
      have idx := Lists.path_lt hg.2.2.1
      refine spec_bind (own_parts_spec hw hg (hlab g hgm) (by omega)) ?_
      intro v1 hv1
      have hkl : (ownKey g).length = g.inst.length + 1 := by simp [ownKey]
      have hv1l : v1.val.length = g.inst.length + 1 := by rw [hv1.length_eq, hkl]
      -- the context of the node
      obtain ⟨cx, hcx⟩ : ∃ cx, cl.contexts.val[x.node.val]? = some cx :=
        ⟨_, List.getElem?_eq_getElem (by rw [hrep'.nodes, hxn]; exact hgn)⟩
      have hctx := hrep'.ctx _ _ hcx
      rw [hxn] at hctx
      rw [vec_index_ok hcx, bind_ok]
      refine spec_bind (Encode.path_segments_spec heap' hw cx.base _ hctx.1) ?_
      rintro whole ⟨hwh, -⟩
      have hwl : whole.val.length = (a.base g.node).length := hwh.length_eq
      obtain ⟨⟨iKey, raw⟩, normalized⟩ := (held.mono hx) g hgm
      have rawLen := lt_of_le_of_lt (QueryCanon.pathRep_length_le hw raw) raw.lt
      simp only [List.length_append, hkl] at rawLen
      refine spec_bind (whole_loop_spec v1 whole (by omega)) ?_
      intro whole1 hw1
      have hs1 : List.Forall₂ SegRep (alloc.vec.Vec.deref whole1).val
          (a.base g.node ++ ownKey g) := by
        simpa [alloc.vec.Vec.deref, hw1] using List.rel_append hwh hv1
      have hw1l : whole1.val.length = (a.base g.node).length + g.inst.length + 1 := by
        rw [hw1]; simp; omega
      have hlen1 : (alloc.vec.Vec.len whole1).val = whole1.val.length := alloc.vec.Vec.len_val _
      have len : (alloc.vec.Vec.len whole1).val = (a.base g.node ++ ownKey g).length := by
        rw [hlen1, hw1l, List.length_append, hkl]; omega
      refine spec_bind (path_of_prefix_hit hw _ _ hs1 raw (alloc.vec.Vec.len whole1) len.le) ?_
      rintro ⟨key, heap1⟩ ⟨same, hp1⟩
      dsimp only at same
      subst heap1
      rw [len, List.take_length] at hp1
      refine spec_bind (key_of_fallback_hit hC.wc.agree heap' hw key hp1 normalized) ?_
      rintro ⟨bf, heap2⟩ ⟨same, hbf⟩
      dsimp only at same
      subst heap2
      have hsel : knownSel w.ctx a g = bf := by
        unfold knownSel
        cases bf with
        | true =>
          simp only [decide_eq_true_eq]
          simpa [Ctx.evidence, ownKey] using hbf.mp rfl
        | false =>
          simp only [decide_eq_false_iff_not]
          intro h; exact absurd (hbf.mpr (by simpa [Ctx.evidence, ownKey] using h)) (by simp)
      have hNi := hS.nodes
      have hKi := hS.keys
      have hPi := hS.pats
      have hEi := hS.edges
      -- the own chain, when the own key is of a member with a fallback
      refine spec_bind (Pₘ := fun b2 => ∃ A2, PState a ((a.givens.take (i.val + 1)).filter
          (knownSel w.ctx a)) direct walks w.ctx.prog.root L.rows b2 A2 E ∧
          Sz b2 (N0 + givenBudget (knownSel w.ctx a) w.ctx (TW W w.ctx L.rows) (a.givens.take i.val) + rowParts (emittedPool w.ctx L a) direct + memberDebit (knownSel w.ctx a) (a.givens.take i.val) g)) ?_ ?_
      · rw [hfil, hsel]
        cases bf with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, spec_ok]
          exact ⟨A, I, hS.mono (by omega)⟩
        | true =>
          simp only [↓reduceIte]
          refine spec_bind (end_step I ⟨by omega, by omega⟩) ?_
          rintro ⟨e, b1⟩ ⟨hE, I1, hEN, h1, h2, h3, h4, -⟩
          dsimp only at hE I1 hEN h1 h2 h3 h4 ⊢
          have hS1 := hS.end h1 h2 h3 h4
          obtain ⟨u, hu, huv⟩ := at_getElem? hat (j := x.node.val) (by omega)
          rw [vec_index_ok hu]
          simp only [bind_ok]
          have hu' : u.val = g.node := by rw [huv, hxn]
          refine spec_mono (member_chain hsel I1 hEN hE hu' hgm (alloc.vec.Vec.deref v1)
            (by simpa [alloc.vec.Vec.deref] using hv1) (by simp) hS1 (by omega)) ?_
          rintro b2 ⟨I2, sizes⟩
          exact ⟨_, I2, sizes⟩
      rintro b2 ⟨A2, I2, hS2⟩
      refine spec_bind (graphCall (cons_step (hC.mono hx hw) hg hgm (hgd g hgm) (hgc g hgm) .Fallback hwk
        (by simp; omega) I2 (hS2.mono (by omega) : Sz _ (N0 + givenBudget (knownSel w.ctx a) w.ctx (TW W w.ctx L.rows) (a.givens.take i.val) + memberDebit (knownSel w.ctx a) (a.givens.take i.val) g + rowParts (emittedPool w.ctx L a) direct)) hD hW (by omega) (by omega))) ?_
      rintro ⟨W', heap3, b3, walked3⟩ ⟨call, hW', hx3, hw3, hc3, site, direct', walks', A', E', I3, hS3, hD3,
        hW3, hwk3⟩
      dsimp only at hW' hx3 hw3 hc3 I3 hS3 hD3 hW3 hwk3 ⊢
      subst hW'
      obtain ⟨i7, hi7, hi7v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi7]
      show (do
        let i7 ← ok i7
        ok (cont (RS W' heap3 b3 walked3 i7))) ⦃ _ ⦄
      rw [bind_ok, spec_ok]
      have hi7' : i7.val = i.val + 1 := by simpa using hi7v
      refine ⟨⟨heap3, b3, walked3, i7, rfl, ⟨by omega, heapExtends_trans hx hx3, hw3, ?_,
        ⟨direct', walks', A', E', ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact hc3.trans hcl
      · rw [hi7']; exact I3
      · rw [hi7', hsG]; exact hS3.mono (by omega)
      · rw [hi7', htk]; exact hD3
      · rw [hi7', htk]; exact hW3
      · rw [hi7', htk]; exact hwk3
      · rw [hi7']
        exact .step ⟨i.val,x,g,heap',b2,walked',heap3,b3,walked3⟩ visits
          ⟨hxg,hgi,hx,hcl,hw,hg.2.2.2.2.2.2.1,hgc g hgm,hwk,call,site⟩ trivial
      · show a.givens.length - i7.val < a.givens.length - i.val
        omega
    · simp only [hc, ↓reduceIte, spec_ok]
      have : i.val = a.givens.length := by
        have : ¬ i.val < cl.givens.val.length := by simpa [alloc.vec.Vec.len] using hc
        omega
      rw [this] at I hS hD hW hwk visits
      exact ⟨heap', b', walked', rfl, ⟨le_refl _, hx, hw, hcl, ⟨direct, walks, A, E, I, hS, hD, hW⟩,
        hwk⟩, visits⟩
  · exact ⟨heap, b0, walked0, 0#usize, rfl, I0, .start⟩

end Loop

end Lemma.Link.QueryGraphKnown
