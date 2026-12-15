module
public import Proofs.Query.RustGraphKnownKnown0
public import Proofs.Query.RustGraphSpells

/-! Part C6b of goal 5: `known_graph` (`known_graph_spec`, `known_graph_closed`). The reach graph
(`reach_graph_spec`); then the contexts, the first loop (`known_loop0_spec`: the own keys that
`knownSel` keeps and what `consults_rows` adds with the fallback ends), and the second loop
(`known_loop1_spec`): for the first entry of each key id of the request, the chain of its key from
the start when the reach graph spells it (`KeyGraph::spells`, `spells_spec`). The graph spells
exactly `KnownSpells` (`known_graph_spec`); with `closed_known` exactly `Known`
(`known_graph_closed`, RustGraphKnownTW.lean).

The room of the second loop is a Lean size: the parts of the keys the request supplies
(`reqParts`). An id of a key is the only id of that key in a well formed heap, so the first entry
of an id is the first entry of its key, and every key gets one chain at most. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable
  Lemma.Link.QueryGraph Lemma.Link.RoomUnit Lemma.Link.QueryClose

/-! ## The parts of the keys a request supplies -/

open Classical in
/-- The parts of the keys that a request supplies: the sum of their lengths, when they are finitely
many (`Ctx.Intake`), else 0. -/
noncomputable def reqParts (f : Key → Option ReqVal) : Nat :=
  if h : ∃ S : Finset Key, ∀ k, f k ≠ none → k ∈ S then
    ∑ k ∈ (Classical.choose h).filter (fun k => f k ≠ none), k.length
  else 0

/-- Distinct keys that a request supplies have at most `reqParts` parts. -/
theorem sum_le_reqParts {f : Key → Option ReqVal} (hfin : ∃ S : Finset Key, ∀ k, f k ≠ none → k ∈ S)
    {ks : List Key} (hnd : ks.Nodup) (hks : ∀ κ ∈ ks, f κ ≠ none) :
    (ks.map List.length).sum ≤ reqParts f := by
  classical
  unfold reqParts
  simp only [hfin, ↓reduceDIte]
  have hS := Classical.choose_spec hfin
  rw [← List.sum_toFinset _ hnd]
  apply Finset.sum_le_sum_of_subset
  intro κ hκ
  have hκ' := List.mem_toFinset.mp hκ
  exact Finset.mem_filter.mpr ⟨hS κ (hks κ hκ'), hks κ hκ'⟩

/-- A key has an entry of the request exactly when the request supplies it. -/
theorem entry_iff_req {heap : eval.heap.Heap} {rq : eval.request.Request}
    {f : Key → Option ReqVal} (hr : RequestRep heap rq f) (κ : Key) :
    (∃ (j : Nat) (e : Usize × Usize), rq.entries.val[j]? = some e ∧ PathRep heap e.1.val κ) ↔
      f κ ≠ none := by
  classical
  constructor
  · intro h
    let j0 := Nat.find h
    obtain ⟨e0, he0, hp0⟩ := Nat.find_spec h
    obtain ⟨k, x, hk, hx⟩ := hr.1 e0 (List.mem_of_getElem? he0)
    obtain rfl := QueryWorld.pathRep_fun hp0 hk
    have hfx : f κ = some x := (hr.2.1 κ x).mpr ⟨j0, e0, he0, hp0, fun j e' hj he' hp' =>
      Nat.find_min h hj ⟨e', he', hp'⟩, hx⟩
    rw [hfx]; simp
  · intro h
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨i, e, he, hp, -, -⟩ := (hr.2.1 κ x).mp hx
    exact ⟨i, e, he, hp⟩

/-! ## The loop over the entries of the request -/

/-- What the loop over the entries keeps after the entries before `i`: the direct runs `dq` added
spell the keys `ks`, distinct, each the key of an entry before `i` that `R` holds of, and every
such key. -/
def LQ (heap : eval.heap.Heap) (entries : List (Usize × Usize)) (R : Key → Prop) (a : AClosed)
    (gsel : List AGiven) (direct : List BRun) (walks : List WPart) (root Lr E N1 i : Nat)
    (b : eval.query.graph.GraphBuilder) : Prop :=
  i ≤ entries.length ∧ ∃ (dq : List BRun) (ks : List Key) (A : Built), PState a gsel (direct ++ dq) walks root Lr b A E ∧
    Sz b (N1 + (ks.map List.length).sum) ∧
    (∀ k, (∃ q ∈ dq, List.Forall₂ SegPat.Spells q.2.1 k) ↔ k ∈ ks) ∧ ks.Nodup ∧
    ∀ κ, κ ∈ ks ↔ (∃ j < i, ∃ e, entries[j]? = some e ∧ PathRep heap e.1.val κ) ∧ R κ

section Loop1

variable {nodes : List ir.program.Node} {a : AClosed} {gsel : List AGiven} {direct : List BRun}
  {walks : List WPart} {root Lr E : Nat}

theorem lt_succ_split {P : Nat → Prop} {i : Nat} :
    (∃ j < i + 1, P j) ↔ (∃ j < i, P j) ∨ P i := by
  constructor
  · rintro ⟨j, hj, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact Or.inl ⟨j, hj, h⟩
    · exact Or.inr h
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨i, by omega, h⟩

/-- **The loop over the entries of the request**: for the first entry of each key id, the chain of
its key from the start when the reach graph spells it. -/
theorem known_loop1_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {f : Key → Option ReqVal} (hw : WfHeap nodes heap) (hreq : RequestRep heap ctx.request f)
    (hfin : ∃ S : Finset Key, ∀ k, f k ≠ none → k ∈ S)
    (hkey : ∀ k, f k ≠ none → k ≠ [] ∧ Segment.position 0 ∉ k)
    (spelled : eval.query.graph.KeyGraph) (hwf : GraphWf spelled) {N1 : Nat}
    (hroom : N1 + reqParts f + 3 ≤ Usize.max)
    {b0 : eval.query.graph.GraphBuilder}
    (I0 : LQ heap ctx.request.entries.val (decodeGraph spelled).Spells a gsel direct walks root Lr
      E N1 0 b0) :
    eval.query.graph.known_graph_loop1 heap spelled ctx.program ctx.annotations ctx.tables
      ctx.request.values ctx.request.entries ctx.request.first b0 0#usize ⦃ b' =>
      LQ heap ctx.request.entries.val (decodeGraph spelled).Spells a gsel direct walks root Lr E
        N1 ctx.request.entries.val.length b' ⦄ := by
  set ents := ctx.request.entries.val with hents
  set R := (decodeGraph spelled).Spells
  unfold eval.query.graph.known_graph_loop1
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.graph.GraphBuilder × Usize => ents.length - q.2.val)
    (inv := fun q => LQ heap ents R a gsel direct walks root Lr E N1 q.2.val q.1)
  · rintro ⟨b, i⟩ ⟨hle, dq, ks, A, I, hS, hdq, hnd, hks⟩
    dsimp only at hle I hS hdq hnd hks ⊢
    unfold eval.query.graph.known_graph_loop1.body
    have hmax : 4294967295 ≤ Usize.max := by scalar_tac
    by_cases hc : i < alloc.vec.Vec.len ctx.request.entries
    · simp only [hc, ↓reduceIte]
      have hc' : i.val < ents.length := by simpa [alloc.vec.Vec.len] using hc
      obtain ⟨e, he⟩ : ∃ e, ents[i.val]? = some e := ⟨_, List.getElem?_eq_getElem hc'⟩
      rw [vec_index_ok he, bind_ok]
      obtain ⟨κ, x, hκ, -⟩ := hreq.1 e (List.mem_of_getElem? he)
      have hfκ : f κ ≠ none := (entry_iff_req hreq κ).mp ⟨i.val, e, he, hκ⟩
      obtain ⟨hne, hz⟩ := hkey κ hfκ
      have hksf : ∀ κ' ∈ ks, f κ' ≠ none := fun κ' h =>
        (entry_iff_req hreq κ').mp (let ⟨⟨j, _, e', h1, h2⟩, _⟩ := (hks κ').mp h; ⟨j, e', h1, h2⟩)
      have hel : ents.length ≤ Usize.max := ctx.request.entries.property
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      have hi2' : i2.val = i.val + 1 := by simpa using hi2v
      -- the keys of the entries before `i + 1`
      have hstep : ∀ κ', (∃ j < i2.val, ∃ e', ents[j]? = some e' ∧ PathRep heap e'.1.val κ') ↔
          (∃ j < i.val, ∃ e', ents[j]? = some e' ∧ PathRep heap e'.1.val κ') ∨ κ' = κ := by
        intro κ'
        rw [hi2', lt_succ_split]
        constructor
        · rintro (h | ⟨e', he', hp'⟩)
          · exact Or.inl h
          · rw [he] at he'; cases he'
            exact Or.inr (QueryWorld.pathRep_fun hp' hκ)
        · rintro (h | rfl)
          · exact Or.inl h
          · exact Or.inr ⟨e, he, hκ⟩
      -- an entry before `i` of the same key id: the key is in `ks` already when `R` holds of it
      have hsame : ∀ κ', ((∃ j < i.val, ∃ e', ents[j]? = some e' ∧ PathRep heap e'.1.val κ') ∨
          κ' = κ) ∧ R κ' → (¬ (∀ j < i.val, ∀ e', ents[j]? = some e' → e'.1 ≠ e.1)) →
          κ' ∈ ks := by
        rintro κ' ⟨h | rfl, hR⟩ hnf
        · exact (hks κ').mpr ⟨h, hR⟩
        · simp only [not_forall, not_not, exists_prop] at hnf
          obtain ⟨j, hj, e', he', heq⟩ := hnf
          exact (hks κ').mpr ⟨⟨j, hj, e', he', by rw [heq]; exact hκ⟩, hR⟩
      refine spec_bind (first_entry_is_spec hreq e.1 i ⟨e, he, rfl⟩) ?_
      intro bf hbf
      refine spec_bind (Pₘ := fun b' => LQ heap ents R a gsel direct walks root Lr E N1 i2.val b')
        ?_ ?_
      · cases bf with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
          have hnf : ¬ (∀ j < i.val, ∀ e', ents[j]? = some e' → e'.1 ≠ e.1) :=
            fun h => absurd (hbf.mpr h) (by simp)
          refine ⟨by omega, dq, ks, A, I, hS, hdq, hnd, fun κ' => ?_⟩
          rw [hstep κ']
          constructor
          · intro h
            obtain ⟨h1, h2⟩ := (hks κ').mp h
            exact ⟨Or.inl h1, h2⟩
          · intro h; exact hsame κ' h hnf
        | true =>
          simp only [↓reduceIte]
          have hfirst := hbf.mp rfl
          refine spec_bind (Encode.path_segments_spec heap hw e.1 κ hκ) ?_
          rintro segs ⟨hsr, -⟩
          have hsr' : List.Forall₂ SegRep (alloc.vec.Vec.deref segs).val κ := by
            simpa [alloc.vec.Vec.deref] using hsr
          refine spec_bind (spells_spec spelled hwf (alloc.vec.Vec.deref segs) hsr') ?_
          intro b1 hb1
          -- `κ` is not in `ks`: an earlier entry of `κ` has the same id
          have hnot : κ ∉ ks := by
            intro hm
            obtain ⟨⟨j, hj, e', he', hp'⟩, -⟩ := (hks κ).mp hm
            have hid : e'.1.val = e.1.val := hw.2.2.1 _ _ κ hp' hκ
            exact hfirst j hj e' he' (UScalar.eq_of_val_eq hid)
          cases b1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
            have hnR : ¬ R κ := fun h => absurd (hb1.mpr h) (by simp)
            refine ⟨by omega, dq, ks, A, I, hS, hdq, hnd, fun κ' => ?_⟩
            rw [hstep κ']
            constructor
            · intro h
              obtain ⟨h1, h2⟩ := (hks κ').mp h
              exact ⟨Or.inl h1, h2⟩
            · rintro ⟨h | rfl, hR⟩
              · exact (hks κ').mpr ⟨h, hR⟩
              · exact absurd hR hnR
          | true =>
            simp only [↓reduceIte]
            have hR : R κ := hb1.mp rfl
            have hsum : ((ks ++ [κ]).map List.length).sum ≤ reqParts f :=
              sum_le_reqParts hfin (List.nodup_append.mpr ⟨hnd, List.nodup_singleton _,
                fun a ha b hb => by rw [List.mem_singleton.mp hb]; rintro rfl; exact hnot ha⟩)
                (fun κ' h => by
                  rcases List.mem_append.mp h with h | h
                  · exact hksf κ' h
                  · rw [List.mem_singleton.mp h]; exact hfκ)
            simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil] at hsum
            refine spec_mono (direct_step I hS (alloc.vec.Vec.deref segs) hsr' hne
              (by omega)) ?_
            rintro b2 ⟨I2, hS2⟩
            refine ⟨by omega, dq ++ [(0, κ.map SegPat.ofSegment, E)], ks ++ [κ], _,
              by simpa using I2, ?_, fun k => ?_, ?_, fun κ' => ?_⟩
            · simpa [Nat.add_assoc] using hS2
            · rw [direct_snoc hz k, hdq k]; simp
            · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _,
                fun a ha b hb => by rw [List.mem_singleton.mp hb]; rintro rfl; exact hnot ha⟩
            · rw [hstep κ', List.mem_append, List.mem_singleton]
              constructor
              · rintro (h | rfl)
                · obtain ⟨h1, h2⟩ := (hks κ').mp h
                  exact ⟨Or.inl h1, h2⟩
                · exact ⟨Or.inr rfl, hR⟩
              · rintro ⟨h | rfl, hR'⟩
                · exact Or.inl ((hks κ').mpr ⟨h, hR'⟩)
                · exact Or.inr rfl
      intro b' hb'
      rw [hi2, bind_ok, spec_ok]
      exact ⟨hb', by rw [hi2']; omega⟩
    · simp only [hc, ↓reduceIte, spec_ok]
      have : i.val = ents.length := by
        have : ¬ i.val < ents.length := by simpa [alloc.vec.Vec.len] using hc
        omega
      rw [this] at hks
      exact ⟨le_refl _, dq, ks, A, I, hS, hdq, hnd, hks⟩
  · exact I0

end Loop1

/-! ## `known_graph` -/

section Known

variable {nodes : List ir.program.Node} {W : eval.query.world.World} {w : World} {L : Limits}
  {heap : eval.heap.Heap} {ps : List Place} {cl : eval.query.machine.Closed} {a : AClosed}

/-- The known builder pays for shared closure suffixes, distinct walked
members, distinct eligible supplied row keys and distinct request keys. -/
noncomputable def knownSize (c : Ctx) (L : Limits) (steps : Nat) (a : AClosed) : Nat :=
  2 * (a.nodes + runCharge (edgeRuns a) + 1 + givenBudget (knownSel c a) c steps a.givens +
    rowBudget c L a + reqParts c.req)

/-- Reach, fallback construction and request filtering in execution order.
Keep the raw builder even for runs where pruning discards every edge. -/
def KnownBuild (nodes : List ir.program.Node) (W : eval.query.world.World) (w : World) (L : Limits)
    (heap : eval.heap.Heap) (cl : eval.query.machine.Closed) (a : AClosed)
    (g : eval.query.graph.KeyGraph) (last : eval.heap.Heap)
    (spelled : eval.query.graph.KeyGraph) (mid : eval.heap.Heap)
    (start : eval.query.graph.GraphBuilder) (av : alloc.vec.Vec Usize)
    (ctx : eval.query.graph.GraphBuilder) (kt : eval.table.KeyTable) (fallback : eval.query.graph.GraphBuilder)
    (walked : eval.table.KeyTable) (raw : eval.query.graph.GraphBuilder) : Prop :=
  ∃ A,
    eval.query.graph.reach_graph W heap cl = ok (spelled,W,mid) ∧
    (∃ first ids ready table builder,
      ReachBuild nodes W w L heap cl a spelled mid first ids ready table builder) ∧ GraphWf spelled ∧
    eval.query.graph.GraphBuilder.new = ok start ∧
    eval.query.graph.contexts mid start cl = ok (av,ctx) ∧ eval.table.KeyTable.new = ok kt ∧
    eval.query.graph.known_graph_loop0 W.ctx.program W.ctx.annotations W.ctx.tables
      W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished W.waiting
      W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths W.globals W.global_sets
      mid cl W.ctx.program W.ctx.annotations W.ctx.tables W.ctx.request ctx av kt 0#usize =
        ok (RD W last fallback) ∧
    LP nodes w L mid a (knownSel w.ctx a) .Fallback (TW W w.ctx L.rows)
      (a.nodes + runCharge (edgeRuns a) + 1) a.givens.length last fallback walked ∧
    Consultations nodes W w L mid cl a .Fallback kt (fun _ => True) a.givens.length last walked ∧
    RequestRep last W.ctx.request w.ctx.req ∧
    eval.query.graph.known_graph_loop1 last spelled W.ctx.program W.ctx.annotations W.ctx.tables
      W.ctx.request.values W.ctx.request.entries W.ctx.request.first fallback 0#usize = ok raw ∧
    BuilderRep raw A ∧ A.ends.length ≤ 1 ∧
    Sz raw (a.nodes + runCharge (edgeRuns a) + 1 +
      givenBudget allSel w.ctx (TW W w.ctx L.rows) a.givens + rowBudget w.ctx L a + reqParts w.ctx.req) ∧
    eval.query.graph.GraphBuilder.finish raw = ok g

/-- **`known_graph`** keeps the world, extends the heap by at most the cells of the reach graph and
of the first loop, and builds a well formed graph that spells exactly `KnownSpells` of the closure
`Reaches` that `ClosedRep` relates to `a`. -/
theorem known_graph_spec_build (hC : CEnv nodes W w L heap ps) (held : OwnKeysHeld heap a)
    (hrep : ClosedRep W.ctx.request.values.val heap ps cl a) (hok : a.GraphOK)
    (hkind : a.kind = .reaches) (h0 : ∀ e ∈ a.edges, e.2.2 ≠ 0)
    (hlab : ∀ g ∈ a.givens, g.label < nameLimit)
    (hgd : ∀ g ∈ a.givens, g.place.frame.instance.definition = g.definition)
    (hgc : ∀ g ∈ a.givens, ∀ rv, g.supplied = some rv → ∃ k, w.ctx.req k = some rv)
    (hroom : a.nodes + runCharge (edgeRuns a) + 1 + givenBudget allSel w.ctx (TW W w.ctx L.rows) a.givens + rowBudget w.ctx L a + reqParts w.ctx.req + 6 ≤
      Usize.max)
    (hheap : heap.cells.val.length <
      Usize.max) :
    eval.query.graph.known_graph W heap cl ⦃ r =>
      (∃ spelled mid start av ctx kt fallback walked raw,
        KnownBuild nodes W w L heap cl a r.1 r.2.2 spelled mid start av ctx kt fallback walked raw) ∧
      r.2.1 = W ∧ HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧
      r.2.2.cells.val.length ≤ heap.cells.val.length ∧
      (decodeGraph r.1).size ≤ knownSize w.ctx L (TW W w.ctx L.rows) a ∧
      GraphWf r.1 ∧ ∀ k, (decodeGraph r.1).Spells k ↔ KnownSpells w.ctx L a k ⦄ := by
  unfold eval.query.graph.known_graph
  refine spec_bind (graphCall (reach_graph_spec_build hC hrep hok hkind h0 hlab hgd hgc (by omega) (by omega))) ?_
  rintro ⟨spelled, W1, heap1⟩ ⟨reachEq,reachBuild,hW1, hx1, hw1, hc1, hwf, hsp⟩
  dsimp only at hW1 hx1 hw1 hc1 hwf hsp ⊢
  subst W1
  have hC1 := hC.mono hx1 hw1
  have hrep1 := closedRep_mono hx1 hrep
  obtain ⟨b, hb, hrepb, hbn, hk, hke, hp, he⟩ := spec_imp_exists graphBuilder_new_spec
  rw [hb]
  simp only [bind_ok]
  obtain ⟨⟨av, b2⟩, hc, hat, hc2⟩ := spec_imp_exists
    (contexts_spec hw1 hrep1 hok (by omega) hrepb hbn hk hke hp he)
  simp only at hat hc2
  refine QueryWorld.spec_bind_ok hc ?_
  obtain ⟨kt, hkt, hkte, hktw⟩ := QueryWorld.keyTable_new_ok
  refine QueryWorld.spec_bind_ok hkt ?_
  refine spec_bind (graphCall (known_loop0_spec hC1 (held.mono hx1) hrep1 hlab hgd hgc hat
    (N0 := a.nodes + runCharge (edgeRuns a) + 1) (by omega) (by omega)
    (lp_init (knownSel w.ctx a) .Fallback (TW W w.ctx L.rows) hw1 hok h0 hc2 hkte hktw))) ?_
  rintro y ⟨loopEq,heap', b', walked', rfl, hLP, visits⟩
  show (do
    let known3 ← eval.query.graph.known_graph_loop1 heap' spelled W.ctx.program
      W.ctx.annotations W.ctx.tables W.ctx.request.values W.ctx.request.entries
      W.ctx.request.first b' 0#usize
    let kg ← eval.query.graph.GraphBuilder.finish known3
    ok (kg, W, heap')) ⦃ _ ⦄
  have hx' := heapExtends_trans hx1 hLP.hx
  have hcl' := hLP.cells
  obtain ⟨direct, walks, A, E, I, hS, hD, hW⟩ := hLP.st
  rw [List.take_length] at I hS hD hW
  have hreq' : RequestRep heap' W.ctx.request w.ctx.req := gv_requestRep_ext hx' hC.req
  have hfin : ∃ S : Finset Key, ∀ k, w.ctx.req k ≠ none → k ∈ S := by
    obtain ⟨S, hS, -⟩ := hC.set.intake.2.2
    exact ⟨S, hS⟩
  have hkey : ∀ k, w.ctx.req k ≠ none → k ≠ [] ∧ Segment.position 0 ∉ k :=
    fun k hk => req_key_ok ⟨_, hC.set.intake⟩ hk
  have cap : rowParts (emittedPool w.ctx L a) direct ≤ rowBudget w.ctx L a := rowParts_le _
  have budget := givenBudget_mono (gs := a.givens) (sel := knownSel w.ctx a) (sel' := allSel)
    (List.Subset.refl _) (Nat.le_refl _) (fun _ _ _ => rfl) w.ctx (TW W w.ctx L.rows)
  refine spec_bind (graphCall (known_loop1_spec (ctx := W.ctx) hLP.hw hreq' hfin hkey spelled hwf
    (N1 := a.nodes + runCharge (edgeRuns a) + 1 + givenBudget (knownSel w.ctx a) w.ctx (TW W w.ctx L.rows) a.givens + rowParts (emittedPool w.ctx L a) direct) (by omega)
    ⟨Nat.zero_le _, [], [], A, by simpa using I, by simpa using hS, by simp, List.nodup_nil,
      by simp⟩)) ?_
  rintro b3 ⟨entriesEq,-, dq, ks, A3, I3, sizes, hdq, nd, hks⟩
  refine spec_bind (graphCall (finish_spells_size I3.rep)) ?_
  rintro kg ⟨finishEq, size, hwfk, hkg⟩
  rw [spec_ok]
  have supplied := sum_le_reqParts hfin nd (fun k hk => by
    obtain ⟨⟨j, -, e, he, hp⟩, -⟩ := (hks k).mp hk
    exact (entry_iff_req hreq' k).mp ⟨j, e, he, hp⟩)
  refine ⟨⟨spelled,heap1,b,av,b2,kt,b',walked',b3,A3,reachEq,reachBuild,hwf,hb,hc,hkt,loopEq,
    hLP,visits,hreq',entriesEq,I3.rep,I3.ends_le,sizes.mono (by omega),finishEq⟩,?_⟩
  refine ⟨rfl, hx', hLP.hw, by dsimp only; omega, ?_, hwfk, fun k => ?_⟩
  · have := sizes.nodes
    have := sizes.edges
    unfold knownSize
    dsimp only
    omega
  rw [hkg k, parts_spells I3.parts rfl k, exists_mem_append', hD k, hW k, hdq k, hks k]
  have hent : (∃ j < W.ctx.request.entries.val.length, ∃ e,
      W.ctx.request.entries.val[j]? = some e ∧ PathRep heap' e.1.val k) ↔ w.ctx.req k ≠ none := by
    rw [← entry_iff_req hreq' k]
    constructor
    · rintro ⟨j, -, e, h1, h2⟩; exact ⟨j, e, h1, h2⟩
    · rintro ⟨j, e, h1, h2⟩
      exact ⟨j, (List.getElem?_eq_some_iff.mp h1).1, e, h1, h2⟩
  rw [hent, hsp k]
  unfold KnownSpells RowsSpelled
  constructor
  · rintro (h | (⟨g, hg, h⟩ | h) | ⟨g, hg, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨g, hg, Or.inl h⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨g, hg, Or.inr h⟩)
  · rintro (h | ⟨g, hg, h | h⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl ⟨g, hg, h⟩))
    · exact Or.inr (Or.inr ⟨g, hg, h⟩)
    · exact Or.inr (Or.inl (Or.inr h))

theorem known_graph_spec (hC : CEnv nodes W w L heap ps) (held : OwnKeysHeld heap a)
    (hrep : ClosedRep W.ctx.request.values.val heap ps cl a) (hok : a.GraphOK)
    (hkind : a.kind = .reaches) (h0 : ∀ e ∈ a.edges, e.2.2 ≠ 0)
    (hlab : ∀ g ∈ a.givens, g.label < nameLimit)
    (hgd : ∀ g ∈ a.givens, g.place.frame.instance.definition = g.definition)
    (hgc : ∀ g ∈ a.givens, ∀ rv, g.supplied = some rv → ∃ k, w.ctx.req k = some rv)
    (hroom : a.nodes + runCharge (edgeRuns a) + 1 + givenBudget allSel w.ctx (TW W w.ctx L.rows) a.givens + rowBudget w.ctx L a + reqParts w.ctx.req + 6 ≤
      Usize.max)
    (hheap : heap.cells.val.length <
      Usize.max) :
    eval.query.graph.known_graph W heap cl ⦃ r =>
      r.2.1 = W ∧ HeapExtends heap r.2.2 ∧ WfHeap nodes r.2.2 ∧
      r.2.2.cells.val.length ≤ heap.cells.val.length ∧
      (decodeGraph r.1).size ≤ knownSize w.ctx L (TW W w.ctx L.rows) a ∧
      GraphWf r.1 ∧ ∀ k, (decodeGraph r.1).Spells k ↔ KnownSpells w.ctx L a k ⦄ :=
  spec_mono (known_graph_spec_build hC held hrep hok hkind h0 hlab hgd hgc hroom hheap) fun _ h => h.2

end Known

end Lemma.Link.QueryGraphKnown
