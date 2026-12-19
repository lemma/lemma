module

public import Proofs.Query.WorldRep
public import Proofs.Query.RustWays
public import Proofs.Query.RustPlaceTable
public import Proofs.Machine.PlaceRoom

/-! **`World::id`** (`world.rs`): the id of a place in the table of places, the place added at the
end when the table lacks it, after a room check. A world with more places at the end stands for the
same Lean world: what it holds names only places of the table it had. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldId

open Lemma.Ir Lemma.Link.HeapSpec

/-- The places a way reads are places of the table. -/
theorem wayReads_lt {ws : eval.query.ways.Ways} {n : Nat} (hw : WaysWf ws n) {a i : Nat}
    (h : WayReads ws a i) : i < n := by
  induction h with
  | own hk hi =>
    obtain ⟨⟨xs, hxs, hx⟩, -⟩ := hw _ _ hk
    exact hx _ (by rw [← hxs.1]; exact hi)
  | before _ _ _ ih => exact ih

theorem getElem?_places {ps qs : List Place} {i : Nat} (hi : i < ps.length) :
    (ps ++ qs)[i]? = ps[i]? :=
  List.getElem?_append_left hi

/-- A record names the same places in a table with more places. -/
theorem recordRep_places {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps qs : List Place}
    {ws : eval.query.ways.Ways} (hw : WaysWf ws ps.length) {r : eval.query.table.Record}
    {a : ARec} (h : RecordRep nodes heap ps ws r a) : RecordRep nodes heap (ps ++ qs) ws r a := by
  obtain ⟨h1, h2, ⟨fs, hf, hf'⟩, ⟨rs, ys, hrs, hys, hlt, hiff⟩, h5⟩ := h
  refine ⟨h1, h2, ⟨fs, hf, hf'.imp fun _ _ h => QueryWays.pre_get (List.prefix_append _ _) h⟩,
    ⟨rs, ys, hrs, hys, fun i hi => (hlt i hi).trans_le (by simp), fun π => ?_⟩, h5⟩
  rw [hiff π]
  constructor
  · rintro ⟨i, hi, hor⟩
    exact ⟨i, QueryWays.pre_get (List.prefix_append _ _) hi, hor⟩
  · rintro ⟨i, hi, hor⟩
    have hil : i < ps.length := by
      rcases hor with h | ⟨k, -, hk⟩
      · exact hlt i h
      · exact wayReads_lt hw hk
    rw [getElem?_places hil] at hi
    exact ⟨i, hi, hor⟩

/-- A way reads the same places in a table with more places. -/
theorem wayOf_places {ps qs : List Place} {ws : eval.query.ways.Ways} (hw : WaysWf ws ps.length)
    {k : Nat} {S : Place → Prop} (h : WayOf ps ws k S) : WayOf (ps ++ qs) ws k S := by
  refine ⟨h.1, fun ρ => (h.2 ρ).trans ?_⟩
  constructor
  · rintro ⟨i, hi, hr⟩
    exact ⟨i, QueryWays.pre_get (List.prefix_append _ _) hi, hr⟩
  · rintro ⟨i, hi, hr⟩
    rw [getElem?_places (wayReads_lt hw hr)] at hi
    exact ⟨i, hi, hr⟩

/-- A walk names the same places in a table with more places. -/
theorem walkRep_places {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps qs : List Place}
    {ws : eval.query.ways.Ways} (hw : WaysWf ws ps.length) {w : World} {R : Key}
    {wk : eval.query.world.Walk} (h : WalkRep nodes heap ps ws w R wk) :
    WalkRep nodes heap (ps ++ qs) ws w R wk := by
  refine ⟨h.1.imp_right ?_, wayOf_places hw h.2⟩
  rintro ⟨s, I, rs, h1, h2, h3, h4⟩
  exact ⟨s, I, rs, h1, h2, h3, wayOf_places hw h4⟩

/-- The record of no outcome, element and read (`Record::empty`). -/
theorem emptyRec_exists : ∃ e, eval.query.table.Record.empty = ok e ∧
    (∀ nodes heap ps ws, RecordRep nodes heap ps ws e ⟨ARep.empty, [], [], [], false⟩) ∧
    e.ways.items.val = [] ∧ e.reads.items.val = [] := by
  have hn : ∃ e, eval.query.table.Record.empty = ok e ∧ e.ways.items.val = [] ∧
      e.reads.items.val = [] := by
    unfold eval.query.table.Record.empty eval.query.table.Rep.empty eval.query.table.Parts.empty
    obtain ⟨s, hs, hsr⟩ := spec_imp_exists QueryTable.idSet_new_spec
    have := hsr.1
    simp only [List.map_eq_nil_iff] at this
    simp only [hs, bind_ok]
    exact ⟨_, rfl, this, this⟩
  obtain ⟨e, he, h1, h2⟩ := hn
  refine ⟨e, he, fun nodes heap ps ws => ?_, h1, h2⟩
  have h := QueryTable.record_empty_spec nodes heap ps ws
  rwa [he, spec_ok] at h

noncomputable def emptyRec : eval.query.table.Record := Classical.choose emptyRec_exists

theorem emptyRec_eq : eval.query.table.Record.empty = ok emptyRec :=
  (Classical.choose_spec emptyRec_exists).1

theorem emptyRec_rep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (ws : eval.query.ways.Ways) :
    RecordRep nodes heap ps ws emptyRec ⟨ARep.empty, [], [], [], false⟩ :=
  (Classical.choose_spec emptyRec_exists).2.1 nodes heap ps ws

/-- The empty record is what the round before has of a place that it did not compute. -/
theorem emptyRec_prev {nodes : List ir.program.Node} {heap : eval.heap.Heap} {ps : List Place}
    {ws : eval.query.ways.Ways} {w : Late.World} {π : Place} (h : w.cut → ∀ o, ¬ w.out π o)
    (he : w.cut → ∀ t, w.elem π t → ∃ o, w.out π o) : PrevRec nodes heap ps ws w π emptyRec := by
  obtain ⟨-, -, h1, h2⟩ := Classical.choose_spec emptyRec_exists
  refine ⟨_, emptyRec_rep nodes heap ps ws, fun hc => ?_, fun j hj => ?_, ?_⟩
  · exact RecordJoin.lateRep_empty (h hc) (he hc)
  · change j ∈ ((Classical.choose emptyRec_exists).ways.items.val.map (·.val)) at hj
    rw [h1] at hj
    cases hj
  · show QueryTable.recSize (Classical.choose emptyRec_exists) _ + 2 ≤ _
    unfold QueryTable.recSize
    rw [h1, h2]
    simp [ARec.size, ARep.size, ARep.empty, ARep.parts, AParts.size, AParts.empty]
    scalar_tac

/-- The loop of `World::id`: the four vectors of the places padded to the length of the table, not
finished, not waiting, with
no record of the round before and nothing asked. -/
theorem id_loop_spec (pt : eval.query.table.PlaceTable) {N : Nat}
    (hN : pt.places.val.length = N) (v v1 : alloc.vec.Vec Bool)
    (v2 : alloc.vec.Vec eval.query.table.Record)
    (v3 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)) {m : Nat}
    (h0 : v.val.length = m) (h1 : v1.val.length = m) (h2 : v2.val.length = m)
    (h3 : v3.val.length = m) (hm : m ≤ N) :
    eval.query.world.World.id_loop pt v v1 v2 v3 ⦃ r =>
      r.1.val = v.val ++ List.replicate (N - m) false ∧
      r.2.1.val = v1.val ++ List.replicate (N - m) false ∧
      r.2.2.1.val = v2.val ++ List.replicate (N - m) emptyRec ∧
      r.2.2.2.val = v3.val ++ List.replicate (N - m) (alloc.vec.Vec.new eval.outcome.Place) ⦄ := by
  have hNmax : N ≤ Usize.max := by rw [← hN]; exact pt.places.property
  unfold eval.query.world.World.id_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec eval.query.table.Record ×
        alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) => N - q.1.val.length)
    (inv := fun q => ∃ j, m + j ≤ N ∧
      q.1.val = v.val ++ List.replicate j false ∧
      q.2.1.val = v1.val ++ List.replicate j false ∧
      q.2.2.1.val = v2.val ++ List.replicate j emptyRec ∧
      q.2.2.2.val = v3.val ++ List.replicate j (alloc.vec.Vec.new eval.outcome.Place))
  · rintro ⟨a, a1, a2, a3⟩ ⟨j, hj, e0, e1, e2, e3⟩
    dsimp only at e0 e1 e2 e3 ⊢
    unfold eval.query.world.World.id_loop.body
    have hlen : ∀ {α : Type} (x : alloc.vec.Vec α) (y : List α) (z : α),
        x.val = y ++ List.replicate j z → y.length = m → x.val.length = m + j := by
      intro α x y z hx hy
      rw [hx, List.length_append, List.length_replicate, hy]
    have l0 := hlen a v.val false e0 h0
    have l1 := hlen a1 v1.val _ e1 h1
    have l2 := hlen a2 v2.val _ e2 h2
    have l3 := hlen a3 v3.val _ e3 h3
    simp only [eval.query.table.PlaceTable.len, bind_ok]
    by_cases hlt : alloc.vec.Vec.len a < alloc.vec.Vec.len pt.places
    · simp only [hlt, ↓reduceIte]
      have hlt' : m + j < N := by
        have := hlt
        simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val] at this
        simp only [alloc.vec.Vec.length] at this
        omega
      obtain ⟨b0, hb0, hb0v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec a false (by omega))
      obtain ⟨b1, hb1, hb1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec a1 false (by omega))
      obtain ⟨b2, hb2, hb2v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec a2 emptyRec (by omega))
      obtain ⟨b3, hb3, hb3v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec a3
        (alloc.vec.Vec.new eval.outcome.Place) (by omega))
      rw [hb0, bind_ok, hb1, bind_ok, emptyRec_eq, bind_ok, hb2, bind_ok, hb3, bind_ok, spec_ok]
      refine ⟨⟨j + 1, by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hb0v, e0, List.append_assoc, List.replicate_succ']
      · rw [hb1v, e1, List.append_assoc, List.replicate_succ']
      · rw [hb2v, e2, List.append_assoc, List.replicate_succ']
      · rw [hb3v, e3, List.append_assoc, List.replicate_succ']
      · show N - b0.val.length < N - a.val.length
        rw [hb0v, List.length_append]
        simp only [List.length_singleton]
        omega
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hj' : m + j = N := by
        have := hlt
        simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, not_lt] at this
        simp only [alloc.vec.Vec.length] at this
        omega
      have hk : N - m = j := by omega
      rw [hk]
      exact ⟨e0, e1, e2, e3⟩
  · exact ⟨0, by omega, by simp, by simp, by simp, by simp⟩

theorem getElem?_rep_false {xs : List Bool} {k i : Nat} (h : (xs ++ List.replicate k false)[i]? =
    some true) : i < xs.length ∧ xs[i]? = some true := by
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at h
    exact ⟨hi, h⟩
  · rw [List.getElem?_append_right (by omega)] at h
    have := (List.getElem?_eq_some_iff.mp h).2
    simp only [List.getElem_replicate] at this
    cases this

theorem from_err {T : Type} (e : eval.storage.Stop) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame eval.storage.Stop) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- **`World::id`**, also while a computation is under way: the id of a place, added at the end of
the table when the table lacks it, or a stop for the indices. Only the table and the vectors per
place change: the new places are not finished, not waiting, have no record of the
round before and nothing is asked. -/
theorem world_id_core {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldCore nodes c w W heap ps)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ) :
    eval.query.world.World.id W p ⦃ r => ∃ ps' n, ps <+: ps' ∧ ps'.length = ps.length + n ∧
      WorldCore nodes c w r.2 heap ps' ∧
      r.2 = { W with table := r.2.table, finished := r.2.finished, waiting := r.2.waiting,
                     prev := r.2.prev, asked := r.2.asked } ∧
      r.2.finished.val = W.finished.val ++ List.replicate n false ∧
      r.2.waiting.val = W.waiting.val ++ List.replicate n false ∧
      r.2.prev.val = W.prev.val ++ List.replicate n emptyRec ∧
      r.2.asked.val = W.asked.val ++ List.replicate n (alloc.vec.Vec.new eval.outcome.Place) ∧
      W.table.records.val <+: r.2.table.records.val ∧
      match r.1 with
      | .Ok i => ps'[i.val]? = some ρ
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.world.World.id
  refine spec_bind (QueryTable.placeTable_len_spec hW.table) ?_
  intro n hn
  refine spec_bind (Machine.room_spec n) ?_
  intro rr hrr
  cases rr with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact ⟨ps, 0, List.prefix_refl _, by simp, hW, by simp, by simp, by simp, by simp,
      by simp, List.prefix_refl _, hrr.1⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hroom : ps.length ≤ Usize.max / 8 := by rw [← hn]; exact hrr
    have hUm : Usize.max ≥ 2 ^ 31 := by scalar_tac
    have hwe : WfExprs nodes := by rw [← hW.nodesEq]; exact hW.wfCtx.1.1
    have hwf : WfHeap nodes heap := by rw [← hW.nodesEq]; exact hW.wfCtx.2.2.1
    have hlen := hW.table.1.length_eq
    refine spec_bind (QueryTable.placeTable_add_spec hwe hwf hW.table hp (by omega) W.ways) ?_
    rintro ⟨id, pt⟩ ⟨hin, hout⟩
    by_cases hm : ρ ∈ ps
    · obtain ⟨hpt, hid⟩ := hin hm
      dsimp only at hpt hid
      subst hpt
      refine spec_bind (id_loop_spec W.table hlen W.finished W.waiting W.prev W.asked
        hW.finishedLen hW.waitingLen hW.prevLen hW.askedLen le_rfl) ?_
      rintro ⟨f, wt, rl, a⟩ ⟨e0, e1, e2, e3⟩
      simp only [uncurry]
      rw [spec_ok]
      simp only [Nat.sub_self, List.replicate_zero, List.append_nil] at e0 e1 e2 e3
      have ef : f = W.finished := alloc.vec.Vec.ext _ _ e0
      have ewt : wt = W.waiting := alloc.vec.Vec.ext _ _ e1
      have erl : rl = W.prev := alloc.vec.Vec.ext _ _ e2
      have ea : a = W.asked := alloc.vec.Vec.ext _ _ e3
      subst ef ewt erl ea
      exact ⟨ps, 0, List.prefix_refl _, rfl, hW, rfl, by simp, by simp, by simp, by simp,
        List.prefix_refl _, hid⟩
    · obtain ⟨hid, hrep, hpl, r0, hrec, -⟩ := hout hm
      dsimp only at hid hrep hpl hrec
      refine spec_bind (id_loop_spec pt (N := ps.length + 1) (by rw [hpl]; simp [hlen])
        W.finished W.waiting W.prev W.asked (m := ps.length) hW.finishedLen hW.waitingLen
        hW.prevLen hW.askedLen (by omega)) ?_
      rintro ⟨f, wt, rl, a⟩ ⟨e0, e1, e2, e3⟩
      simp only [uncurry]
      rw [spec_ok]
      have hk : ps.length + 1 - ps.length = 1 := by omega
      rw [hk] at e0 e1 e2 e3
      refine ⟨ps ++ [ρ], 1, List.prefix_append _ _, by simp, ?_, rfl, e0, e1, e2, e3,
        by show _ <+: pt.records.val; rw [hrec]; exact List.prefix_append _ _, by simp [hid]⟩
      refine
        { ctx := hW.ctx
          wfCtx := hW.wfCtx
          kind := hW.kind
          small := hW.small
          nodesEq := hW.nodesEq
          table := hrep
          finishedLen := by show f.val.length = _; rw [e0]; simp [hW.finishedLen]
          waitingLen := by show wt.val.length = _; rw [e1]; simp [hW.waitingLen]
          prevLen := by show rl.val.length = _; rw [e2]; simp [hW.prevLen]
          askedLen := by show a.val.length = _; rw [e3]; simp [hW.askedLen]
          ways := QueryWays.WaysWf.mono hW.ways (by simp)
          placesRoom := by simp; omega
          waysRoom := hW.waysRoom
          wayZero := wayOf_places hW.ways hW.wayZero
          records := fun i π r hπ hf hr => ?_
          prev := fun i π r hπ hr => ?_
          prevNone := fun hc π hπ => hW.prevNone hc π fun h => hπ (List.mem_append_left _ h)
          lateElem := hW.lateElem
          later := hW.later.imp fun _ h => ⟨h.1, fun i hi => (h.2 i hi).imp fun _ h =>
            ⟨QueryWays.pre_get (List.prefix_append _ _) h.1, h.2⟩⟩
          asked := fun i v hv q hq => ?_
          paths := hW.paths
          named := hW.named
          walks := fun hk => by
            obtain ⟨wps, hw1, hw2, hw3, hw4⟩ := hW.walks hk
            exact ⟨wps, hw1, hw2, fun k q wk hq hk => (hw3 k q wk hq hk).imp fun _ h =>
              ⟨h.1, walkRep_places hW.ways h.2⟩, hw4⟩
          globals := fun hkind => ⟨(hW.globals hkind).1, fun d l k hk => ?_⟩ }
      · change f.val[i]? = some true at hf
        rw [e0] at hf
        obtain ⟨hil, hf⟩ := getElem?_rep_false hf
        rw [hW.finishedLen] at hil
        rw [getElem?_places hil] at hπ
        change pt.records.val[i]? = some r at hr
        rw [hrec, List.getElem?_append_left (by rw [hW.table.2.2.1]; exact hil)] at hr
        obtain ⟨a0, h1, h2⟩ := hW.records i π r hπ hf hr
        exact ⟨a0, recordRep_places hW.ways h1, h2⟩
      · change rl.val[i]? = some r at hr
        rw [e2] at hr
        by_cases hil : i < ps.length
        · rw [getElem?_places hil] at hπ
          rw [List.getElem?_append_left (by rw [hW.prevLen]; exact hil)] at hr
          obtain ⟨a0, h1, h2⟩ := hW.prev i π r hπ hr
          exact ⟨a0, recordRep_places hW.ways h1, h2⟩
        · rw [List.getElem?_append_right (by rw [hW.prevLen]; omega)] at hr
          have hr' := (List.getElem?_eq_some_iff.mp hr).2
          simp only [List.getElem_replicate] at hr'
          subst hr'
          rw [List.getElem?_append_right (by omega)] at hπ
          have hπ' : π = ρ := by
            have := List.mem_of_getElem? hπ
            simpa using this
          subst hπ'
          exact emptyRec_prev (fun hc => hW.prevNone hc _ hm) (hW.lateElem · _)
      · change a.val[i]? = some v at hv
        rw [e3] at hv
        by_cases hil : i < W.asked.val.length
        · rw [List.getElem?_append_left hil] at hv
          exact (hW.asked i v hv q hq).imp fun _ h => ⟨h.1, h.2.1, fun π hπ => h.2.2 π (by
            rw [getElem?_places (by rw [← hW.askedLen]; exact hil)] at hπ
            exact hπ)⟩
        · rw [List.getElem?_append_right (by omega)] at hv
          have := (List.getElem?_eq_some_iff.mp hv).2
          simp only [List.getElem_replicate] at this
          subst this
          simp [alloc.vec.Vec.new] at hq
      · obtain ⟨s, xs, hs, hxs, hlt, hiff⟩ := (hW.globals hkind).2 d l k hk
        refine ⟨s, xs, hs, hxs, fun i hi => (hlt i hi).trans_le (by simp), fun π => ?_⟩
        rw [← hiff π]
        constructor
        · rintro ⟨i, hi, hπ⟩
          rw [getElem?_places (hlt i hi)] at hπ
          exact ⟨i, hi, hπ⟩
        · rintro ⟨i, hi, hπ⟩
          exact ⟨i, hi, QueryWays.pre_get (List.prefix_append _ _) hπ⟩

/-- **`World::id`** between two calls: the id of a place, added at the end of the table when the
table lacks it, or a stop for the indices; the world keeps its context, kind and ways and stands
for the same Lean world. -/
theorem world_id_proof {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldRep nodes c w W heap ps)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ) :
    eval.query.world.World.id W p ⦃ r => r.2.ctx = W.ctx ∧ r.2.kind = W.kind ∧
      r.2.ways = W.ways ∧ ∃ ps', ps <+: ps' ∧ WorldRep nodes c w r.2 heap ps' ∧
      match r.1 with
      | .Ok i => ps'[i.val]? = some ρ
      | .Err s => s = .Index ⦄ := by
  refine spec_mono (world_id_core hW.toWorldCore hp) ?_
  rintro ⟨r, W'⟩ ⟨ps', n, hpre, -, hW', he, -, hwt, -, hask, -, hr⟩
  dsimp only at hW' he hwt hask hr ⊢
  refine ⟨by rw [he], by rw [he], by rw [he], ps', hpre,
    { hW' with idle := ⟨fun b hb => ?_, by rw [he]; exact hW.idle.2.1, by
      rw [he]; exact hW.idle.2.2.1, fun v hv => ?_⟩ }, hr⟩
  · rw [hwt] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hW.idle.1 b hb
    · exact (List.mem_replicate.mp hb).2
  · rw [hask] at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hW.idle.2.2.2 v hv
    · rw [(List.mem_replicate.mp hv).2]
      simp [alloc.vec.Vec.new]

end Lemma.Link.WorldId
