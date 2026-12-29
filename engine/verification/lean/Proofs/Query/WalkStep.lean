module

public import Proofs.Query.WalkRows

/-! **One step of a walk along a path** (`World::walk_step`): from the walk along a path the walk
along the path with one more part (`WalkRep`). An application and a row after the label of its list
may have an instance, read by one more way (`World::add_way`); a label alone and a position after no
label have none. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists Lemma.Ir.QuerySimGiven Lemma.Link.PathsSpec

variable {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## Walks in a world that grows -/

theorem _root_.Lemma.Link.WayOf.mono {ps ps' : List Place} {ws ws' : eval.query.ways.Ways}
    (hp : ps <+: ps') (hw : WaysWf ws ps.length) (hw' : WaysWf ws' ps'.length)
    (hws : ws.ways.val <+: ws'.ways.val) {k : Nat} {T : Place → Prop} (h : WayOf ps ws k T) :
    WayOf ps' ws' k T := by
  refine ⟨h.1.trans_le hws.length_le, fun σ => (h.2 σ).trans ?_⟩
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, QueryWays.pre_get hp hi, QueryWays.wayReads_prefix hws h⟩
  · rintro ⟨i, hi, hr⟩
    have h0 := QueryWays.wayReads_old hw' hws hr h.1
    exact ⟨i, QueryWays.pre_get_lt hp (WorldId.wayReads_lt hw h0) hi, h0⟩

theorem _root_.Lemma.Link.WayOf.congr {ps : List Place} {ws : eval.query.ways.Ways} {k : Nat}
    {T T' : Place → Prop} (h : WayOf ps ws k T) (he : ∀ σ, T σ ↔ T' σ) : WayOf ps ws k T' :=
  ⟨h.1, fun σ => (he σ).symm.trans (h.2 σ)⟩

/-- What a walk along the key `Q` says with its state `o` (`WalkRep`). -/
def StateRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (ps : List Place)
    (ws : eval.query.ways.Ways) (w : World) (Q : Key) (o : Option (Usize × Usize)) : Prop :=
  (o = none ∧ ∀ I rs, ¬ AInstanceAt w Q I rs) ∨
    ∃ s I rs, o = some s ∧ AInstanceAt w Q I rs ∧ InstanceRep nodes heap s.1.val I ∧
      WayOf ps ws s.2.val (· ∈ rs)

section

variable {W' : eval.query.world.World} {heap' : eval.heap.Heap} {ps' : List Place} {n : Nat}

theorem WayOf.move (hW : WorldCore nodes c (wide c) W heap ps)
    (M : Move nodes c (wide c) id.val W heap ps W' heap' ps' n) {k : Nat} {T : Place → Prop}
    (h : WayOf ps W.ways k T) : WayOf ps' W'.ways k T :=
  h.mono M.step.places hW.ways M.step.core.ways M.step.ways

theorem StateRep.move (hW : WorldCore nodes c (wide c) W heap ps)
    (M : Move nodes c (wide c) id.val W heap ps W' heap' ps' n) {w : World} {Q : Key}
    {o : Option (Usize × Usize)} (h : StateRep nodes heap ps W.ways w Q o) :
    StateRep nodes heap' ps' W'.ways w Q o := by
  refine h.imp_right ?_
  rintro ⟨s, I, rs, h1, h2, h3, h4⟩
  exact ⟨s, I, rs, h1, h2, heapExtends_instance M.step.heap h3, WayOf.move hW M h4⟩

theorem WalkRep.move (hW : WorldCore nodes c (wide c) W heap ps)
    (M : Move nodes c (wide c) id.val W heap ps W' heap' ps' n) {w : World} {Q : Key}
    {wk : eval.query.world.Walk} (h : WalkRep nodes heap ps W.ways w Q wk) :
    WalkRep nodes heap' ps' W'.ways w Q wk :=
  ⟨StateRep.move hW M h.1, WayOf.move hW M h.2⟩

end

/-! ## Ways -/

/-- `World::add_way` keeps the world, with one more way. -/
theorem At.ways (A : At nodes c (wide c) R E id.val π pi W heap ps) {ws : eval.query.ways.Ways}
    (hwf : WaysWf ws ps.length) (hp : W.ways.ways.val <+: ws.ways.val)
    (hroom : ws.ways.val.length ≤ heapRoom + 1) :
    Move nodes c (wide c) id.val W heap ps { W with ways := ws } heap ps 0 ∧
      At nodes c (wide c) R E id.val π pi { W with ways := ws } heap ps := by
  have K := A.known.core
  have hway : ∀ {k : Nat} {T : Place → Prop}, WayOf ps W.ways k T → WayOf ps ws k T :=
    fun h => h.mono (List.prefix_refl _) K.ways hwf hp
  have hC : WorldCore nodes c (wide c) { W with ways := ws } heap ps := by
    refine { K with
      ways := hwf
      waysRoom := hroom
      wayZero := hway K.wayZero
      records := fun i ρ r h1 h2 h3 => ?_
      prev := fun i ρ r h1 h2 => ?_
      walks := fun hk => ?_ }
    · obtain ⟨full, resolved, a, h4, h5, h6, h7⟩ := K.records i ρ r h1 h2 h3
      exact ⟨full, resolved, a, recordRep_ways hwf hp h6 h4, h5, fun j hj => (h6 j hj).trans_le hp.length_le, h7⟩
    · obtain ⟨a, h4, h5, h6, h7⟩ := K.prev i ρ r h1 h2
      exact ⟨a, recordRep_ways hwf hp h6 h4, h5, fun j hj => (h6 j hj).trans_le hp.length_le, h7⟩
    · obtain ⟨wps, h1, h2, h3, h4⟩ := K.walks hk
      refine ⟨wps, h1, h2, fun k p wk hk hwk => ?_, h4⟩
      obtain ⟨Q, hQ, hs, hl⟩ := h3 k p wk hk hwk
      refine ⟨Q, hQ, hs.imp_right ?_, hway hl⟩
      rintro ⟨s, I, rs, h1, h2, h3, h4⟩
      exact ⟨s, I, rs, h1, h2, h3, hway h4⟩
  have M : Move nodes c (wide c) id.val W heap ps { W with ways := ws } heap ps 0 :=
    ⟨⟨heapExtends_refl _, A.known.wf, rfl, rfl, List.prefix_refl _, rfl, hp, rfl, rfl, rfl, by simp,
      by simp, List.prefix_refl _, hC⟩, by simp, fun _ _ => rfl, fun _ _ _ h => Or.inl h,
      fun _ h => Or.inl h, fun _ v h => ⟨v, h, Nat.le_refl _⟩⟩
  exact ⟨M, A.next M (A.known.move M A.known.wanted fun _ h => Or.inl h)⟩

/-- A set of no ways. -/
theorem WaysOf.empty {ws : eval.query.ways.Ways} {s : eval.query.table.IdSet} (h : IdSetRep s []) :
    WaysOf ps ws s fun _ => False := ⟨[], h, by simp, by simp⟩

theorem WaysOf.congr {ws : eval.query.ways.Ways} {s : eval.query.table.IdSet}
    {T T' : Place → Prop} (h : WaysOf ps ws s T) (he : ∀ σ, T σ ↔ T' σ) : WaysOf ps ws s T' := by
  obtain ⟨ys, h1, h2, h3⟩ := h
  exact ⟨ys, h1, h2, fun σ => (he σ).symm.trans (h3 σ)⟩

/-- A way added to a set of ways. -/
theorem WaysOf.insert {ws : eval.query.ways.Ways} (hroom : ws.ways.val.length ≤ heapRoom + 1)
    {s : eval.query.table.IdSet} {T T' : Place → Prop} (h : WaysOf ps ws s T) {k : Usize}
    (hk : WayOf ps ws k.val T') :
    eval.query.table.IdSet.insert s k ⦃ r => WaysOf ps ws r.2 fun σ => T σ ∨ T' σ ⦄ := by
  obtain ⟨xs, hs, hl, hS⟩ := h
  have hbig := usize_big
  have hxl := nodup_lt_length hs.2.1 hl
  refine spec_mono (idSet_insert_spec hs k (by omega)) ?_
  rintro ⟨b, s'⟩ ⟨-, h'⟩
  dsimp only at h' ⊢
  have hmem : ∀ x, x ∈ (if k.val ∈ xs then xs else xs ++ [k.val]) ↔ x ∈ xs ∨ x = k.val := by
    intro x
    split
    · rename_i h
      exact ⟨Or.inl, fun hx => hx.elim _root_.id fun e => e ▸ h⟩
    · simp
  refine ⟨_, h', fun x hx => ?_, fun σ => ?_⟩
  · rcases (hmem x).mp hx with hx | rfl
    · exact hl x hx
    · exact hk.1
  · show T σ ∨ T' σ ↔ _
    rw [hS σ, hk.2 σ]
    constructor
    · rintro (⟨i, hi, j, hj, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨i, hi, j, (hmem j).mpr (Or.inl hj), h⟩
      · exact ⟨i, hi, _, (hmem _).mpr (Or.inr rfl), h⟩
    · rintro ⟨i, hi, j, hj, h⟩
      rcases (hmem j).mp hj with hj | rfl
      · exact Or.inl ⟨i, hi, j, hj, h⟩
      · exact Or.inr ⟨i, hi, h⟩

/-- **`World::add_way`**: the way that reads the places `own` and those of the ways `before`. -/
theorem add_way_spec (A : At nodes c (wide c) R E id.val π pi W heap ps)
    {own before : eval.query.table.IdSet} {T T' : Place → Prop} (ho : PlacesOf ps own T)
    (hb : WaysOf ps W.ways before T') :
    eval.query.world.World.add_way (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _)
        W own before () ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 heap fun k ps' => SameWalks W r.2.1 ∧
        WayOf ps' r.2.1.ways k.val fun σ => T σ ∨ T' σ ⦄ := by
  have hbig := usize_big
  unfold eval.query.world.World.add_way
  simp only [eval.query.ways.Ways.count, bind_ok]
  refine spec_bind (table_room_spec _) ?_
  intro r hr
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    subst hr
    rfl
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hlen : W.ways.ways.val.length ≤ heapRoom := by simpa using hr
  obtain ⟨xs, hxs, hxl, hT⟩ := ho
  obtain ⟨ys, hys, hyl, hT'⟩ := hb
  simp only [QueryWays.try_add_direct,Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated]
  refine spec_bind (QueryWays.ways_add_spec A.known.core.ways hxs hys hxl hyl (by omega)) ?_
  rintro ⟨k, ws⟩ ⟨hk, hws, hwf, hreads⟩
  dsimp only at hk hws hwf hreads
  simp only [spec_ok]
  obtain ⟨M, A1⟩ := A.ways (ws := ws) hwf (by rw [hws]; exact List.prefix_append _ _)
    (by rw [hws]; simp; omega)
  refine ⟨ps, 0, M, A1.known, ⟨rfl, rfl⟩, by rw [hws, hk]; simp, fun σ => ?_⟩
  simp only [hreads]
  rw [hT σ, hT' σ]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, h, Or.inl hi⟩
    · exact ⟨i, hi, Or.inr h⟩
  · rintro ⟨i, hi, h | h⟩
    · exact Or.inl ⟨i, h, hi⟩
    · exact Or.inr ⟨i, hi, h⟩

/-! ## The state after a step -/

/-- **`World::state_of`**: the instance that a step meets, with its way. The entries `C` of the step
are the instances at the key `Q`, each by the route `rs` and the place that the step reads. -/
theorem state_of_spec (A : At nodes c (wide c) R E id.val π pi W heap ps) {way : Usize} {Q : Key}
    {rs : List Place} (hway : WayOf ps W.ways way.val (· ∈ rs)) {C : Instance → Place → Prop}
    {out : alloc.vec.Vec eval.query.world.Reached}
    (hk : Kids nodes heap ps (fun _ => False) C out.val)
    (h1 : ∀ J ρ, C J ρ → AInstanceAt (c.widening c.ann) Q J (rs ++ [ρ]))
    (h2 : ∀ J rs', AInstanceAt (c.widening c.ann) Q J rs' → ∃ ρ, C J ρ) :
    eval.query.world.World.state_of QueryTable.directIds
        (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _) W way (alloc.vec.Vec.deref out) () ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 heap fun o ps' => SameWalks W r.2.1 ∧
        StateRep nodes heap ps' r.2.1.ways (c.widening c.ann) Q o ⦄ := by
  have K := A.known.core
  unfold eval.query.world.World.state_of
  have hdv : (alloc.vec.Vec.deref out).val = out.val := by simp [alloc.vec.Vec.deref]
  rcases hout : out.val with _ | ⟨x, xs⟩
  · have he : core.slice.Slice.is_empty (alloc.vec.Vec.deref out) = ok true := by
      simp [core.slice.Slice.is_empty, hdv, hout]
    simp only [he, bind_ok, ↓reduceIte, spec_ok]
    refine A.ok ⟨.refl W, Or.inl ⟨rfl, fun J rs' h => ?_⟩⟩
    obtain ⟨ρ, hC⟩ := h2 J rs' h
    obtain ⟨x, hx, -⟩ := hk.2 J ρ hC
    rw [hout] at hx
    cases hx
  · have he : core.slice.Slice.is_empty (alloc.vec.Vec.deref out) = ok false := by
      simp [core.slice.Slice.is_empty, hdv, hout]
    simp only [he, bind_ok, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨J, ρ, hC, hJ, hreads⟩ := hk.1 x (by rw [hout]; exact List.mem_cons_self)
    simp only [direct_new_ids,direct_insert_id,WorldStorage.try_copy_eq,Std.bind_assoc,
      uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
    refine spec_bind idSet_new_spec ?_
    intro s0 hs0
    refine spec_bind ((WaysOf.empty hs0).insert K.waysRoom hway) ?_
    rintro ⟨_, before⟩ hb
    dsimp only at hb
    have hix : Slice.index_usize (alloc.vec.Vec.deref out) 0#usize = ok x := by
      simp [Slice.index_usize, hdv, hout]
    rw [hix, bind_ok]
    refine spec_bind (hreads.copy K.placesRoom) ?_
    intro own hown
    refine spec_bind (add_way_spec A hown hb) ?_
    rintro ⟨r, W1, ⟨⟩⟩ hr
    simp only [uncurry]
    cases r with
    | Err h =>
      simp only [bind_ok, from_halt, spec_ok]
      exact hr.err
    | Ok k =>
      simp only [bind_ok, spec_ok]
      obtain ⟨ps', n, M, K', hsame, hk'⟩ := hr
      refine ⟨ps', n, M, K', hsame, Or.inr ⟨_, J, rs ++ [ρ], rfl, h1 J ρ hC, hJ, hk'.congr fun σ => ?_⟩⟩
      simp only [List.mem_append, List.mem_singleton]
      tauto

end Lemma.Link.WorldEnsure
