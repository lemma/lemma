module
public import Proofs.Query.WaySize
public import Proofs.Query.DirectWorld
public import Proofs.Query.DirectRecords

public import Proofs.Query.SizeSpare
public import Proofs.Bounds.Retry

/-! The sizes of the rounds that compute the records of a place and of those that it needs
(`World::ensure`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Ir.Record
open Lemma.Ir.RecordJoin

variable {C : Caps} {ctx : eval.context.Ctx} {w : Late.World} {w₀ : World} {S : Start}
  {P I N W L K : Nat} {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize}
  {π : Place} {pi : eval.outcome.Place} {wd : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

theorem eval_query_world_World_compare {wd : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx wd h) (id : Usize) (r : eval.query.table.Record) :
    Post (eval.query.world.World.compare Lemma_irEvalQueryWorldRoundBuffer wd h id r ()) fun x => Adds C ctx wd h 1 x.1 x.2.1 h := by
  unfold eval.query.world.World.compare
  simp only [try_places_eq,try_insert_all_eq,WorldStorage.try_copy_eq,WorldStorage.try_rule_eq,Lemma_irEvalQueryWorldRecordBuffer.schedule,
    Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

/-- The elements of a record are those of made places. -/
def ElemsOk (nodes : List ir.program.Node) (w₀ : World) (A : Annotations) (S : Start)
    (heap : eval.heap.Heap) (r : eval.query.table.Record) : Prop :=
  ∀ i ∈ r.elems.items.val, ∃ t, ThunkRep nodes heap i.val t ∧ Element w₀ A S t

/-- What holds of the records of the finished places, and of those of the round before. -/
def RecsIn (Q : eval.query.table.Record → Prop) (wd : eval.query.world.World) : Prop :=
  wd.finished.val.length ≤ wd.table.records.val.length ∧
  (∀ (i : Nat) (r : eval.query.table.Record), wd.finished.val[i]? = some true →
    wd.table.records.val[i]? = some r → Q r) ∧ ∀ r ∈ wd.prev.val, Q r

/-- The elements of the records of the finished places, and of those of the round before, are those of made
places. -/
abbrev ElemsIn (nodes : List ir.program.Node) (w₀ : World) (A : Annotations) (S : Start)
    (wd : eval.query.world.World) (heap : eval.heap.Heap) : Prop :=
  RecsIn (ElemsOk nodes w₀ A S heap) wd

theorem elemsOk_empty {A : Annotations} (r : eval.query.table.Record) (h : r.elems.items.val = []) :
    ElemsOk nodes w₀ A S heap r := fun i hi => by rw [h] at hi; cases hi

theorem record_empty_elems :
    Post eval.query.table.Record.empty fun r => r.elems.items.val = [] := by
  rw [Lemma.Link.QueryTable.empty_record]
  size_walk
  simp_all

theorem add_recs (t : eval.query.table.PlaceTable) (p : eval.outcome.Place) :
    Post (eval.query.table.PlaceTable.add t p) fun r => r.2 = t ∨
      ∃ x, x.elems.items.val = [] ∧ r.2.records.val = t.records.val ++ [x] ∧
        r.2.places.val = t.places.val ++ [p] := by
  rw [Lemma.Link.QueryTable.places_add]
  refine post_bind (post_true _) fun o _ => ?_
  cases o with
  | some id => exact post_ok.mpr (.inl rfl)
  | none =>
    dsimp only
    refine post_bind (post_true _) fun _ _ => post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun u hu => ?_
    refine post_bind record_empty_elems fun x hx => ?_
    exact post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun v hv => post_ok.mpr (.inr ⟨x, hx, hv, hu⟩)

theorem pad_recs {Q : eval.query.table.Record → Prop} (hQ : ∀ r, r.elems.items.val = [] → Q r)
    (t : eval.query.table.PlaceTable) (f v1 : alloc.vec.Vec Bool)
    (v2 : alloc.vec.Vec eval.query.table.Record)
    (v3 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)) (hr : ∀ r ∈ v2.val, Q r)
    (hl : f.val.length ≤ t.places.val.length) :
    Post (Lemma.Link.WorldStorage.pad t f v1 v2 v3) fun r =>
      (∀ x ∈ r.2.2.1.val, Q x) ∧ r.1.val.length ≤ t.places.val.length ∧
        ∀ i : Nat, r.1.val[i]? = some true → f.val[i]? = some true := by
  unfold Lemma.Link.WorldStorage.pad
  refine post_bind (eval_query_table_PlaceTable_len t) fun i1 hi1 => ?_
  split
  · rename_i hlt
    refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun v4 h4 => post_bind (post_true _) fun v5 _ =>
      post_bind record_empty_elems fun x hx => post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun v6 h6 =>
      post_bind (post_true _) fun v7 _ => post_ok.mpr ⟨fun r hr' => ?_, ?_, fun i hi => ?_⟩
    · dsimp only at hr'
      rw [h6] at hr'
      rcases List.mem_append.mp hr' with h | h
      · exact hr r h
      · cases List.mem_singleton.mp h; exact hQ _ hx
    · dsimp only
      rw [h4, List.length_append, List.length_singleton]
      have : f.val.length < i1.val := by simpa using hlt
      omega
    · dsimp only at hi
      rw [h4] at hi
      exact (WorldId.getElem?_rep_false (k := 1) hi).2
  · exact post_ok.mpr ⟨hr, hl, fun _ h => h⟩

/-- A table with a record for each place, and what holds of the records (`RecsIn`). -/
def TableIn (Q : eval.query.table.Record → Prop) (wd : eval.query.world.World) : Prop :=
  wd.table.places.val.length = wd.table.records.val.length ∧ RecsIn Q wd

theorem id_recs {Q : eval.query.table.Record → Prop} (hQ : ∀ r, r.elems.items.val = [] → Q r)
    (h : TableIn Q wd) (p : eval.outcome.Place) :
    Post (eval.query.world.World.id wd p) fun r => TableIn Q r.2 := by
  obtain ⟨hl, h1, h2, h3⟩ := h
  rw [Lemma.Link.WorldStorage.id_eq]
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun r0 _ => ?_
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨hl, h1, h2, h3⟩)
  refine post_bind (add_recs wd.table p) ?_
  rintro ⟨id, pt⟩ hpt
  dsimp only at hpt ⊢
  have hle : wd.finished.val.length ≤ pt.places.val.length := by
    rcases hpt with rfl | ⟨x, -, -, h⟩
    · omega
    · rw [h, List.length_append]; omega
  refine post_bind (pad_recs hQ pt wd.finished wd.waiting wd.prev wd.asked h3 hle) ?_
  rintro ⟨v, v1, v2, v3⟩ ⟨g1, g2, g3⟩
  dsimp only at g1 g2 g3 ⊢
  refine post_ok.mpr ?_
  have hl' : pt.places.val.length = pt.records.val.length := by
    rcases hpt with rfl | ⟨x, -, e1, e2⟩
    · exact hl
    · rw [e1, e2, List.length_append, List.length_append, hl]; rfl
  refine ⟨hl', g2.trans_eq hl', fun i r hi hr => ?_, g1⟩
  have hi := g3 i hi
  refine h2 i r hi ?_
  rcases hpt with rfl | ⟨x, -, e1, -⟩
  · exact hr
  · dsimp only at hr
    rwa [e1, List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hi).1.trans_le h1)] at hr

theorem push_need_recs {Q : eval.query.table.Record → Prop} (hQ : ∀ r, r.elems.items.val = [] → Q r)
    (h : TableIn Q wd) (p : eval.outcome.Place) :
    Post (eval.query.world.World.push_need Lemma_irEvalQueryWorldRoundBuffer wd p ()) fun r => TableIn Q r.2.1 := by
  unfold eval.query.world.World.push_need
  rw [WorldStorage.try_id_eq,Std.bind_assoc]
  refine post_bind (id_recs hQ h p) ?_
  rintro ⟨r, W1⟩ h1
  dsimp only at h1 ⊢
  simp only [uncurry,bind_ok]
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr h1)
  refine post_bind (post_true _) fun b _ => ?_
  split
  · exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => post_bind (post_true _)
      fun _ _ => post_fail
  · refine post_bind (eval_query_ways_NeedStack_try_push _ _) ?_
    rintro ⟨r,ns,⟨⟩⟩ hr
    change r = _ at hr
    subst r
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    exact post_ok.mpr h1

theorem push_needs_recs {Q : eval.query.table.Record → Prop} (hQ : ∀ r, r.elems.items.val = [] → Q r)
    (h : TableIn Q wd) (p : eval.outcome.Place) :
    Post (eval.query.world.World.push_needs Lemma_irEvalQueryWorldRoundBuffer wd p ()) fun r => TableIn Q r.2.1 := by
  unfold eval.query.world.World.push_needs
  simp only [Lemma_irPlanTypingSlot.store,Lemma_irEvalQueryWorldRunBuffer.extend_places,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun all _ => ?_
  unfold eval.query.world.World.push_needs_loop
  refine post_loop (fun x => TableIn Q x.1) h ?_
  rintro ⟨W1, ⟨⟩, k⟩ h1
  unfold eval.query.world.World.push_needs_loop.body
  dsimp only at h1 ⊢
  split
  · refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun q _ => ?_
    refine post_bind (push_need_recs hQ h1 q) ?_
    rintro ⟨r, W2, ⟨⟩⟩ h2
    dsimp only at h2 ⊢
    refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
    · exact post_ok.mpr h2
    · exact post_residual (post_ok.mpr h2)
  · exact post_ok.mpr h1

theorem eval_query_world_World_push_need {h : eval.heap.Heap} (hw : Held C ctx wd h)
    (p : eval.outcome.Place) : Post (eval.query.world.World.push_need Lemma_irEvalQueryWorldRoundBuffer wd p ()) fun r =>
      OnErr r.1 (Full (held wd h + 1)) ∧ Fit C ctx wd h 1 r.2.1 h := by
  unfold eval.query.world.World.push_need
  rw [WorldStorage.try_id_eq,Std.bind_assoc]
  world_auto

theorem eval_query_world_World_push_needs {h : eval.heap.Heap} (hw : Held C ctx wd h)
    (p : eval.outcome.Place) : Post (eval.query.world.World.push_needs Lemma_irEvalQueryWorldRoundBuffer wd p ()) fun r =>
      OnErr r.1 (Full (held wd h + (wd.wanted.val.length + 1))) ∧
        Fit C ctx wd h (wd.wanted.val.length + 1) r.2.1 h := by
  unfold eval.query.world.World.push_needs
  simp only [Lemma_irPlanTypingSlot.store,Lemma_irEvalQueryWorldRunBuffer.extend_places,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun v0 h0 => ?_
  refine post_bind (Aeneas_Std_alloc_vec_Vec_extend_from_slice _ _) fun all hall => ?_
  have hlen : all.val.length = wd.wanted.val.length + 1 := by
    rw [hall, h0, Lemma.Proofs.deref_val]; simp; omega
  rw [← hlen]
  unfold eval.query.world.World.push_needs_loop
  refine post_loop (fun x => x.2.2.val ≤ all.val.length ∧
    Fit C ctx wd h (all.val.length - x.2.2.val) x.1 h) ⟨by simp, ?_⟩ ?_
  · exact ⟨hw.carry rfl rfl rfl rfl List.prefix_rfl, List.prefix_rfl, Nat.le_add_right _ _, Nat.le_refl _, rfl⟩
  rintro ⟨W1, ⟨⟩, k⟩ ⟨hk, f1⟩
  unfold eval.query.world.World.push_needs_loop.body
  dsimp only at hk f1 ⊢
  split
  · rename_i hk0
    have hk0 : 0 < k.val := by simpa using hk0
    refine post_bind (HSub_hSub _ _) fun k1 hk1 => post_bind (post_true _) fun q _ => ?_
    have hk1 : k1.val + 1 = k.val := by simpa using hk1
    refine post_bind (eval_query_world_World_push_need f1.caps q) ?_
    rintro ⟨r, W2, ⟨⟩⟩ ⟨e2, f2⟩
    dsimp only at e2 f2 ⊢
    have y1 := f1.size
    refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
    · exact post_ok.mpr ⟨by dsimp only; omega, (f1.trans f2).mono (by dsimp only; omega)⟩
    · exact post_residual (post_ok.mpr ⟨OnErr.mono e2 fun h => h.mono (by omega),
        (f1.trans f2).mono (by omega)⟩)
  · exact post_ok.mpr ⟨trivial, f1.mono (by omega)⟩

theorem ElemsOk.mono {A : Annotations} {heap' : eval.heap.Heap} {r : eval.query.table.Record}
    (h : ElemsOk nodes w₀ A S heap r) (he : HeapExtends heap heap') : ElemsOk nodes w₀ A S heap' r :=
  fun i hi => (h i hi).imp fun _ h => ⟨heapExtends_thunk he h.1, h.2⟩

/-- The elements of a record of the Rust are those of the record it stands for. -/
theorem elems_ok {A : Annotations} {ws : eval.query.ways.Ways} {r : eval.query.table.Record} {a : ARec}
    (h : RecordRep nodes heap ps ws r a) (he : ∀ t ∈ a.elems, Element w₀ A S t) :
    ElemsOk nodes w₀ A S heap r := by
  obtain ⟨-, ⟨ts, h1, h2⟩, -⟩ := h
  intro i hi
  obtain ⟨t, ht, hr⟩ := QuerySearch.forall₂_mem_left h2 (a := i.val)
    (by rw [← h1.1]; exact List.mem_map_of_mem hi)
  exact ⟨t, hr, he t ht⟩

theorem ElemsOk.all {A : Annotations} {ws : eval.query.ways.Ways} {r : eval.query.table.Record}
    {a : ARec} (h : ElemsOk nodes w₀ A S heap r) (hr : RecordRep nodes heap ps ws r a) :
    ∀ t ∈ a.elems, Element w₀ A S t := by
  obtain ⟨-, ⟨ts, h1, h2⟩, -⟩ := hr
  intro t ht
  obtain ⟨k, hk⟩ := List.getElem?_of_mem ht
  obtain ⟨i, hi, hr⟩ := Lemma.Link.forall₂_getElem?' h2 hk
  have hi := List.mem_of_getElem? hi
  rw [← h1.1] at hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  obtain ⟨t', ht', he⟩ := h j hj
  cases Lists.thunkFun hr _ ht'
  exact he

theorem ElemsIn.move {A : Annotations} {wd' : eval.query.world.World} {heap' : eval.heap.Heap}
    {ps' : List Place} {j n : Nat} (h : ElemsIn nodes w₀ A S wd heap)
    (M : Move nodes c w j wd heap ps wd' heap' ps' n) : ElemsIn nodes w₀ A S wd' heap' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [M.step.core.finishedLen, M.step.core.table.2.2.1]
  · intro i r hf hr
    rw [M.finished] at hf
    have hf := (WorldId.getElem?_rep_false hf).2
    rw [M.records i hf] at hr
    exact (h.2.1 i r hf hr).mono M.step.heap
  · intro r hr
    rw [M.step.prev] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (h.2.2 r hr).mono M.step.heap
    · cases List.eq_of_mem_replicate hr
      obtain ⟨ps0, ws0, -⟩ : ∃ (_ : List Place) (_ : eval.query.ways.Ways), True := ⟨[], wd.ways, trivial⟩
      exact elems_ok (WorldId.emptyRec_rep nodes heap' ps0 ws0) (by simp)

/-- The record that `World::compute` gives is below the caps, and its elements are those of made places. -/
theorem sourced_caps (F : FamWorld w c.ann) (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) (K0 : Known nodes c w R E id.val wd heap ps)
    (hRn : ∀ π, R π = noRec ∨ ∃ (i : Nat) (r : eval.query.table.Record), ps[i]? = some π ∧
      wd.finished.val[i]? = some true ∧ wd.table.records.val[i]? = some r)
    (hE : ElemsIn nodes w₀ c.ann S wd heap) (hm : Late.MadeP w c.ann S π)
    {heap' : eval.heap.Heap} {ps' : List Place} {ws : eval.query.ways.Ways} (hwf : WfHeap nodes heap')
    {r : eval.query.table.Record} (hr : SourcedRec nodes heap' ps' ws w R E π r) :
    RecCap C heap'.cells.val r ∧ ElemsOk nodes w₀ c.ann S heap' r := by
  obtain ⟨a, ⟨h1, h2, -, -⟩, h3⟩ := hr
  have he := elements_of_sourced F hs hm h2 (R := R) (E := E) (fun ρ t ht => ?_) (fun hc ρ t ht => ?_) h3
  · refine ⟨⟨?_, ?_⟩, elems_ok h1 he⟩
    · unfold RepCap
      rw [hC.lists, ← hC.len, ← hC.insts]
      exact rep_caps F hs B hwf hm h2 h1.1
    · obtain ⟨-, ⟨ts, h4, h5⟩, -⟩ := h1
      exact (elems_le hs B hwf hm h2 h4 h5 he).trans hC.elems
  · rcases hRn ρ with h | ⟨i, r, h4, h5, h6⟩
    · rw [h] at ht; cases ht
    · obtain ⟨full,res,rep⟩ := K0.recs i ρ r h4 h5 h6
      have valid : ElemsOk nodes w₀ c.ann S heap full := by
        rcases res with ⟨_,rfl⟩ | ⟨_,_,j,p,_,done,get,_,_,rfl⟩
        · exact hE.2.1 i _ h5 h6
        · exact hE.2.1 j.val p done get
      exact valid.all rep.1 t ht
  · by_cases h : ρ ∈ ps
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem h
      have hil : i < wd.prev.val.length := by
        rw [K0.core.prevLen]; exact (List.getElem?_eq_some_iff.mp hi).1
      exact (hE.2.2 _ (List.getElem_mem hil)).all (K0.prev hc i ρ _ hi (List.getElem?_eq_getElem hil)).1 t ht
    · rw [K0.fresh hc ρ h] at ht; cases ht

theorem flags_filter : ∀ (ps : List Place) (b : List Bool), b.length ≤ ps.length →
    (((ps.zip b).filter (·.2)).map (·.1)).length = b.count true
  | _, [], _ => by simp
  | [], _ :: _, h => by simp at h
  | π :: ps, x :: b, h => by
    have ih := flags_filter ps b (by simpa using h)
    cases x <;> simp_all

/-- At most as many places of a table have a flag as there are places that may have it. -/
theorem flags_le (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hn : ps.Nodup)
    {b : List Bool} (hl : b.length ≤ ps.length)
    (h : ∀ (i : Nat) (ρ : Place), ps[i]? = some ρ → b[i]? = some true → Late.MadeP w c.ann S ρ) :
    b.count true ≤ P := by
  rw [← flags_filter ps b hl]
  refine made_length hs B (hn.sublist ?_) fun ρ hρ => ?_
  · refine (List.Sublist.map _ List.filter_sublist).trans ?_
    have : (ps.zip b).map (·.1) <+: ps := by
      rw [List.map_zip_eq_zipWith]
      clear hn h
      induction ps generalizing b with
      | nil => simp
      | cons π ps ih =>
        cases b with
        | nil => simp
        | cons x b => simpa using ih (by simpa using hl)
    exact this.sublist
  · obtain ⟨⟨σ, x⟩, hx, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨hx, hb⟩ := List.mem_filter.mp hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
    dsimp only at hb h1 h2 ⊢
    subst hb
    exact h i σ h1 h2

/-- One more place is finished. -/
theorem MadeAll.room (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (hM : MadeAll w c.ann S wd ps) (hW : WorldCore nodes c w wd heap ps) {i : Nat} (hπ : ps[i]? = some π)
    (hm : Late.MadeP w c.ann S π) (hf : wd.finished.val[i]? = some false) :
    wd.finished.val.count true + 1 ≤ P := by
  rw [← count_set_true hf]
  have hl := hW.finishedLen
  refine flags_le hs B hW.table.2.1 (by rw [List.length_set]; omega) fun j ρ hj hb => ?_
  by_cases h : i = j
  · subst h
    cases hπ.symm.trans hj
    exact hm
  · rw [List.getElem?_set_ne h] at hb
    exact hM j ρ hj hb

/-- What `World::advance` adds, beside `metLen` for each path met and `runLen` for each place asked for. -/
def advanceLen (C : Caps) (e q t P N W K : Nat) : Nat := computeLen C e q t P N W K + 1

/-- **`World::advance`** of a made place that is not finished. -/
theorem advance_size_priced (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (hW : WorldCore nodes c w wd heap ps) (hwf : WfHeap nodes heap) (hwanted : wd.wanted.val = [])
    (hπ : ps[id.val]? = some π) (hm : Late.MadeP w c.ann S π) (hfin : wd.finished.val[id.val]? = some false)
    (hasked : ∀ v : alloc.vec.Vec eval.outcome.Place, wd.asked.val[id.val]? = some v →
      v.val.Nodup ∧ ∀ p ∈ v.val, Finished nodes wd heap ps p)
    (hM : MadeAll w c.ann S wd ps) (hE : ElemsIn nodes w₀ c.ann S wd heap) (hw : Held C ctx wd heap)
    (price : { n : Nat // runLen { C with insts := askedInstances w₀ c.ann S π } e P N ≤ n }) :
    Post (eval.query.world.World.advance Lemma_irEvalQueryWorldRoundBuffer wd heap id ()) fun r =>
      ∃ g d, g ≤ P - wd.met.entries.val.length ∧ askedAt wd id.val + d ≤ (w₀.asked c.ann S π).ncard ∧
        Adds C ctx wd heap (advanceLen C e c.requestPaths t P N W K + g * metLen W K + d * price.val)
          r.1 r.2.1 r.2.2.1 ∧
        wd.met.entries.val.length + g ≤ r.2.1.met.entries.val.length ∧
        ((∀ s, r.1 ≠ .Err (.Stop s)) → ElemsIn nodes w₀ c.ann S r.2.1 r.2.2.1 ∧
          (∀ q, r.1 = .Err (.Need q) → (q :: r.2.1.wanted.val).Nodup) ∧ Gains d id.val wd r.2.1) := by
  obtain ⟨R, E, K0, hRn⟩ := exists_known_none hW hwf hwanted hasked
  unfold eval.query.world.World.advance advanceLen
  rw [HeapSpec.vec_index_ok hfin, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcount := hM.room hs B hW hπ hm hfin
  have hg := hm.1
  -- what a move keeps
  have gains : ∀ {n d : Nat} {ps1 : List Place} {W1 : eval.query.world.World} {heap1 : eval.heap.Heap},
      Move nodes c w id.val wd heap ps W1 heap1 ps1 n → askedAt wd id.val + d ≤ askedAt W1 id.val →
      Gains d id.val wd W1 := fun M h => ⟨fun _ => .inr (Move.askedAt M), fun i hi => by
        rw [M.finished, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi, .inr h⟩
  rw [WorldStorage.try_compute_eq,Std.bind_assoc]
  refine post_bind (post_and (post_spec (compute_known hS hrep hδ K0 hπ hg))
    (compute_size_priced hS hrep hδ hs B hC he ht K0 hπ hm hM hw price)) ?_
  rintro ⟨r, W1, heap1⟩ ⟨hr, g, d, hg0, hd0, ⟨e1, z1⟩, m1, a1⟩
  set G := g * metLen W K with hG
  set J := d * price.val with hJ
  -- what is left of an error
  have err : ∀ {n k : Nat} {ps1 : List Place} {h : eval.query.table.Halt} {W1 W2 : eval.query.world.World}
      {heap1 heap2 : eval.heap.Heap} {Q : Unit → List Place → Prop},
      Move nodes c w id.val wd heap ps W1 heap1 ps1 n →
      WorldEnsure.Post nodes c w R E id.val π W1 heap1 ps1 (.Err h) W2 heap2 Q →
      StopOf h (Full (held wd heap + k)) → Fit C ctx wd heap k W2 heap2 →
      k ≤ computeLen C e c.requestPaths t P N W K + 1 + G + J →
      ((∀ s, h ≠ .Stop s) → askedAt wd id.val + d ≤ askedAt W2 id.val) →
      Adds C ctx wd heap (computeLen C e c.requestPaths t P N W K + 1 + G + J)
        (.Err h : core.result.Result Unit _) W2 heap2 ∧
        ((∀ s, (.Err h : core.result.Result Unit _) ≠ .Err (.Stop s)) → ElemsIn nodes w₀ c.ann S W2 heap2 ∧
          (∀ q, (.Err h : core.result.Result Unit _) = .Err (.Need q) → (q :: W2.wanted.val).Nodup) ∧
          Gains d id.val wd W2) := by
    intro n k ps1 h W1 W2 heap1 heap2 Q M hp h1 h2 hk ha
    refine ⟨⟨StopOf.mono h1 fun h => h.mono (by omega), h2.mono hk⟩, fun hns => ?_⟩
    cases h with
    | Stop s => exact absurd rfl (hns s)
    | Need q =>
      obtain ⟨ps2, m, M2, -, hnd, -⟩ := hp
      refine ⟨hE.move (M.trans M2), fun q' hq => ?_, gains (M.trans M2) (ha fun _ h => by cases h)⟩
      cases hq
      exact hnd
  simp only [uncurry,bind_ok] at hr e1 z1 m1 a1 ⊢
  refine post_branch (fun rc hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · obtain ⟨f1, f2⟩ := err (Move.refl hW hwf _) (hr.err (Q' := fun _ _ => True)) e1 z1
      (by omega) fun h => a1 fun s e => h s (by cases e; rfl)
    exact post_residual (post_ok.mpr ⟨g, d, hg0, hd0, f1, m1, f2⟩)
  replace a1 := a1 fun s h => by cases h
  obtain ⟨ps1, n, M, K1, ⟨full,res,empty,hrc⟩, -, -⟩ := hr
  obtain ⟨hcap, hok⟩ : RecCap C heap1.cells.val rc ∧ ElemsOk nodes w₀ c.ann S heap1 rc := by
    obtain ⟨cap,valid⟩ := sourced_caps hS.fam hs B hC K0 hRn hE hm K1.wf hrc
    have fields := res.fields
    rcases res with ⟨_,rfl⟩ | shared
    · exact ⟨cap,valid⟩
    · refine ⟨⟨fields.1 ▸ cap.rep,by simp [empty shared.1]⟩,?_⟩
      simp [ElemsOk,empty shared.1]
  have hπ1 := QueryWays.pre_get M.step.places hπ
  obtain ⟨pi, -, hpi, -⟩ := spec_imp_exists (placeTable_place_spec K1.core.table hπ1)
  refine post_bind (post_and (post_spec (compare_spec hS ⟨K1, hπ1, hg, hpi⟩ (fun hc => hag hc π) (r := rc) (fun hc => res.accepting hc ▸ hrc.exact)))
    (eval_query_world_World_compare z1.caps id rc)) ?_
  rintro ⟨r1, W2, ⟨⟩⟩ ⟨hr1, e2, z2⟩
  dsimp only at hr1
  have y1 := z1.size
  have m2 := m1.trans z2.met
  have a2 : (∀ s, r1 ≠ .Err (.Stop s)) → askedAt wd id.val + d ≤ askedAt W2 id.val := fun h => a1.trans (by
    cases r1 with
    | Ok t => obtain ⟨_, _, M2, -⟩ := hr1; exact (Move.askedAt (i := id.val) M2 :)
    | Err h' => exact post_askedAt hr1 h)
  have z2 := z1.trans z2
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · obtain ⟨f1, f2⟩ := err M hr1 (StopOf.mono e2 fun h => h.mono (by omega)) z2
      (by omega) fun h => a2 fun s e => h s (by cases e; rfl)
    exact post_residual (post_ok.mpr ⟨g, d, hg0, hd0, f1, m2, f2⟩)
  obtain ⟨ps2, n2, M2, K2, -⟩ := hr1
  have M12 := M.trans M2
  have hid2 : id.val < ps2.length := (List.getElem?_eq_some_iff.mp (QueryWays.pre_get M2.step.places hπ1)).1
  simp only [Lemma_irPlanTypingSlot.store,Std.bind_assoc]
  refine post_bind (post_true _) fun v _ => ?_
  simp only [uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (post_spec (placeTable_set_spec K2.core.table hid2 rc)) ?_
  rintro pt ⟨-, hpl, -, hrecs⟩
  have hf2 : W2.finished.val = wd.finished.val ++ List.replicate (n + n2) false := M12.finished
  have hf2' : W2.finished.val[id.val]? = some false := by
    rw [hf2]; exact getElem?_app_false hfin
  rw [vec_index_mut_ok hf2', bind_ok]
  dsimp only [uncurry]
  have hal : id.val < W2.asked.val.length := by rw [K2.core.askedLen]; exact hid2
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hal), bind_ok]
  dsimp only [uncurry]
  have hcnt : (W2.finished.set id true).val.count true ≤ C.places := by
    rw [alloc.vec.Vec.set_val_eq, count_set_true hf2', hf2, count_app_false]
    exact hcount.trans hC.places
  have hE2 := hE.move M12
  have y2 := z2.size
  have hfid : (W2.finished.set id true).val[id.val]? = some true := by
    rw [alloc.vec.Vec.set_val_eq]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hf2').1
  refine post_ok.mpr ⟨g, d, hg0, hd0, ⟨trivial, ⟨⟨z2.caps.same, z2.caps.prog, fun r hr => ?_, z2.caps.prev, hcnt,
    z2.caps.named⟩, z2.cells, ?_, z2.met, z2.globals⟩⟩, m2, fun _ => ⟨⟨?_, fun i r hi hr => ?_, hE2.2.2⟩,
      fun q hq => (by cases hq), fun i => ?_, fun i hi => ?_, .inl hfid⟩⟩
  · rw [hrecs] at hr
    rcases List.mem_or_eq_of_mem_set hr with hr | rfl
    · exact z2.caps.records r hr
    · exact hcap
  · refine le_trans (le_of_eq ?_) (y2.trans (by omega))
    unfold held
    dsimp only
    rw [hpl]
  · dsimp only
    rw [hrecs, alloc.vec.Vec.set_val_eq, List.length_set, List.length_set]
    exact hE2.1
  · dsimp only at hi hr
    rw [hrecs] at hr
    rw [alloc.vec.Vec.set_val_eq] at hi
    by_cases h : id.val = i
    · subst h
      rw [List.getElem?_set_self (by rw [K2.core.table.2.2.1]; exact hid2)] at hr
      cases hr
      exact hok
    · rw [List.getElem?_set_ne h] at hr hi
      exact hE2.2.1 i r hi hr
  · by_cases h : id.val = i
    · subst h; exact .inl hfid
    · refine .inr ((Move.askedAt (i := i) M12).trans (le_of_eq ?_))
      unfold askedAt
      dsimp only
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne h]
  · by_cases h : id.val = i
    · subst h; exact hfid
    · dsimp only
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne h, hf2,
        List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
      exact hi

/-! ## A step of a round -/

/-- Distinct places that a made place needs first are at most as many as the made places. -/
theorem needs_length (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (hm : Late.MadeP w c.ann S π) (hwe : WfExprs nodes) (hwf : WfHeap nodes heap)
    {qs : List eval.outcome.Place} (hn : qs.Nodup) (h : ∀ q ∈ qs, NeedOf nodes c w wd heap ps π q) :
    qs.length ≤ P := by
  obtain ⟨ρs, h1, h2⟩ := exists_reps (Q := fun ρ => Late.MadeP w c.ann S ρ) (xs := qs) fun q hq => by
    obtain ⟨ρ, h3, h4, -, -, h5⟩ := h q hq
    exact ⟨ρ, h3, within_made hs hm h4 h5⟩
  rw [h1.length_eq]
  exact made_length hs B (reps_nodup hwe hwf h1 hn) h2

/-- What one step of a round adds, beside `metLen` for each path met and `runLen` for each place asked for. -/
def stepAdds (C : Caps) (e q t P N W K : Nat) : Nat := advanceLen C e q t P N W K + P

/-- **`World::round_step`** at a made place that is not finished. -/
theorem round_step_size_priced (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    {D : Place → Prop} {rest : List Nat} (R : RoundRep nodes c w D wd heap ps (id.val :: rest))
    (hwf : WfHeap nodes heap) (hask : Asked nodes wd heap ps (id.val :: rest) [])
    (hπ : ps[id.val]? = some π) (hm : Late.MadeP w c.ann S π)
    (hM : MadeAll w c.ann S wd ps) (hE : ElemsIn nodes w₀ c.ann S wd heap) (hw : Held C ctx wd heap)
    (price : { n : Nat // runLen { C with insts := askedInstances w₀ c.ann S π } e P N ≤ n }) :
    Post (eval.query.world.World.round_step Lemma_irEvalQueryWorldRoundBuffer wd heap id ()) fun r =>
      ∃ g d, g ≤ P - wd.met.entries.val.length ∧ askedAt wd id.val + d ≤ (w₀.asked c.ann S π).ncard ∧
        (OnErr r.1 (Full (held wd heap + (stepAdds C e c.requestPaths t P N W K + g * metLen W K +
            d * price.val))) ∧
          Fit C ctx wd heap (stepAdds C e c.requestPaths t P N W K + g * metLen W K + d * price.val)
            r.2.1 r.2.2.1) ∧
        wd.met.entries.val.length + g ≤ r.2.1.met.entries.val.length ∧
        ∀ u, r.1 = .Ok u → ElemsIn nodes w₀ c.ann S r.2.1 r.2.2.1 ∧ Gains d id.val wd r.2.1 := by
  unfold eval.query.world.World.round_step stepAdds
  have hid := (List.getElem?_eq_some_iff.mp hπ).1
  have hwl : id.val < wd.waiting.val.length := by rw [R.core.waitingLen]; exact hid
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hwl), bind_ok]
  dsimp only
  obtain ⟨π', hπ', -, hf⟩ := R.todo _ List.mem_cons_self
  cases hπ.symm.trans hπ'
  have hW0 : WorldCore nodes c w { wd with waiting := wd.waiting.set id true } heap ps :=
    { R.core with
      waitingLen := (congrArg List.length (alloc.vec.Vec.set_val_eq ..)).trans
        (List.length_set.trans R.core.waitingLen) }
  have hasked : ∀ v : alloc.vec.Vec eval.outcome.Place, wd.asked.val[id.val]? = some v →
      v.val.Nodup ∧ ∀ p ∈ v.val, Finished nodes wd heap ps p := fun v hv =>
    ⟨(hask _ v hv).1, fun p hp => by
      rcases (hask _ v hv).2.2 p hp with h | h | ⟨-, j, -, -, h⟩
      · exact h
      · cases h
      · exact absurd h (above_head R.stack.1)⟩
  refine post_bind (post_and (post_spec (advance_spec hS hrep hδ hag hW0 hwf R.wanted R.making.length hπ hm.1
    hf hasked)) (advance_size_priced hS hrep hδ hag hs B hC he ht hW0 hwf R.wanted hπ hm hf hasked hM hE
    (hw.carry rfl rfl rfl rfl List.prefix_rfl) price)) ?_
  rintro ⟨r, W1, heap1,⟨⟩⟩ ⟨hr, g, d, hg0, hd0, ⟨e1, z1⟩, m1, hok⟩
  dsimp only at hr e1 z1 m1 hg0 hok ⊢
  refine post_mono (P := fun r => (OnErr r.1 (Full (held wd heap + (advanceLen C e c.requestPaths t P N W K + P +
      g * metLen W K + d * price.val))) ∧ Fit C ctx wd heap (advanceLen C e c.requestPaths t P N W K + P +
      g * metLen W K + d * price.val) r.2.1 r.2.2.1) ∧
      wd.met.entries.val.length + g ≤ r.2.1.met.entries.val.length ∧
      ∀ u, r.1 = .Ok u → ElemsIn nodes w₀ c.ann S r.2.1 r.2.2.1 ∧ Gains d id.val wd r.2.1) ?_
    fun r h => ⟨g, d, hg0, hd0, h⟩
  generalize advanceLen C e c.requestPaths t P N W K = len at *
  generalize g * metLen W K = G at *
  generalize d * price.val = J at *
  have z1 : Fit C ctx wd heap (len + G + J) W1 heap1 := ⟨z1.caps, z1.cells, z1.size, z1.met, z1.globals⟩
  have e1 : OnStop r (Full (held wd heap + (len + G + J))) := e1
  cases r with
  | Ok u =>
    refine post_bind (post_true _) ?_
    rintro ⟨-, back⟩ -
    refine post_bind (post_true _) fun ns _ => post_ok.mpr ?_
    obtain ⟨h1, -, h2⟩ := hok fun s h => by cases h
    exact ⟨⟨trivial, z1.caps.carry rfl rfl rfl rfl List.prefix_rfl, z1.cells, z1.size.trans (by omega), z1.met, z1.globals⟩,
      m1, fun _ _ => ⟨h1, h2.asked, h2.finished, h2.more⟩⟩
  | Err h =>
  cases h with
  | Stop s =>
    exact post_ok.mpr ⟨⟨(onStop_err.mp e1 s rfl).mono (by omega), z1.mono (by omega)⟩, m1,
      fun _ h => by cases h⟩
  | Need q =>
    obtain ⟨ps1, n, hst, -, -, -, hneed, -, -⟩ := hr
    obtain ⟨h1, hnd, h3⟩ := hok fun s h => by cases h
    have hl := needs_length hs B hm (by rw [← R.core.nodesEq]; exact R.core.wfCtx.1.1) hst.wf (hnd q rfl) hneed
    rw [List.length_cons] at hl
    have hT : TableIn (ElemsOk nodes w₀ c.ann S heap1) W1 :=
      ⟨by rw [hst.core.table.2.2.1, hst.core.table.1.length_eq], h1⟩
    refine post_bind (post_and (eval_query_world_World_push_needs z1.caps q)
      (post_and (push_needs_recs elemsOk_empty hT q) (push_needs_keeps W1 q))) ?_
    rintro ⟨r2, W2,⟨⟩⟩ ⟨⟨e2, z2⟩, h2, h4⟩
    dsimp only at e2 z2 h2 h4 ⊢
    have y1 := z1.size
    exact post_ok.mpr ⟨⟨OnErr.mono e2 fun h => h.mono (by omega), (z1.trans z2).mono (by omega)⟩,
      m1.trans z2.met, fun _ _ => ⟨h2.2, Gains.keeps ⟨h3.asked, h3.finished, h3.more⟩ h4⟩⟩

/-! ## A round -/

/-- A round under way, of which the places finished, those on the stack and those read late are made. -/
structure Sized (C : Caps) (ctx : eval.context.Ctx) (nodes : List ir.program.Node) (c : Ctx) (w : Late.World)
    (w₀ : World) (S : Start) (D : Place → Prop) (wd : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (st : List Nat) : Prop where
  rep : RoundRep nodes c w D wd heap ps st
  asked : Asked nodes wd heap ps st []
  wf : WfHeap nodes heap
  made : MadeAll w c.ann S wd ps
  elems : ElemsIn nodes w₀ c.ann S wd heap
  held : Held C ctx wd heap
  stack : ∀ i ∈ st, ∃ ρ, ps[i]? = some ρ ∧ Late.MadeP w c.ann S ρ
  later : ∀ i ∈ wd.later.items.val.map (·.val), ∃ ρ, ps[i]? = some ρ ∧ Late.MadeP w c.ann S ρ

variable {D : Place → Prop} {st st' : List Nat} {wd' : eval.query.world.World} {heap' : eval.heap.Heap}
  {ps' : List Place}

theorem Sized.step (hs : Seen w w₀ c.ann S) {rest : List Nat}
    (Z : Sized C ctx nodes c w w₀ S D wd heap ps (id.val :: rest)) (hπ : ps[id.val]? = some π)
    (R : RoundRep nodes c w D wd' heap' ps' st') (ha : Asked nodes wd' heap' ps' st' [])
    (H : RStep nodes wd heap ps wd' heap' ps') (G : Brings c w wd wd' id.val ps' (id.val :: rest) st' π)
    (hw : Held C ctx wd' heap') (hE : ElemsIn nodes w₀ c.ann S wd' heap') :
    Sized C ctx nodes c w w₀ S D wd' heap' ps' st' := by
  have hm : Late.MadeP w c.ann S π := by
    obtain ⟨σ, h1, h2⟩ := Z.stack _ List.mem_cons_self
    cases hπ.symm.trans h1
    exact h2
  refine ⟨R, ha, H.wf, fun i ρ hi hf => ?_, hE, hw, fun i hi => ?_, fun i hi => ?_⟩
  · rcases G.finished i hf with h | rfl
    · have hil : i < ps.length := by
        rw [← Z.rep.core.finishedLen]; exact (List.getElem?_eq_some_iff.mp h).1
      exact Z.made i ρ (QueryWays.pre_get_lt H.places hil hi) h
    · cases (QueryWays.pre_get H.places hπ).symm.trans hi
      exact hm
  · rcases G.stack i hi with h | ⟨ρ, h1, h2⟩
    · obtain ⟨ρ, h1, h2⟩ := Z.stack i h
      exact ⟨ρ, QueryWays.pre_get H.places h1, h2⟩
    · obtain ⟨σ, h3, h4, -⟩ := R.todo i hi
      cases h1.symm.trans h3
      exact ⟨ρ, h1, within_made hs hm h4 h2⟩
  · rcases G.later i hi with h | ⟨ρ, h1, h2⟩
    · obtain ⟨ρ, h1, h2⟩ := Z.later i h
      exact ⟨ρ, QueryWays.pre_get H.places h1, h2⟩
    · obtain ⟨xs, hxs, hg⟩ := R.core.later
      obtain ⟨σ, h3, h4⟩ := hg i (by rw [← hxs.1]; exact hi)
      cases h1.symm.trans h3
      exact ⟨ρ, h1, within_made hs hm h4 h2⟩

theorem count_or : ∀ (a b : List Bool), a.length = b.length →
    (∀ i : Nat, a[i]? = some true → b[i]? ≠ some true) →
    (List.zipWith or a b).count true = a.count true + b.count true
  | [], [], _, _ => rfl
  | x :: a, y :: b, hl, h => by
    have ih := count_or a b (by simpa using hl) fun i hi => by simpa using h (i + 1) (by simpa using hi)
    have h0 := h 0
    cases x <;> cases y <;> simp_all <;> omega

/-- The places that are finished and those that wait are made, and no place is both. -/
theorem Sized.free (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K)
    (Z : Sized C ctx nodes c w w₀ S D wd heap ps st) :
    wd.finished.val.count true + wd.waiting.val.count true ≤ P := by
  have h1 := Z.rep.core.finishedLen
  have h2 := Z.rep.core.waitingLen
  rw [← count_or _ _ (by omega) fun i hi hw => ?_]
  · refine flags_le hs B Z.rep.core.table.2.1 (by simp; omega) fun i ρ hi hb => ?_
    rw [List.getElem?_zipWith] at hb
    cases h3 : wd.finished.val[i]? with
    | none => simp [h3] at hb
    | some x =>
    cases h4 : wd.waiting.val[i]? with
    | none => simp [h3, h4] at hb
    | some y =>
    cases x with
    | true => exact Z.made i ρ hi h3
    | false =>
    cases y with
    | false => simp [h3, h4] at hb
    | true =>
      obtain ⟨σ, h5, h6⟩ := Z.stack i (Z.rep.waits i h4)
      cases hi.symm.trans h5
      exact h6
  · obtain ⟨σ, -, -, h⟩ := Z.rep.todo i (Z.rep.waits i hw)
    rw [hi] at h
    cases h

/-- The places that are finished, and those whose rule asked for something, are made. -/
theorem Sized.paid (hs : Seen w w₀ c.ann S) (Z : Sized C ctx nodes c w w₀ S D wd heap ps st) (i : Nat) (ρ : Place)
    (hρ : ps[i]? = some ρ) (h : wd.finished.val[i]? = some true ∨ askedAt wd i ≠ 0) : MadeP w₀ c.ann S ρ := by
  rcases h with h | h
  · exact hs.made (Z.made i ρ hρ h)
  · unfold askedAt at h
    cases hv : wd.asked.val[i]? with
    | none => rw [hv] at h; exact absurd rfl h
    | some v =>
      have hne : v.val ≠ [] := fun h0 => h (by rw [hv]; simp [h0])
      obtain ⟨σ, h1, h2⟩ := Z.stack i (Z.rep.waits i ((Z.asked i v hv).2.1 hne))
      cases hρ.symm.trans h1
      exact hs.made h2

/-- What a world holds in a round, and what it may still add. -/
noncomputable def due (w₀ : World) (A : Annotations) (S : Start) (P K M J : Nat) (wd : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (st : List Nat) : Nat :=
  held wd heap + spare w₀ A S P K M J wd ps st

theorem stepsLeft_lt {rest : List Nat} {i : Nat} {τ : Place}
    (hf : wd.finished.val.count true + wd.waiting.val.count true ≤ P)
    (hf' : wd'.finished.val.count true + wd'.waiting.val.count true ≤ P)
    (h : Further c w wd wd' i ps' st' τ) : stepsLeft P wd' st' < stepsLeft P wd (i :: rest) := by
  have h1 := headWaits_le wd' st'
  unfold stepsLeft
  rcases h with ⟨h2, h3⟩ | ⟨h2, h3, h⟩
  · omega
  · have h0 : headWaits wd' st' = 0 := by
      unfold headWaits
      rw [ite_eq_right]
      rintro ⟨j, h4, h5⟩
      exact h3 j h4 h5
    rcases h with ⟨h4, h5⟩ | ⟨h4, h5, -⟩
    · omega
    · have : headWaits wd (i :: rest) = 1 := by
        unfold headWaits
        rw [ite_eq_left]
        exact ⟨i, rfl, h4⟩
      omega

/-- **`World::round`** from a stack: what it adds was due. -/
theorem round_loop_size_priced (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t) (Z : Sized C ctx nodes c w w₀ S D wd heap ps st)
    (mode : RetryMode) :
    Post (eval.query.world.World.round_loop Lemma_irEvalQueryWorldRoundBuffer wd heap ()) fun r =>
      (OnErr r.1 (Full (mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
          wd heap ps st)) ∧
        Fit C ctx wd heap (mode.left w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
          wd ps st) r.2.1 r.2.2.1) ∧
        ∀ u, r.1 = .Ok u → ∃ ps', Sized C ctx nodes c w w₀ S D r.2.1 r.2.2.1 ps' [] ∧
          RStep nodes wd heap ps r.2.1 r.2.2.1 ps' ∧
          mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
            r.2.1 r.2.2.1 ps' [] ≤
          mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K) wd heap ps st := by
  have hstep : ∀ {id : Usize} {π : Place} {wd : eval.query.world.World} {heap : eval.heap.Heap}
      {ps : List Place} {rest : List Nat}, Sized C ctx nodes c w w₀ S D wd heap ps (id.val :: rest) →
      ps[id.val]? = some π → Late.MadeP w c.ann S π →
      Post (eval.query.world.World.round_step Lemma_irEvalQueryWorldRoundBuffer wd heap id ()) _ := fun {id π wd heap ps rest} Z hπ hm =>
    round_step_size_priced hS hrep hδ hag hs B hC he ht Z.rep Z.wf Z.asked hπ hm Z.made Z.elems Z.held
      ⟨mode.rate w₀ c.ann S C e P N π, mode.floor hC B e π⟩
  generalize stepAdds C e c.requestPaths t P N W K = k at *
  generalize metLen W K = M at *
  unfold eval.query.world.World.round_loop
  refine post_loop (fun x => ∃ ps1 st1, Sized C ctx nodes c w w₀ S D x.1 x.2.1 ps1 st1 ∧
    RStep nodes wd heap ps x.1 x.2.1 ps1 ∧
    mode.due w₀ c.ann S C e P N k M x.1 x.2.1 ps1 st1 ≤ mode.due w₀ c.ann S C e P N k M wd heap ps st ∧
      Fit C ctx wd heap (mode.left w₀ c.ann S C e P N k M wd ps st) x.1 x.2.1)
    ⟨ps, st, Z, .refl Z.wf, Nat.le_refl _, (Fit.refl Z.held _).mono (Nat.zero_le _)⟩ ?_
  rintro ⟨W1, heap1,⟨⟩⟩ ⟨ps1, st1, Z1, H1, hm1, f1⟩
  dsimp only at Z1 H1 hm1 f1
  unfold eval.query.world.World.round_loop.body
  refine post_bind (post_spec (NeedStackSpec.top_spec Z1.rep.stack)) fun o ho => ?_
  cases o with
  | none =>
    have hnil : st1 = [] := by
      cases st1 with
      | nil => rfl
      | cons a l => simp at ho
    subst hnil
    exact post_ok.mpr ⟨⟨trivial, f1⟩, fun _ _ => ⟨ps1, Z1, H1, hm1⟩⟩
  | some top =>
    obtain ⟨rest, rfl⟩ : ∃ rest, st1 = top.val :: rest := by
      cases st1 with
      | nil => simp at ho
      | cons a l => simp at ho; subst ho; exact ⟨l, rfl⟩
    obtain ⟨τ, hτ, hmτ⟩ := Z1.stack _ List.mem_cons_self
    dsimp only
    refine post_bind (post_and (post_spec (round_step_spec hS hrep hδ hag Z1.rep Z1.wf hτ Z1.asked))
      (hstep Z1 hτ hmτ)) ?_
    rintro ⟨r, W2, heap2,⟨⟩⟩ ⟨hr, g, d, hg0, hd0, ⟨e2, f2⟩, m2, h2⟩
    dsimp only at hr e2 f2 m2 h2 ⊢
    have hfree := Z1.free hs B
    obtain ⟨σ, hσ, -, hf⟩ := Z1.rep.todo _ List.mem_cons_self
    cases hσ.symm.trans hτ
    have hf' : W1.finished.val[top.val]? ≠ some true := fun h => by rw [hf] at h; cases h
    rw [← askCap_at (A := c.ann) hτ] at hd0
    have y2 := f2.size
    refine post_branch (fun o hr' => ?_) (fun stop hr' => ?_) <;> subst hr'
    · obtain ⟨ps2, st2, R2, hask2, H2, hfur, hbr, -⟩ := hr
      obtain ⟨hE2, hG⟩ := h2 _ rfl
      have Z2 := Z1.step hs hτ R2 hask2 H2 hbr f2.caps hE2
      have hlt := stepsLeft_lt (rest := rest) hfree (Z2.free hs B) hfur
      have hle := mode.step (C := C) (e := e) (N := N) (k := k) (M := M) hlt hg0 m2
        H2.places hτ hf' hd0 hG Z2.rep.core.table.2.1 B.places.1 (Z2.paid hs)
      have hdue : mode.due w₀ c.ann S C e P N k M W2 heap2 ps2 st2 ≤ mode.due w₀ c.ann S C e P N k M wd heap ps st := by
        refine le_trans ?_ hm1
        unfold RetryMode.due
        omega
      refine post_ok.mpr ⟨ps2, st2, Z2, H1.trans H2, hdue, f2.caps, f1.cells.trans f2.cells, ?_, f1.met.trans f2.met, f2.globals.trans f1.globals⟩
      unfold RetryMode.due at hdue
      dsimp only
      omega
    · have hroom := Z1.made.room hs B Z1.rep.core hτ hmτ hf
      have hle := mode.stop (C := C) (e := e) (N := N) (k := k) (M := M)
        Z1.rep.core.table.2.1 B.places.1 (Z1.paid hs)
        (show 1 ≤ stepsLeft P W1 (top.val :: rest) by unfold stepsLeft; omega) hg0
        hτ (hs.made hmτ) hf' hd0
      unfold RetryMode.due at hm1 ⊢
      exact post_residual (post_ok.mpr ⟨⟨OnErr.mono e2 fun h => h.mono (by omega),
        f2.caps, f1.cells.trans f2.cells, by dsimp only; omega, f1.met.trans f2.met, f2.globals.trans f1.globals⟩, fun _ h => by cases h⟩)

/-! Uniform specializations preserve the existing bounds and callers. -/

theorem advance_size (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (hW : WorldCore nodes c w wd heap ps) (hwf : WfHeap nodes heap) (hwanted : wd.wanted.val = [])
    (hπ : ps[id.val]? = some π) (hm : Late.MadeP w c.ann S π) (hfin : wd.finished.val[id.val]? = some false)
    (hasked : ∀ v : alloc.vec.Vec eval.outcome.Place, wd.asked.val[id.val]? = some v →
      v.val.Nodup ∧ ∀ p ∈ v.val, Finished nodes wd heap ps p)
    (hM : MadeAll w c.ann S wd ps) (hE : ElemsIn nodes w₀ c.ann S wd heap) (hw : Held C ctx wd heap) :
    Post (eval.query.world.World.advance Lemma_irEvalQueryWorldRoundBuffer wd heap id ()) fun r =>
      ∃ g d, g ≤ P - wd.met.entries.val.length ∧ askedAt wd id.val + d ≤ (w₀.asked c.ann S π).ncard ∧
        Adds C ctx wd heap (advanceLen C e c.requestPaths t P N W K + g * metLen W K + d * runLen C e P N)
          r.1 r.2.1 r.2.2.1 ∧
        wd.met.entries.val.length + g ≤ r.2.1.met.entries.val.length ∧
        ((∀ s, r.1 ≠ .Err (.Stop s)) → ElemsIn nodes w₀ c.ann S r.2.1 r.2.2.1 ∧
          (∀ q, r.1 = .Err (.Need q) → (q :: r.2.1.wanted.val).Nodup) ∧ Gains d id.val wd r.2.1) :=
  advance_size_priced hS hrep hδ hag hs B hC he ht hW hwf hwanted hπ hm hfin hasked hM hE hw
    ⟨runLen C e P N, asked_runLen hC B e π⟩

theorem round_step_size (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    {D : Place → Prop} {rest : List Nat} (R : RoundRep nodes c w D wd heap ps (id.val :: rest))
    (hwf : WfHeap nodes heap) (hask : Asked nodes wd heap ps (id.val :: rest) [])
    (hπ : ps[id.val]? = some π) (hm : Late.MadeP w c.ann S π)
    (hM : MadeAll w c.ann S wd ps) (hE : ElemsIn nodes w₀ c.ann S wd heap) (hw : Held C ctx wd heap) :
    Post (eval.query.world.World.round_step Lemma_irEvalQueryWorldRoundBuffer wd heap id ()) fun r =>
      ∃ g d, g ≤ P - wd.met.entries.val.length ∧ askedAt wd id.val + d ≤ (w₀.asked c.ann S π).ncard ∧
        (OnErr r.1 (Full (held wd heap + (stepAdds C e c.requestPaths t P N W K + g * metLen W K +
            d * runLen C e P N))) ∧
          Fit C ctx wd heap (stepAdds C e c.requestPaths t P N W K + g * metLen W K + d * runLen C e P N)
            r.2.1 r.2.2.1) ∧
        wd.met.entries.val.length + g ≤ r.2.1.met.entries.val.length ∧
        ∀ u, r.1 = .Ok u → ElemsIn nodes w₀ c.ann S r.2.1 r.2.2.1 ∧ Gains d id.val wd r.2.1 :=
  round_step_size_priced hS hrep hδ hag hs B hC he ht R hwf hask hπ hm hM hE hw
    ⟨runLen C e P N, asked_runLen hC B e π⟩

theorem round_loop_size (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t) (Z : Sized C ctx nodes c w w₀ S D wd heap ps st) :
    Post (eval.query.world.World.round_loop Lemma_irEvalQueryWorldRoundBuffer wd heap ()) fun r =>
      (OnErr r.1 (Full (due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
          wd heap ps st)) ∧
        Fit C ctx wd heap (spare w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
          wd ps st) r.2.1 r.2.2.1) ∧
        ∀ u, r.1 = .Ok u → ∃ ps', Sized C ctx nodes c w w₀ S D r.2.1 r.2.2.1 ps' [] ∧
          RStep nodes wd heap ps r.2.1 r.2.2.1 ps' ∧
          due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
            r.2.1 r.2.2.1 ps' [] ≤
          due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N) wd heap ps st :=
  round_loop_size_priced hS hrep hδ hag hs B hC he ht Z .uniform

end Lemma.Size
