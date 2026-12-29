module

public import Proofs.Query.WorldCompute
public import Proofs.Query.NeedStack
public import Proofs.QueryCutRounds

/-! **`World::compare`** (`world.rs`): the places that a record reads are among those that a round
reads, with the list of the place (`late_list`), and the round is followed by another one unless the
late reads of the place take the same from the record as from that of the round before. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.WorldId (from_err)
open plan.occurrences.Direct.Insts

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize}
  {π : Place} {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap}
  {ps : List Place}

/-! ## The places of some ways -/

/-- **`Ways::places`**: the places that some ways read, added to a set of places. -/
theorem try_ways_places_spec {ws : eval.query.ways.Ways} {n : Nat} (hw : WaysWf ws n)
    (hn : n ≤ heapRoom + 1) (hwl : ws.ways.val.length ≤ heapRoom + 1)
    {of into : eval.query.table.IdSet} {xs ys : List Nat} (hy : IdSetRep of ys)
    (hyl : ∀ k ∈ ys, k < ws.ways.val.length) (hx : IdSetRep into xs) (hxl : ∀ i ∈ xs, i < n) :
    eval.query.ways.Ways.try_places directIds ws of into () ⦃ r =>
      r.1 = .Ok () ∧ ∃ zs, IdSetRep r.2.1 zs ∧ (∀ i ∈ zs, i < n) ∧
      ∀ i, i ∈ zs ↔ i ∈ xs ∨ ∃ k ∈ ys, WayReads ws k i ⦄ := by
  have hbig := usize_big
  unfold eval.query.ways.Ways.try_places
  simp only [WorldStorage.try_copy_eq,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  have hyn := nodup_lt_length hy.2.1 hyl
  refine spec_bind (idSet_copy_spec hy (by omega)) ?_
  intro met hmet
  unfold eval.query.ways.Ways.try_places_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.table.IdSet × Unit × eval.query.table.IdSet × Usize =>
      ws.ways.val.length - x.2.2.2.val)
    (inv := fun x => ∃ zs ms, IdSetRep x.1 zs ∧ IdSetRep x.2.2.1 ms ∧ (∀ i ∈ zs, i < n) ∧
      (∀ k ∈ ms, k < ws.ways.val.length ∧ ∀ i, WayReads ws k i → ∃ k' ∈ ys, WayReads ws k' i) ∧
      (∀ i ∈ zs, i ∈ xs ∨ ∃ k ∈ ys, WayReads ws k i) ∧ (∀ i ∈ xs, i ∈ zs) ∧ (∀ k ∈ ys, k ∈ ms) ∧
      ∀ (j k : Nat) (wy : eval.query.ways.Way), j < x.2.2.2.val → ms[j]? = some k →
        ws.ways.val[k]? = some wy → (∀ i ∈ wy.own.items.val.map (·.val), i ∈ zs) ∧
          ∀ k' ∈ wy.before.items.val.map (·.val), k' ∈ ms)
  · rintro ⟨into1, ⟨⟩, met1, i⟩ ⟨zs, ms, hzs, hms, hzl, hmw, hsnd, hxz, hym, hdone⟩
    dsimp only at hzs hms hzl hmw hsnd hdone ⊢
    unfold eval.query.ways.Ways.try_places_loop.body
    have hlen : met1.items.val.length = ms.length := by rw [← hms.1]; simp
    have hmn := nodup_lt_length hms.2.1 fun k hk => (hmw k hk).1
    have hzn := nodup_lt_length hzs.2.1 hzl
    by_cases hi : i.val < ms.length
    · have hlt : i < alloc.vec.Vec.len met1.items := by
        show i.val < met1.items.val.length
        omega
      simp only [not_le_of_gt hlt, ↓reduceIte]
      have him : i.val < met1.items.val.length := by omega
      rw [vec_index_ok (List.getElem?_eq_getElem him), bind_ok]
      have hki : ms[i.val]? = some met1.items.val[i.val].val := by
        rw [← hms.1, List.getElem?_map, List.getElem?_eq_getElem him]; rfl
      have hkm := List.mem_of_getElem? hki
      obtain ⟨hkl, hkr⟩ := hmw _ hkm
      rw [vec_index_ok (List.getElem?_eq_getElem hkl), bind_ok]
      have hwy := List.getElem?_eq_getElem hkl
      obtain ⟨⟨os, hos, hol⟩, bs, hbs, hbl⟩ := hw _ _ hwy
      have hon := nodup_lt_length hos.2.1 hol
      have hbn := nodup_lt_length hbs.2.1 fun j hj => (hbl j hj).trans hkl
      unfold eval.query.table.IdSet.try_insert_all
      refine spec_bind (idSet_insert_all_loop_spec (xs := zs) (i := 0#usize)
        (by simpa [idUnion] using hzs) hos (by omega) (by simp) false (by simp)) ?_
      rintro ⟨b1, into2, ⟨⟩⟩ ⟨hb1, h1⟩
      dsimp only at h1 hb1
      simp only [uncurry,hb1,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      refine spec_bind (idSet_insert_all_loop_spec (xs := ms) (i := 0#usize)
        (by simpa [idUnion] using hms) hbs (by omega) (by simp) false (by simp)) ?_
      rintro ⟨b2, met2, ⟨⟩⟩ ⟨hb2, h2⟩
      dsimp only at h2 hb2
      simp only [uncurry,hb2,bind_ok]
      step as ⟨i3, hi3⟩
      refine ⟨⟨idUnion zs os, idUnion ms bs, h1, h2, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro j hj
        exact (mem_idUnion.mp hj).elim (hzl j) (hol j)
      · intro k hk
        rcases mem_idUnion.mp hk with hk | hk
        · exact hmw k hk
        · exact ⟨(hbl k hk).trans hkl, fun j hj =>
            hkr j (.before hwy (by rw [hbs.1]; exact hk) hj)⟩
      · intro j hj
        rcases mem_idUnion.mp hj with hj | hj
        · exact hsnd j hj
        · exact Or.inr (hkr j (.own hwy (by rw [hos.1]; exact hj)))
      · exact fun j hj => mem_idUnion.mpr (Or.inl (hxz j hj))
      · exact fun k hk => mem_idUnion.mpr (Or.inl (hym k hk))
      · intro j k wy hj hk hwk
        by_cases hji : j < i.val
        · have hk' : ms[j]? = some k := by
            unfold idUnion at hk
            rwa [List.getElem?_append_left (by omega)] at hk
          obtain ⟨a1, a2⟩ := hdone j k wy hji hk' hwk
          exact ⟨fun x hx => mem_idUnion.mpr (Or.inl (a1 x hx)),
            fun x hx => mem_idUnion.mpr (Or.inl (a2 x hx))⟩
        · have hje : j = i.val := by omega
          subst hje
          have hk' : ms[i.val]? = some k := by
            unfold idUnion at hk
            rwa [List.getElem?_append_left hi] at hk
          rw [hki] at hk'
          cases hk'
          rw [hwy] at hwk
          cases hwk
          exact ⟨fun x hx => mem_idUnion.mpr (Or.inr (by rwa [hos.1] at hx)),
            fun x hx => mem_idUnion.mpr (Or.inr (by rwa [hbs.1] at hx))⟩
      · have : i3.val = i.val + 1 := by simpa using hi3
        omega
    · have hlt : ¬ i < alloc.vec.Vec.len met1.items := by
        show ¬ i.val < met1.items.val.length
        omega
      simp only [le_of_not_gt hlt, ↓reduceIte, spec_ok]
      refine ⟨trivial,zs, hzs, hzl, fun j => ⟨hsnd j, ?_⟩⟩
      have hall : ∀ k j, WayReads ws k j → k ∈ ms → j ∈ zs := by
        intro k j h
        induction h with
        | own hk hj =>
          intro hm
          obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hm
          have := (List.getElem?_eq_some_iff.mp hq).1
          exact (hdone q _ _ (by omega) hq hk).1 _ hj
        | before hk hj _ ih =>
          intro hm
          obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hm
          have := (List.getElem?_eq_some_iff.mp hq).1
          exact ih ((hdone q _ _ (by omega) hq hk).2 _ hj)
      rintro (h | ⟨k, hk, h⟩)
      · exact hxz j h
      · exact hall k j h (hym k hk)
  · exact ⟨xs, ys, hx, hmet, hxl, fun k hk => ⟨hyl k hk, fun i hi => ⟨k, hk, hi⟩⟩,
      fun i hi => Or.inl hi, fun _ h => h, fun _ h => h, fun j k wy hj => by simp at hj⟩

/-- **`Ways::places`**: the places that some ways read, added to a set of places. -/
theorem ways_places_spec {ws : eval.query.ways.Ways} {n : Nat} (hw : WaysWf ws n)
    (hn : n ≤ heapRoom + 1) (hwl : ws.ways.val.length ≤ heapRoom + 1)
    {of into : eval.query.table.IdSet} {xs ys : List Nat} (hy : IdSetRep of ys)
    (hyl : ∀ k ∈ ys, k < ws.ways.val.length) (hx : IdSetRep into xs) (hxl : ∀ i ∈ xs, i < n) :
    eval.query.ways.Ways.places ws of into ⦃ r => ∃ zs, IdSetRep r zs ∧ (∀ i ∈ zs, i < n) ∧
      ∀ i, i ∈ zs ↔ i ∈ xs ∨ ∃ k ∈ ys, WayReads ws k i ⦄ := by
  unfold eval.query.ways.Ways.places
  refine spec_bind (try_ways_places_spec hw hn hwl hy hyl hx hxl) ?_
  rintro ⟨r,t,⟨⟩⟩ ⟨hr,ht⟩
  change r = _ at hr
  subst r
  simpa only [uncurry,plan.types.copied,bind_ok,spec_ok] using ht

/-! ## The list of a place -/

/-- The list whose elements a place takes without reading it: the list of a pick, or the pending list
of an unknown element (`late_list`). -/
def lateList? (π : Place) : Option Place :=
  match π.expr.picksFrom? with
  | some l => some ⟨π.frame, l⟩
  | none => elemList? π

/-- An optional place of the Rust. -/
def OptPlace (nodes : List ir.program.Node) (heap : eval.heap.Heap) (o : Option eval.outcome.Place)
    (y : Option Place) : Prop :=
  (o = none ∧ y = none) ∨ ∃ p ρ, o = some p ∧ y = some ρ ∧ PlaceRep nodes heap p ρ

/-- **`element_list`**. -/
theorem element_list_spec {ctx : eval.context.Ctx} (hN : ctx.program.exprs.nodes.val = nodes)
    (hw : WfHeap nodes heap) (hp : PlaceRep nodes heap pi π) :
    eval.query.world.element_list ctx heap pi ⦃ o => OptPlace nodes heap o (elemList? π) ⦄ := by
  obtain ⟨Φ, x⟩ := π
  unfold eval.query.world.element_list
  refine spec_bind (is_element_spec hN hw hp) ?_
  intro b hbi
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    have hne : ¬ (⟨Φ, x⟩ : Place).IsElement := fun h' => by cases hbi.mpr h'
    refine Or.inl ⟨rfl, ?_⟩
    cases e : elemList? ⟨Φ, x⟩ with
    | none => rfl
    | some lp => exact absurd (Lemma.Ir.RecordJoin.elemList?_isElement e) hne
  | true =>
    simp only [↓reduceIte]
    obtain ⟨k, hk, hpos⟩ := hbi.mp rfl
    dsimp only at hk hpos
    subst hk
    obtain ⟨u, hu, hku⟩ := exprRep_binder_node hp.2
    rw [s1_node_index ctx pi _ (hN ▸ hu), bind_ok]
    dsimp only
    have hkl : u.val < Φ.binders.length := by
      have := (List.getElem?_eq_some_iff.mp hpos).1
      simp only [Frame.positions, List.length_map] at this
      simp only [Frame.binders, List.length_map]
      rw [hku.1]; exact this
    obtain ⟨t, ht, τ, hτ, htτ⟩ := s1_frame_binder_some heap hw hp.1 u hkl
    rw [ht, bind_ok]
    dsimp only
    rw [hku.1] at hτ
    refine spec_mono (pending_place_spec htτ) ?_
    rintro o ⟨ho1, ho2⟩
    cases τ with
    | ready v => exact Or.inl ⟨ho1 v rfl, elemList_ready hτ⟩
    | pending l Ψ =>
      obtain ⟨lp, rfl, hlp⟩ := ho2 l Ψ rfl
      exact Or.inr ⟨lp, _, rfl, elemList_of hpos hτ, hlp⟩

/-- **`late_list`**. -/
theorem late_list_spec {ctx : eval.context.Ctx} (hN : ctx.program.exprs.nodes.val = nodes)
    (hw : WfHeap nodes heap) (hp : PlaceRep nodes heap pi π) :
    eval.query.world.late_list ctx heap pi ⦃ o => OptPlace nodes heap o (lateList? π) ⦄ := by
  obtain ⟨n, hn, hpk⟩ := picks_from_spec hp.2
  unfold eval.query.world.late_list
  rw [s1_node_index ctx pi n (hN ▸ hn), bind_ok]
  refine spec_bind hpk ?_
  intro o ho
  rcases ho with ⟨rfl, hnone⟩ | ⟨u, l, rfl, hsome, hl⟩
  · simp only [lateList?, hnone]
    exact element_list_spec hN hw hp
  · simp only [spec_ok, lateList?, hsome]
    exact Or.inr ⟨_, _, rfl, rfl, hp.1, hl⟩

/-- The list of a good place is good. -/
theorem lateList_good {A : Annotations} (F : FamWorld w A) (hg : Late.GoodP w A π) {ρ : Place}
    (h : lateList? π = some ρ) : Late.GoodP w A ρ := by
  unfold lateList? at h
  cases hp : π.expr.picksFrom? with
  | some l =>
    rw [hp] at h
    cases h
    exact (F.ranked.operand hg (Or.inr (Or.inl hp))).1
  | none =>
    rw [hp] at h
    obtain ⟨k, l, Ψ, op, he, hk, rfl⟩ := elemList?_spec h
    obtain ⟨Φ, x⟩ := π
    dsimp only at he hk
    subst he
    exact (F.ranked.element hg hk).1

theorem lateList_within {A : Annotations} {ρ : Place} (h : lateList? π = some ρ) :
    Late.Within w A π ρ := by
  unfold lateList? at h
  cases hp : π.expr.picksFrom? with
  | some l =>
    rw [hp] at h
    cases h
    exact Late.Within.same
  | none =>
    rw [hp] at h
    obtain ⟨k, l, Ψ, op, he, hk, rfl⟩ := elemList?_spec h
    obtain ⟨Φ, x⟩ := π
    dsimp only at he hk
    subst he
    exact Late.within_element hk

/-! ## The comparison -/

/-- The late reads of `π` take the same from the record of the round as from that of the round before:
each instance and each element that the round finds, the round before found. -/
def CalmAt (w : Late.World) (π : Place) : Prop :=
  (∀ j, Late.MayOut w π (.val (.inst j)) → w.out π (.val (.inst j))) ∧
    ∀ t, Late.ElemFrom w π t → w.elem π t

/-- The round finds something new at `π`: its weight grows, whatever bound `U` of the size of its record
the weight is taken with. -/
def GrewAt (w : Late.World) (π : Place) : Prop :=
  ∀ (U : Nat) (a : ARep), RecordJoin.Exact (w.out π) a → a.size ≤ U →
    Late.wt U (w.out π) (w.elem π) < Late.wt U (Late.MayOut w π) (Late.ElemFrom w π)

/-- What a round reads of a finished place is among the places of the round. -/
structure Covered (w : Late.World) (W : eval.query.world.World) (ps : List Place) (π : Place) : Prop where
  read : ∀ ρ, Late.MayRead' w π ρ → InLater W ps ρ
  list : ∀ ρ, lateList? π = some ρ → InLater W ps ρ
  late : ∀ ρ, LateRead w π ρ → InLater W ps ρ

theorem InLater.grow {W W' : eval.query.world.World} {ps ps' : List Place} {ρ : Place}
    (hp : ps <+: ps') (hl : W.later.items.val.map (·.val) <+: W'.later.items.val.map (·.val))
    (h : InLater W ps ρ) : InLater W' ps' ρ := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨i, QueryWays.pre_get hp h1, hl.subset h2⟩

theorem Covered.grow {W W' : eval.query.world.World} {ps ps' : List Place} (hp : ps <+: ps')
    (hl : W.later.items.val.map (·.val) <+: W'.later.items.val.map (·.val))
    (h : Covered w W ps π) : Covered w W' ps' π :=
  ⟨fun ρ hρ => (h.read ρ hρ).grow hp hl, fun ρ hρ => (h.list ρ hρ).grow hp hl,
    fun ρ hρ => (h.late ρ hρ).grow hp hl⟩

/-- A world whose places read late are more, as `compute` knows it. -/
theorem At.later (A : At nodes c w R E id.val π pi W heap ps) {s : eval.query.table.IdSet}
    {xs : List Nat} (hs : IdSetRep s xs)
    (hlt : ∀ i ∈ xs, ∃ ρ, ps[i]? = some ρ ∧ Late.GoodP w c.ann ρ)
    (hpre : W.later.items.val.map (·.val) <+: xs)
    (hin : ∀ i ∈ xs, i ∈ W.later.items.val.map (·.val) ∨
      ∃ ρ, ps[i]? = some ρ ∧ Late.Within w c.ann π ρ) :
    Move nodes c w id.val W heap ps { W with later := s } heap ps 0 ∧
      At nodes c w R E id.val π pi { W with later := s } heap ps := by
  have hcore : WorldCore nodes c w { W with later := s } heap ps :=
    { A.known.core with later := ⟨xs, hs, hlt⟩ }
  have M : Move nodes c w id.val W heap ps { W with later := s } heap ps 0 := by
    refine ⟨⟨heapExtends_refl _, A.known.wf, rfl, rfl, List.prefix_refl _, rfl, List.prefix_refl _, rfl,
      rfl, rfl, by simp, by simp, ?_, hcore⟩, by simp, fun _ _ => rfl, fun _ _ _ h => Or.inl h,
      fun i hi => (hin i (by rw [← hs.1]; exact hi)).imp_right fun ⟨ρ, h1, h2⟩ => ⟨π, ρ, A.at_, h1, h2⟩,
      fun _ v h => ⟨v, h, Nat.le_refl _⟩⟩
    show _ <+: s.items.val.map (·.val)
    rw [hs.1]
    exact hpre
  exact ⟨M, A.next M (A.known.move M A.known.wanted fun _ h => Or.inl h)⟩

/-- The comparison of the record of the round with that of the round before. -/
theorem judge_spec (A : At nodes c w R E id.val π pi W heap ps) (hcut : w.cut)
    (hpost : (∀ o, w.out π o → Late.MayOut w π o) ∧ ∀ t, w.elem π t → Late.ElemFrom w π t)
    {r : eval.query.table.Record} (hr : ExactRec nodes heap ps W.ways w π r) :
    ∃ rp, W.prev.val[id.val]? = some rp ∧
      eval.query.table.Record.same_late r rp ⦃ b =>
        (b = true → CalmAt w π) ∧ (b = false → GrewAt w π) ⦄ := by
  have hil : id.val < W.prev.val.length := by
    rw [A.known.core.prevLen]; exact (List.getElem?_eq_some_iff.mp A.at_).1
  have hrp := List.getElem?_eq_getElem hil
  refine ⟨_, hrp, ?_⟩
  obtain ⟨hp1, -, -⟩ := A.known.prev hcut id.val π _ A.at_ hrp
  obtain ⟨h1, h2, h3⟩ := A.known.table.late hcut π
  obtain ⟨a, ha, hex, -, -⟩ := hr
  have hel : ∀ t, Late.ElemFrom w π t ↔ t ∈ a.elems := fun t => by
    rw [hex.elems t]
    exact or_iff_left fun h => h.1 hcut
  refine spec_mono (record_same_late_spec A.known.wf ha hp1) fun b hb => ⟨?_, ?_⟩
  · rintro rfl
    obtain ⟨s1, s2⟩ := hb.mp rfl
    refine ⟨fun j hj => (Late.same_insts s1 (rep_exact hex) h1 j).mp hj, fun t ht => ?_⟩
    have := (s2 t).mp ((hel t).mp ht)
    exact (h2 t).mpr ⟨h3 t this, this⟩
  · rintro rfl
    intro U a' ha' hsz
    obtain ⟨g1, g2⟩ := Late.wt_grows (U := U) hpost.1 hpost.2 ha' (rep_exact hex)
      (fun t => (hel t).mp) hsz
    refine lt_of_le_of_ne g1 fun he => ?_
    obtain ⟨s0, s2⟩ := g2 he.ge
    obtain ⟨s3, -⟩ := (Late.wt_grows (U := (E π).rep.size) (T := fun _ => False) (T' := fun _ => False)
      (l' := []) (fun _ h => h) (fun _ h => h) h1 ha' (fun _ h => h.elim) (Nat.le_refl _)).2 (Nat.le_refl _)
    have s1 := s3.trans' s0
    refine Bool.noConfusion (hb.mpr ⟨s1.symm', fun t => ?_⟩)
    rw [← hel t, ← s2 t, h2 t]
    exact ⟨fun h => h.2, fun h => ⟨h3 t h, h⟩⟩

/-- **What `World::compare` gives** at the place `π`: what the record reads is among the places of the
round, and the flag `changed` is set when the round finds something new at `π`. -/
def Judged (w : Late.World) (π : Place) (changed : Bool) (W' : eval.query.world.World)
    (ps' : List Place) : Prop :=
  (¬ w.cut → W'.changed = changed) ∧ (w.cut → (∀ ρ, Late.MayRead' w π ρ → InLater W' ps' ρ) ∧
    (∀ ρ, lateList? π = some ρ → InLater W' ps' ρ) ∧
    ((W'.changed = changed ∧ CalmAt w π) ∨ (W'.changed = true ∧ GrewAt w π)))

/-- **`World::compare`** of the exact record of a place: only the places read late, the places of the
table and the flag `changed` are others after it. -/
theorem compare_spec (hS : Stage c w) (A : At nodes c w R E id.val π pi W heap ps)
    (hpost : w.cut → (∀ o, w.out π o → Late.MayOut w π o) ∧ ∀ t, w.elem π t → Late.ElemFrom w π t)
    {r : eval.query.table.Record} (hr : w.cut → ExactRec nodes heap ps W.ways w π r) :
    eval.query.world.World.compare Lemma_irEvalQueryWorldRoundBuffer W heap id r () ⦃ x => match x.1 with
      | .Ok _ => ∃ ps' n, Move nodes c w id.val W heap ps { x.2.1 with changed := W.changed } heap ps' n ∧
          Known nodes c w R E id.val { x.2.1 with changed := W.changed } heap ps' ∧
          Judged w π W.changed x.2.1 ps'
      | .Err h => Post nodes c w R E id.val π W heap ps (T := Unit) (.Err h) x.2.1 heap
          fun _ _ => True ⦄ := by
  have hbig := usize_big
  have hC := A.known.core
  have hroom := hC.placesRoom
  unfold eval.query.world.World.compare
  rw [Lemma.Link.QueryGraph.kind_eq', bind_ok]
  by_cases hk : W.kind = .Widening
  · rw [decide_eq_true hk]
    simp only [↓reduceIte, spec_ok]
    have hnc : ¬ w.cut := fun h => by rw [hC.kind.mpr h] at hk; cases hk
    exact ⟨ps, 0, A.refl, A.known, fun _ => rfl, fun h => absurd h hnc⟩
  rw [decide_eq_false hk]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcut : w.cut := hC.kind.mp (by cases h : W.kind <;> simp_all)
  have hr := hr hcut
  obtain ⟨a, ⟨-, -, -, ⟨rs, ys, hrs, hys, hrl, hrd⟩, -⟩, hex, hwl, hsz⟩ := _root_.id hr
  have hrn := nodup_lt_length hrs.2.1 hrl
  rw [WorldStorage.try_copy_eq,Std.bind_assoc]
  refine spec_bind (idSet_copy_spec hrs (by omega)) ?_
  intro reads hreads
  simp only [uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (try_ways_places_spec hC.ways hroom hC.waysRoom hys
    (fun k hk => hwl k (by rw [hys.1]; exact hk)) hreads hrl) ?_
  rintro ⟨result,reads1,⟨⟩⟩ ⟨hr1,zs,hzs,hzl,hzm⟩
  dsimp only at hr1 hzs hzl ⊢
  subst result
  simp only [uncurry,bind_ok]
  obtain ⟨ls, hls, hll⟩ := hC.later
  have hzn := nodup_lt_length hzs.2.1 hzl
  have hln := nodup_lt_length hls.2.1 fun i hi => by
    obtain ⟨_, h, -⟩ := hll i hi
    exact (List.getElem?_eq_some_iff.mp h).1
  unfold eval.query.table.IdSet.try_insert_all
  refine spec_bind (idSet_insert_all_loop_spec (xs := ls) (i := 0#usize)
    (by simpa [idUnion] using hls) hzs (by omega) (by simp) false (by simp)) ?_
  rintro ⟨r2,is,⟨⟩⟩ ⟨hr2,his⟩
  dsimp only at hr2 his ⊢
  subst r2
  simp only [uncurry,bind_ok]
  have hisl : ∀ i ∈ idUnion ls zs, ∃ ρ, ps[i]? = some ρ ∧ Late.GoodP w c.ann ρ := fun i hi => by
    rcases mem_idUnion.mp hi with hi | hi
    · exact hll i hi
    · have hρ := List.getElem?_eq_getElem (hzl i hi)
      exact ⟨_, hρ, (hS.fam.ranked.read A.good
        ((hex.reads _).mpr (Or.inl ((hrd _).mpr ⟨i, hρ, (hzm i).mp hi⟩)))).1⟩
  obtain ⟨M1, A1⟩ := A.later his hisl (by rw [hls.1]; exact List.prefix_append _ _)
    fun i hi => (mem_idUnion.mp hi).imp (fun h => by rw [hls.1]; exact h) fun hi => by
      have hρ := List.getElem?_eq_getElem (hzl i hi)
      exact ⟨_, hρ, Late.within_read hS.fam.ranked A.good
        ((hex.reads _).mpr (Or.inl ((hrd _).mpr ⟨i, hρ, (hzm i).mp hi⟩)))⟩
  have hcov : ∀ ρ, Late.MayRead' w π ρ → InLater { W with later := is } ps ρ := by
    intro ρ hρ
    have hm := ((hex.reads ρ).mp hρ).resolve_right fun h => h.1 hcut
    obtain ⟨i, hi, h⟩ := (hrd ρ).mp hm
    refine ⟨i, hi, ?_⟩
    show i ∈ is.items.val.map (·.val)
    rw [his.1]
    exact mem_idUnion.mpr (Or.inr ((hzm i).mpr h))
  refine spec_bind (placeTable_place_spec hC.table A.at_) ?_
  rintro pi' ⟨hpi', -⟩
  refine spec_bind (late_list_spec hC.nodesEq A.known.wf hpi') ?_
  intro o ho
  rcases ho with ⟨rfl, hnone⟩ | ⟨lp, ρl, rfl, hsome, hlp⟩
  · simp only
    obtain ⟨rp, hrp, hj⟩ := judge_spec A hcut (hpost hcut) hr
    rw [vec_index_ok hrp, bind_ok]
    refine spec_bind hj ?_
    rintro b1 ⟨hb1, hb2⟩
    cases b1 with
    | true =>
      simp only [↓reduceIte, spec_ok]
      exact ⟨ps, 0, M1, A1.known, fun h => absurd hcut h, fun _ => ⟨hcov, by simp [hnone],
        Or.inl ⟨rfl, hb1 rfl⟩⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨ps, 0, M1, A1.known, fun h => absurd hcut h, fun _ => ⟨hcov, by simp [hnone],
        Or.inr ⟨rfl, hb2 rfl⟩⟩⟩
  · simp only
    rw [WorldStorage.try_rule_eq,Std.bind_assoc]
    refine spec_bind (rule_id_spec A1 hlp) ?_
    rintro ⟨r1, W1⟩ hr1
    simp only [uncurry,bind_ok]
    cases r1 with
    | Err h =>
      simp only [bind_ok, from_halt, spec_ok]
      exact (hr1.err (Q' := fun _ _ => True)).after M1
    | Ok val =>
      simp only [bind_ok]
      obtain ⟨ps1, n, M2, K2, hval⟩ := hr1
      dsimp only at M2 K2 hval
      have A2 := A1.next M2 K2
      obtain ⟨ls1, hls1, hll1⟩ := K2.core.later
      have hln1 := nodup_lt_length hls1.2.1 fun i hi => by
        obtain ⟨_, h, -⟩ := hll1 i hi
        exact (List.getElem?_eq_some_iff.mp h).1
      have hroom1 := K2.core.placesRoom
      simp only [Lemma_irEvalQueryWorldRecordBuffer.schedule, Std.bind_assoc]
      refine spec_bind (idSet_insert_spec hls1 val (by omega)) ?_
      rintro ⟨b', is1⟩ ⟨-, his1⟩
      dsimp only at his1 ⊢
      simp only [uncurry,bind_ok]
      have hmem : ∀ x, x ∈ (if val.val ∈ ls1 then ls1 else ls1 ++ [val.val]) ↔
          x ∈ ls1 ∨ x = val.val := by
        intro x
        split
        · rename_i h
          exact ⟨Or.inl, fun h' => h'.elim (fun h => h) fun h' => h' ▸ h⟩
        · simp
      obtain ⟨M3, A3⟩ := A2.later his1
        (fun i hi => ((hmem i).mp hi).elim (hll1 i) fun h => ⟨ρl, h ▸ hval, lateList_good hS.fam A.good hsome⟩) (by
          rw [hls1.1]
          split
          · exact List.prefix_refl _
          · exact List.prefix_append _ _)
        fun i hi => ((hmem i).mp hi).imp (fun h => by rw [hls1.1]; exact h) fun h =>
          ⟨ρl, by rw [h]; exact hval, lateList_within hsome⟩
      have hch : W1.changed = W.changed := M2.step.changed
      have hlater : ∀ ρ, lateList? π = some ρ → InLater { W1 with later := is1 } ps1 ρ := by
        intro ρ hρ
        rw [hsome] at hρ
        cases hρ
        refine ⟨val.val, hval, ?_⟩
        show _ ∈ is1.items.val.map (·.val)
        rw [his1.1]
        exact (hmem _).mpr (Or.inr rfl)
      have hcov1 : ∀ ρ, Late.MayRead' w π ρ → InLater { W1 with later := is1 } ps1 ρ :=
        fun ρ hρ => ((hcov ρ hρ).move M2).move M3
      obtain ⟨m, M⟩ : ∃ m, Move nodes c w id.val W heap ps { W1 with later := is1 } heap ps1 m :=
        ⟨_, (M1.trans M2).trans M3⟩
      have hr2 : ExactRec nodes heap ps1 W1.ways w π r := by
        obtain ⟨a, h⟩ := hr
        exact ⟨a, RecAt.mono M.step.heap M.step.places hC.ways A3.known.core.ways M.step.ways h⟩
      obtain ⟨rp, hrp, hj⟩ := judge_spec A3 hcut (hpost hcut) hr2
      change W1.prev.val[id.val]? = some rp at hrp
      change (do
        let r2 ← alloc.vec.Vec.index _ W1.prev id
        _) ⦃ _ ⦄
      rw [vec_index_ok hrp, bind_ok]
      refine spec_bind hj ?_
      rintro b1 ⟨hb1, hb2⟩
      cases b1 with
      | true =>
        simp only [↓reduceIte, spec_ok]
        refine ⟨ps1, m, ?_, ?_, fun h => absurd hcut h, fun _ => ⟨hcov1, hlater,
          Or.inl ⟨hch, hb1 rfl⟩⟩⟩
        · rw [← hch]; exact M
        · rw [← hch]; exact A3.known
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨ps1, m, ?_, ?_, fun h => absurd hcut h, fun _ => ⟨hcov1, hlater,
          Or.inr ⟨rfl, hb2 rfl⟩⟩⟩
        · rw [← hch]; exact M
        · rw [← hch]; exact A3.known

end Lemma.Link.WorldEnsure
