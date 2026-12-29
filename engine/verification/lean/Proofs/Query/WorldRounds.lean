module

public import Proofs.Query.WorldEnsure

/-! **The rounds of `World::ensure`** (`world.rs`). In the world of the requests that widen the request
one round is enough. Over the requests that a plan may accept, a round whose late reads take something
new is followed by another one, in the world whose table holds what the round found (`open_round`,
`Late.Settled.next`). The weight of the places of the table grows with every such round (`total_lt`) and
is bounded (`total_le`), so the rounds end. After the last one the table holds what the round finds of
every finished place (`calm_finish`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.NeedStackSpec
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
open Lemma.Link.WorldId (from_err world_id_core getElem?_rep_false)
open Lemma.Ir.RecordJoin

variable {nodes : List ir.program.Node} {c : Ctx} {n : Nat} {w : Late.World} {C : Place → Prop}

/-! ## The table of a world -/

/-- **The table of the world `w`** over the places `C` finished before the rounds: a world with late
reads is that of a round whose table is settled over `C`. -/
def Calm (c : Ctx) (n : Nat) (w : Late.World) (C : Place → Prop) : Prop :=
  w.cut → ∃ O E, w = Late.round c n O E ∧ Late.Settled c n O E C

/-- The finished places. -/
def Done (W : eval.query.world.World) (ps : List Place) (ρ : Place) : Prop :=
  ∃ i : Nat, ps[i]? = some ρ ∧ W.finished.val[i]? = some true

theorem Calm.again (hC : Calm c n w C) : Again w := by
  intro hc π
  obtain ⟨O, E, rfl, T⟩ := hC hc
  exact ⟨fun o => T.post, fun t => T.postElem⟩

/-- **The end of the rounds**: a round over the places `C` that found nothing new and finished every
place read late. -/
theorem calm_finish (hC : Calm c n w C) {W : eval.query.world.World} {ps : List Place}
    (K : Making c w C W ps) (hch : W.changed = false)
    (hl : ∀ i ∈ W.later.items.val.map (·.val), W.finished.val[i]? = some true) :
    Calm c n w (Done W ps) := by
  intro hc
  obtain ⟨O, E, rfl, T⟩ := hC hc
  refine ⟨O, E, rfl, ?_⟩
  have old : ∀ ρ, C ρ → Done W ps ρ := fun ρ h => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (K.old ρ h)
    exact ⟨i, hi, (K.flags i ρ hi).mpr (Or.inl h)⟩
  have later : ∀ ρ, InLater W ps ρ → Done W ps ρ := fun ρ ⟨i, h1, h2⟩ => ⟨i, h1, hl i h2⟩
  have split : ∀ ρ, Done W ps ρ → C ρ ∨ (Late.GoodP (Late.round c n O E) c.ann ρ ∧
      Covered (Late.round c n O E) W ps ρ ∧ CalmAt (Late.round c n O E) ρ) := by
    rintro ρ ⟨i, hi, hf⟩
    refine ((K.flags i ρ hi).mp hf).imp_right fun h => ?_
    obtain ⟨ρ', h1, -, h3, h4, h5⟩ := K.made i h
    rw [hi] at h1
    cases h1
    exact ⟨h3, h4 hc, h5 hc hch⟩
  refine T.finish ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
  · intro ρ h
    exact (split ρ h).elim T.closed.good fun h => h.1
  · intro ρ σ h hr
    exact (split ρ h).elim (fun h => old _ (T.closed.read h hr)) fun h => later _ (h.2.1.read σ hr)
  · intro Φ k l Ψ op h hk
    refine (split _ h).elim (fun h => old _ (T.closed.list h hk)) fun h => later _ (h.2.1.list _ ?_)
    simp [lateList?, Expr.picksFrom?, elemList?, hk]
  · intro Φ k l Ψ op e Ψ' h hk he
    refine (split _ h).elim (fun h => old _ (T.closed.element h hk he)) fun h =>
      later _ (h.2.1.late _ (Or.inl ⟨⟨Ψ, l⟩, ?_, he⟩))
    simp [elemList?, hk]
  · intro Φ x l h hx
    refine (split _ h).elim (fun h => old _ (T.closed.pickList h hx)) fun h => later _ (h.2.1.list _ ?_)
    simp [lateList?, hx]
  · intro Φ x l e Ψ h hx hp he
    exact (split _ h).elim (fun h => old _ (T.closed.pick h hx hp he)) fun h =>
      later _ (h.2.1.late _ (Or.inr (Or.inl ⟨l, hx, hp, he⟩)))
  · intro Φ e l ds ty j D m h hp hj hpath hD hm
    exact (split _ h).elim (fun h => old _ (T.closed.member h hp hj hpath hD hm)) fun h =>
      later _ (h.2.1.late _ (Or.inr (Or.inr ⟨e, l, ds, ty, j, rfl, hp, hj, hpath,
        memberPlace?_iff.mpr ⟨D, m, hD, hm, rfl⟩⟩)))
  · intro ρ j h hm
    exact (split ρ h).elim (fun h => T.out h hm) fun h => h.2.2.1 j hm
  · intro ρ t h hm
    exact (split ρ h).elim (fun h => T.elem h hm) fun h => h.2.2.2 t hm

/-! ## The weight of a world -/

/-- The weight of the places `ps` in the table of `w`, with the bound `U` of the size of a record. -/
noncomputable def total (U : Nat) (w : Late.World) (ps : List Place) : Nat :=
  (ps.map fun π => Late.wt U (w.out π) (w.elem π)).sum

theorem total_prefix {U : Nat} {ps ps' : List Place} (h : ps <+: ps') : total U w ps ≤ total U w ps' := by
  obtain ⟨qs, rfl⟩ := h
  simp [total]

/-- What the table of `w` holds of the places `ps` is at most `U` outcomes and `T` elements each. -/
def Below' (U T : Nat) (w : Late.World) (ps : List Place) : Prop :=
  ∀ π ∈ ps, ∃ a, LateRep w π a ∧ a.rep.size ≤ U ∧ a.elems.length ≤ T

/-- The record of the round before of a place of the table. -/
theorem prev_late {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldCore nodes c w W heap ps) (hc : w.cut) : Below' Usize.max Usize.max w ps := by
  intro π hπ
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hπ
  have hil : i < W.prev.val.length := by
    rw [hW.prevLen]; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨a, -, h1, -, h2⟩ := hW.prev i π _ hi (List.getElem?_eq_getElem hil)
  refine ⟨a, h1 hc, ?_⟩
  unfold QueryTable.recSize ARec.size at h2
  omega

/-- What the table holds of more places, of which it held nothing before. -/
theorem Below'.more {U T : Nat} {ps ps' : List Place} (h : Below' U T w ps) (hn : ∀ π, π ∉ ps → ∀ o, ¬ w.out π o)
    (he : ∀ π t, w.elem π t → ∃ o, w.out π o) : Below' U T w ps' := by
  intro π _
  by_cases hπ : π ∈ ps
  · exact h π hπ
  · exact ⟨noRec, lateRep_empty (hn π hπ) (he π), Nat.zero_le _, Nat.zero_le _⟩

theorem total_le {U T : Nat} {ps : List Place} (h : Below' U T w ps) :
    total U w ps ≤ ps.length * (4 * U + 5 + T) := by
  have h : ∀ x ∈ ps.map (fun π => Late.wt U (w.out π) (w.elem π)), x ≤ 4 * U + 5 + T := by
    intro x hx
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a, ⟨h1, h2, -⟩, h3, h4⟩ := h π hπ
    exact (Late.wt_le h1 (fun t ht => ((h2 t).mp ht).2) h3).trans (by omega)
  have := List.sum_le_length_nsmul _ _ h
  rwa [List.length_map, smul_eq_mul] at this

/-- **The weight grows** from the world `w` of a round to the world `w'` of the next one, when the
round found something new. -/
theorem total_lt {U T : Nat} {w' : Late.World} {ps : List Place} (hb : Below' U T w ps)
    (hb' : ∀ π ∈ ps, ∃ a, LateRep w' π a) (ho : ∀ π o, w.out π o → w'.out π o)
    (he : ∀ π t, w.elem π t → w'.elem π t) {ρ : Place} (hρ : ρ ∈ ps)
    (h1 : ∀ o, w'.out ρ o ↔ Late.MayOut w ρ o) (h2 : ∀ t, w'.elem ρ t ↔ Late.ElemFrom w ρ t)
    (hg : GrewAt w ρ) : total U w ps < total U w' ps := by
  refine List.sum_lt_sum _ _ (fun π hπ => ?_) ⟨ρ, hρ, ?_⟩
  · obtain ⟨a, ⟨a1, -, -⟩, a3, -⟩ := hb π hπ
    obtain ⟨b, b1, b2, -⟩ := hb' π hπ
    exact (Late.wt_grows (ho π) (he π) a1 b1 (fun t ht => ((b2 t).mp ht).2) a3).1
  · have e1 : w'.out ρ = Late.MayOut w ρ := funext fun o => propext (h1 o)
    have e2 : w'.elem ρ = Late.ElemFrom w ρ := funext fun t => propext (h2 t)
    obtain ⟨a, ⟨a1, -, -⟩, a3, -⟩ := hb ρ hρ
    rw [e1, e2]
    exact hg U a.rep a1 a3

/-! ## The world of the next round -/

/-- **`World::open_round`**: the records made become those of the round before, their places are not
finished any more, and they are among the places read late. -/
theorem open_round_spec {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldCore nodes c w W heap ps) (K : Making c w C W ps) :
    w.cut → eval.query.world.World.open_round Lemma_irEvalQueryWorldRoundBuffer W () ⦃ r => r.1 = .Ok () ∧
      ∃ fin prev later, r.2.1 = { W with finished := fin, prev := prev, later := later } ∧
        fin.val.length = ps.length ∧ prev.val.length = ps.length ∧
        (∀ (i : Nat) (ρ : Place), ps[i]? = some ρ → (fin.val[i]? = some true ↔ C ρ)) ∧
        (∀ (i : Nat) (ρ : Place) (r : eval.query.table.Record), ps[i]? = some ρ →
          prev.val[i]? = some r →
          (i ∈ W.made.val.map (·.val) ∧ ∃ a, RecAt nodes heap ps W.ways w ρ r a) ∨
            (i ∉ W.made.val.map (·.val) ∧ W.prev.val[i]? = some r)) ∧
        (∃ xs, IdSetRep later xs ∧ ∀ i ∈ xs, ∃ ρ, ps[i]? = some ρ ∧ Late.GoodP w c.ann ρ) ∧
        ∀ i ∈ W.later.items.val.map (·.val), i ∈ later.items.val.map (·.val) ⦄ := by
  have hbig := usize_big
  intro cut
  unfold eval.query.world.World.open_round
  refine spec_bind (Pₘ := fun x : core.result.Result Unit eval.storage.Stop × alloc.vec.Vec Bool × alloc.vec.Vec eval.query.table.Record ×
      eval.query.table.IdSet × Unit => x.1 = .Ok () ∧
      x.2.1.val.length = ps.length ∧ x.2.2.1.val.length = ps.length ∧
      (∀ (i : Nat) (ρ : Place), ps[i]? = some ρ → (x.2.1.val[i]? = some true ↔ C ρ)) ∧
      (∀ (i : Nat) (ρ : Place) (r : eval.query.table.Record), ps[i]? = some ρ →
        x.2.2.1.val[i]? = some r →
        (i ∈ W.made.val.map (·.val) ∧ ∃ a, RecAt nodes heap ps W.ways w ρ r a) ∨
          (i ∉ W.made.val.map (·.val) ∧ W.prev.val[i]? = some r)) ∧
      (∃ xs, IdSetRep x.2.2.2.1 xs ∧ ∀ i ∈ xs, ∃ ρ, ps[i]? = some ρ ∧ Late.GoodP w c.ann ρ) ∧
      ∀ i ∈ W.later.items.val.map (·.val), i ∈ x.2.2.2.1.items.val.map (·.val)) ?_ ?_
  swap
  · rintro ⟨r,v,v1,is,⟨⟩⟩ ⟨hr,h1,h2,h3,h4,h5,h6⟩
    dsimp only at hr
    subst r
    simp only [uncurry, spec_ok]
    exact ⟨trivial,v, v1, is, rfl, h1, h2, h3, h4, h5, h6⟩
  unfold eval.query.world.World.open_round_loop
  have hml := K.length
  have hroom := hW.placesRoom
  apply loop.spec_decr_nat
    (measure := fun x : alloc.vec.Vec Bool × alloc.vec.Vec eval.query.table.Record ×
      eval.query.table.IdSet × Unit × Usize => W.made.val.length - x.2.2.2.2.val)
    (inv := fun x => x.2.2.2.2.val ≤ W.made.val.length ∧
      x.1.val.length = ps.length ∧ x.2.1.val.length = ps.length ∧
      (∀ (i : Nat) (ρ : Place), ps[i]? = some ρ → (x.1.val[i]? = some true ↔
        C ρ ∨ i ∈ (W.made.val.map (·.val)).drop x.2.2.2.2.val)) ∧
      (∀ (i : Nat) (ρ : Place) (r : eval.query.table.Record), ps[i]? = some ρ →
        x.2.1.val[i]? = some r →
        (i ∈ (W.made.val.map (·.val)).take x.2.2.2.2.val ∧ ∃ a, RecAt nodes heap ps W.ways w ρ r a) ∨
          (i ∉ (W.made.val.map (·.val)).take x.2.2.2.2.val ∧ W.prev.val[i]? = some r)) ∧
      (∃ xs, IdSetRep x.2.2.1 xs ∧ ∀ i ∈ xs, ∃ ρ, ps[i]? = some ρ ∧ Late.GoodP w c.ann ρ) ∧
      ∀ i ∈ W.later.items.val.map (·.val), i ∈ x.2.2.1.items.val.map (·.val))
  swap
  · refine ⟨by simp, hW.finishedLen, hW.prevLen, fun i ρ hi => ?_, fun i ρ r hi hr => ?_, hW.later,
      fun _ h => h⟩
    · simpa using K.flags i ρ hi
    · exact Or.inr ⟨by simp, hr⟩
  rintro ⟨v3, v4, is1, ⟨⟩, i1⟩ ⟨hi1, hl3, hl4, hfl, hpr, ⟨xs, hxs, hxg⟩, hsub⟩
  dsimp only at hi1 hl3 hl4 hfl hpr hxs hsub ⊢
  unfold eval.query.world.World.open_round_loop.body
  dsimp only
  by_cases hk : i1.val < W.made.val.length
  swap
  · have hlt : ¬ i1 < alloc.vec.Vec.len W.made := hk
    simp only [hlt, ↓reduceIte, spec_ok]
    have hd : (W.made.val.map (·.val)).drop i1.val = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_map]; omega)
    have ht : (W.made.val.map (·.val)).take i1.val = W.made.val.map (·.val) :=
      List.take_of_length_le (by rw [List.length_map]; omega)
    refine ⟨trivial,hl3, hl4, fun i ρ hi => ?_, fun i ρ r hi hr => ?_, ⟨xs, hxs, hxg⟩, hsub⟩
    · have := hfl i ρ hi
      rw [hd] at this
      simpa using this
    · have := hpr i ρ r hi hr
      rwa [ht] at this
  have hlt : i1 < alloc.vec.Vec.len W.made := hk
  simp only [hlt, ↓reduceIte]
  obtain ⟨id, hid⟩ : ∃ id, W.made.val[i1.val]? = some id := ⟨_, List.getElem?_eq_getElem hk⟩
  rw [vec_index_ok hid, bind_ok]
  have hmid : (W.made.val.map (·.val))[i1.val]? = some id.val := by rw [List.getElem?_map, hid]; rfl
  have hmem := List.mem_of_getElem? hmid
  obtain ⟨ρ0, hρ0, hnC, hg0, -, -⟩ := K.made _ hmem
  have hidl := (List.getElem?_eq_some_iff.mp hρ0).1
  have hml' : i1.val < (W.made.val.map (·.val)).length := by rw [List.length_map]; exact hk
  have hmg : (W.made.val.map (·.val))[i1.val] = id.val := by
    rw [List.getElem?_eq_getElem hml'] at hmid; exact Option.some.inj hmid
  have hdrop : (W.made.val.map (·.val)).drop i1.val =
      id.val :: (W.made.val.map (·.val)).drop (i1.val + 1) := by
    rw [List.drop_eq_getElem_cons hml', hmg]
  have htake : (W.made.val.map (·.val)).take (i1.val + 1) =
      (W.made.val.map (·.val)).take i1.val ++ [id.val] := by
    rw [List.take_succ_eq_append_getElem hml', hmg]
  have hnd := K.nodup
  rw [← List.take_append_drop i1.val (W.made.val.map (·.val)), hdrop] at hnd
  have hnd2 := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  refine spec_bind (placeTable_record_spec hW.table hidl) ?_
  intro r0 hr0
  obtain ⟨full,res,a, ha, hex, hwl, hsz⟩ := hW.records id.val ρ0 r0 hρ0
    ((K.flags _ _ hρ0).mpr (Or.inr hmem)) hr0
  obtain rfl := res.accepting cut
  simp only [Lemma_irEvalQueryWorldRecordBuffer.duplicate,Std.bind_assoc]
  refine spec_bind (record_copy_spec ha hsz) ?_
  rintro r1 ⟨h1, h2, h3⟩
  have hrec : RecAt nodes heap ps W.ways w ρ0 r1 a := by
    refine ⟨h1, hex, by rw [h3]; exact hwl, ?_⟩
    have h4 : r1.ways.items.val.length = full.ways.items.val.length := by
      simpa using congrArg List.length h3
    unfold QueryTable.recSize at hsz ⊢
    rw [h2, h4]
    exact hsz
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rw [vec_index_mut_ok (List.getElem?_eq_getElem (by rw [hl4]; exact hidl)), bind_ok]
  simp only [uncurry]
  rw [vec_index_mut_ok (List.getElem?_eq_getElem (by rw [hl3]; exact hidl)), bind_ok]
  simp only [uncurry]
  have hxn := nodup_lt_length hxs.2.1 fun i hi => by
    obtain ⟨_, h, -⟩ := hxg i hi
    exact (List.getElem?_eq_some_iff.mp h).1
  simp only [Lemma_irEvalQueryWorldRecordBuffer.schedule,Std.bind_assoc]
  refine spec_bind (idSet_insert_spec hxs id (by omega)) ?_
  rintro ⟨b, is2⟩ ⟨-, his⟩
  dsimp only at his ⊢
  simp only [uncurry,bind_ok]
  have hmx : ∀ x, x ∈ (if id.val ∈ xs then xs else xs ++ [id.val]) ↔ x ∈ xs ∨ x = id.val := by
    intro x
    split
    · rename_i h
      exact ⟨Or.inl, fun h' => h'.elim (fun h => h) fun h' => h' ▸ h⟩
    · simp
  step as ⟨i2, hi2⟩
  have hi2' : i2.val = i1.val + 1 := by simpa using hi2
  simp only [alloc.vec.Vec.set_val_eq, List.length_set]
  refine ⟨by omega, hl3, hl4, fun i ρ hi => ?_, fun i ρ r hi hr => ?_, ⟨_, his, fun i hi => ?_⟩,
    fun i hi => ?_, by omega⟩
  · rw [getElem?_set_bool (by rw [hl3]; exact hidl), hi2']
    by_cases h : id.val = i
    · subst h
      rw [hρ0] at hi
      cases hi
      simp [hnC, hnd2]
    · rw [ite_eq_right h, hfl i ρ hi, hdrop, List.mem_cons]
      simp [Ne.symm h]
  · rw [hi2', htake, List.mem_append, List.mem_singleton]
    by_cases h : id.val = i
    · subst h
      rw [List.getElem?_set_self (by rw [hl4]; exact hidl)] at hr
      cases hr
      rw [hρ0] at hi
      cases hi
      exact Or.inl ⟨Or.inr rfl, a, hrec⟩
    · rw [List.getElem?_set_ne h] at hr
      rcases hpr i ρ r hi hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr ⟨fun h' => h'.elim h1 (Ne.symm h), h2⟩
  · rcases (hmx i).mp hi with hi | rfl
    · exact hxg i hi
    · exact ⟨ρ0, hρ0, hg0⟩
  · rw [his.1]
    refine (hmx i).mpr (Or.inl ?_)
    have := hsub i hi
    rwa [hxs.1] at this

/-- **The world of the next round** for the Rust after `World::open_round`. -/
theorem next_core {O : Place → Outcome → Prop} {E : Place → Thunk → Prop}
    (hset : Setup c c.ann) (T : Late.Settled c n O E C) {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} (hW : WorldCore nodes c (Late.round c n O E) W heap ps)
    (ha : ∀ v ∈ W.asked.val, v.val = [])
    (K : Making c (Late.round c n O E) C W ps) {made : Place → Prop}
    (hmade : ∀ ρ, made ρ ↔ ∃ i ∈ W.made.val.map (·.val), ps[i]? = some ρ)
    {fin : alloc.vec.Vec Bool} {prev : alloc.vec.Vec eval.query.table.Record}
    {later : eval.query.table.IdSet} (h1 : fin.val.length = ps.length) (h2 : prev.val.length = ps.length)
    (h3 : ∀ (i : Nat) (ρ : Place), ps[i]? = some ρ → (fin.val[i]? = some true ↔ C ρ))
    (h4 : ∀ (i : Nat) (ρ : Place) (r : eval.query.table.Record), ps[i]? = some ρ →
      prev.val[i]? = some r →
      (i ∈ W.made.val.map (·.val) ∧ ∃ a, RecAt nodes heap ps W.ways (Late.round c n O E) ρ r a) ∨
        (i ∉ W.made.val.map (·.val) ∧ W.prev.val[i]? = some r))
    (h5 : ∃ xs, IdSetRep later xs ∧
      ∀ i ∈ xs, ∃ ρ, ps[i]? = some ρ ∧ Late.GoodP (Late.round c n O E) c.ann ρ) :
    WorldCore nodes c (Late.round c n ((Late.round c n O E).nextOut made) ((Late.round c n O E).nextElem made))
      { W with finished := fin, prev := prev, later := later } heap ps := by
  have hd : ∀ ρ, made ρ → ¬ C ρ := fun ρ h => by
    obtain ⟨i, hi, hρ⟩ := (hmade ρ).mp h
    obtain ⟨ρ', h1, h2, -⟩ := K.made i hi
    rw [hρ] at h1
    cases h1
    exact h2
  have R := T.table.round hset
  have hcut : (Late.round c n O E).cut := trivial
  have hnk : W.kind ≠ .Widening := fun h => by rw [hW.kind.mpr hcut] at h; cases h
  refine
    { ctx := hW.ctx, kind := ⟨fun _ => trivial, fun _ => hW.kind.mpr hcut⟩, wfCtx := hW.wfCtx
      small := hW.small, nodesEq := hW.nodesEq, table := hW.table, finishedLen := h1
      waitingLen := hW.waitingLen, prevLen := h2, askedLen := hW.askedLen, ways := hW.ways
      placesRoom := hW.placesRoom, waysRoom := hW.waysRoom, wayZero := hW.wayZero
      records := fun i π r hi hf hr => ?_, prev := fun i π r hi hr => ?_, prevNone := fun _ π hπ o => ?_
      lateElem := fun _ π t => ?_, later := h5, asked := fun i v hv p hp => ?_, paths := hW.paths
      named := fun h => absurd h hnk, walks := fun h => absurd h hnk, globals := fun h => absurd h hnk }
  · have hC := (h3 i π hi).mp hf
    obtain ⟨full,res,a, a1, a2, a3⟩ := hW.records i π r hi ((K.flags i π hi).mpr (Or.inl hC)) hr
    rcases res with ⟨own,rfl⟩ | impossible
    · exact ⟨full,.inl ⟨own,rfl⟩,a, a1, T.keep hset hd hC a2, a3⟩
    · exact (impossible.2.1 hcut).elim
  · rcases h4 i π r hi hr with ⟨hm, a, a1, a2, a3⟩ | ⟨hm, hp⟩
    · have hmπ : made π := (hmade π).mpr ⟨i, hm, hi⟩
      refine ⟨a, a1, fun _ => ⟨exact_congr (fun o => ?_) (rep_exact a2), fun t => ?_, fun t ht => ?_⟩, a3⟩
      · exact ⟨fun h => Or.inl ⟨hmπ, h⟩, fun h => h.elim (fun h => h.2) fun h => absurd hmπ h.1⟩
      · have he : Late.ElemFrom (Late.round c n O E) π t ↔ t ∈ a.elems := by
          rw [a2.elems t]; exact or_iff_left fun h => h.1 hcut
        constructor
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact ⟨(Late.elem_some R.req R.fam.changes h).imp fun _ h => Or.inl ⟨hmπ, h⟩, he.mp h⟩
          · exact absurd hmπ h
        · rintro ⟨-, h⟩
          exact Or.inl ⟨hmπ, he.mpr h⟩
      · have he := (a2.elems t).mpr (Or.inl ht)
        exact (Late.elem_some R.req R.fam.changes he).imp fun _ h => Or.inl ⟨hmπ, h⟩
    · have hmπ : ¬ made π := fun h => by
        obtain ⟨j, hj, hjπ⟩ := (hmade π).mp h
        have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hW.table.2.1).mp
          (hi.trans hjπ.symm)
        exact hm (this ▸ hj)
      obtain ⟨a, a1, a2, a3⟩ := hW.prev i π r hi hp
      obtain ⟨b1, b2, b3⟩ := a2 hcut
      have ho : ∀ o, (Late.round c n O E).out π o ↔ (Late.round c n O E).nextOut made π o := fun o =>
        ⟨fun h => Or.inr ⟨hmπ, h⟩, fun h => h.elim (fun h => absurd h.1 hmπ) fun h => h.2⟩
      have hx : (∃ o, (Late.round c n O E).out π o) ↔ ∃ o, (Late.round c n O E).nextOut made π o :=
        exists_congr ho
      refine ⟨a, a1, fun _ => ⟨exact_congr ho b1, fun t => ?_, fun t ht => hx.mp (b3 t ht)⟩, a3⟩
      refine Iff.trans ⟨fun h => h.elim (fun h => absurd h.1 hmπ) fun h => h.2,
        fun h => Or.inr ⟨hmπ, h⟩⟩ ((b2 t).trans (and_congr_left fun _ => hx))
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · obtain ⟨i, -, hi⟩ := (hmade π).mp h
      exact hπ (List.mem_of_getElem? hi)
    · exact hW.prevNone hcut π hπ o h
  · rintro (⟨hm, h⟩ | ⟨hm, h⟩)
    · exact (Late.elem_some R.req R.fam.changes h).imp fun _ h => Or.inl ⟨hm, h⟩
    · exact (hW.lateElem hcut π t h).imp fun _ h => Or.inr ⟨hm, h⟩
  · rw [ha v (List.mem_of_getElem? hv)] at hp
    cases hp

/-! ## `ensure` -/

/-- **The world `w'` of a later round** than `w`: the same one when nothing is read late, and one in
which the same places are good. -/
def Next (w w' : Late.World) : Prop :=
  (¬ w.cut → w' = w) ∧ (w.cut → w'.cut) ∧ ∀ (A : Annotations) (π : Place), Late.GoodP w A π →
    Late.GoodP w' A π

/-- The table of `w'` holds what that of `w` does, and what the round `w` finds of the places `made`. -/
structure Grown (w w' : Late.World) (made : Place → Prop) : Prop where
  ctx : w'.ctx = w.ctx
  changes : ∀ π, w'.Changes π ↔ w.Changes π
  mayOut : ∀ {π o}, Late.MayOut w π o → Late.MayOut w' π o
  out : ∀ {π o}, w'.out π o → w.out π o ∨ (made π ∧ Late.MayOut w π o)
  elem : ∀ {π t}, w'.elem π t → w.elem π t ∨ (made π ∧ Late.ElemFrom w π t)

theorem Next.refl (w : Late.World) : Next w w := ⟨fun _ => rfl, fun h => h, fun _ _ h => h⟩

theorem Next.trans {w w' w'' : Late.World} (a : Next w w') (b : Next w' w'') : Next w w'' := by
  refine ⟨fun h => ?_, fun h => b.2.1 (a.2.1 h), fun A π h => b.2.2 A π (a.2.2 A π h)⟩
  have e := a.1 h
  subst e
  exact b.1 h

/-- The world at the start of a round. -/
theorem round_start {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c w W heap ps)
    (hfl : ∀ (i : Nat) (ρ : Place), ps[i]? = some ρ → (W.finished.val[i]? = some true ↔ C ρ))
    (hold : ∀ ρ, C ρ → ρ ∈ ps) :
    RoundRep nodes c w C { W with changed := false, made := alloc.vec.Vec.new Usize } heap ps [] ∧
      Asked nodes { W with changed := false, made := alloc.vec.Vec.new Usize } heap ps [] [] := by
  have hK0 : Making c w C { W with changed := false, made := alloc.vec.Vec.new Usize } ps := by
    refine ⟨fun i ρ hi => ?_, hold, ?_, ?_, fun h => by cases h⟩
    · simpa [alloc.vec.Vec.new] using hfl i ρ hi
    · simp [alloc.vec.Vec.new]
    · simp [alloc.vec.Vec.new]
  exact ⟨
    { core := { hW.toWorldCore with }
      stack := hW.idle.2.1
      wanted := hW.idle.2.2.1
      making := hK0
      todo := fun i hi => by cases hi
      waits := fun i hi => by
        have := hW.idle.1 _ (List.mem_of_getElem? hi)
        cases this
      chain := .nil }, fun i v hv => by simp [hW.idle.2.2.2 v (List.mem_of_getElem? hv)]⟩

/-- **`World::ensure_round`**: the record of every place read late, and the world of the next round when
the round found something new. -/
theorem ensure_round_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c w W heap ps) (hC : Calm c n w C)
    (hfl : ∀ (i : Nat) (ρ : Place), ps[i]? = some ρ → (W.finished.val[i]? = some true ↔ C ρ))
    (hold : ∀ ρ, C ρ → ρ ∈ ps) (hwf : WfHeap nodes heap) :
    eval.query.world.World.ensure_round Lemma_irEvalQueryWorldRoundBuffer W heap () ⦃ r => match r.1 with
      | .Ok more => ∃ w' ps', Stage c w' ∧ Next w w' ∧
          WorldRep nodes c w' r.2.1 r.2.2.1 ps' ∧ HStep nodes W heap ps r.2.1 r.2.2.1 ps' ∧
          (∀ i ∈ W.later.items.val.map (·.val), i ∈ r.2.1.later.items.val.map (·.val)) ∧
          (more = false → w' = w ∧ Calm c n w' (Done r.2.1 ps') ∧
            ∀ i ∈ r.2.1.later.items.val.map (·.val), r.2.1.finished.val[i]? = some true) ∧
          (more = true → w.cut ∧ Calm c n w' C ∧ (∀ ρ, C ρ → ρ ∈ ps') ∧
            (∀ (i : Nat) (ρ : Place), ps'[i]? = some ρ → (r.2.1.finished.val[i]? = some true ↔ C ρ)) ∧
            (∀ U T, Below' U T w ps → total U w ps < total U w' ps') ∧
            Grown w w' fun ρ => ∃ i ∈ r.2.1.made.val.map (·.val), ps'[i]? = some ρ)
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.world.World.ensure_round
  obtain ⟨R0, hask0⟩ := round_start hW hfl hold
  refine spec_bind (round_places_spec hS hrep hδ hC.again R0 hask0 hwf) ?_
  rintro ⟨r, W1, heap1,⟨⟩⟩ hr
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact hr
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨ps1, R1, hask1, hst, hfin⟩ := hr
  dsimp only at R1 hask1 hst hfin
  have hidle : (∀ b ∈ W1.waiting.val, b = false) ∧ StackRep W1.stack [] ∧ W1.wanted.val = [] ∧
      ∀ v ∈ W1.asked.val, v.val = [] := by
    refine ⟨fun b hb => ?_, R1.stack, R1.wanted, fun v hv => ?_⟩
    · cases b with
      | false => rfl
      | true =>
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
        have := R1.waits j hj
        cases this
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
      by_contra h
      have := R1.waits j ((hask1 j v hj).2.1 h)
      cases this
  have hH : HStep nodes W heap ps W1 heap1 ps1 :=
    ⟨hst.heap, hst.wf, hst.ctx, hst.kind, hst.places, hst.ways, hst.finished⟩
  cases hch : W1.changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact ⟨w, ps1, hS, .refl w, { R1.core with idle := hidle }, hH,
      fun i hi => hst.later.subset hi, fun _ => ⟨rfl, calm_finish hC R1.making hch hfin, hfin⟩,
      fun h => by cases h⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨hcut, i0, hi0, ρ0, hρ0, hgrew⟩ := R1.making.grew hch
    obtain ⟨O, E, rfl, T⟩ := hC hcut
    refine spec_bind (open_round_spec R1.core R1.making hcut) ?_
    rintro ⟨r2,W2,⟨⟩⟩ ⟨hr2,fin,prev,later,hW2,h1,h2,h3,h4,h5,h6⟩
    dsimp only at hr2 hW2
    subst r2 W2
    simp only [uncurry,bind_ok,spec_ok]
    set made : Place → Prop := fun ρ => ∃ i ∈ W1.made.val.map (·.val), ps1[i]? = some ρ with hmade
    have hd : ∀ ρ, made ρ → ¬ C ρ := fun ρ ⟨i, hi, hρ⟩ => by
      obtain ⟨ρ', a1, a2, -⟩ := R1.making.made i hi
      rw [hρ] at a1
      cases a1
      exact a2
    have hcore := next_core hS.setup T R1.core hidle.2.2.2 R1.making (made := made) (fun _ => Iff.rfl) h1 h2 h3 h4 h5
    have hreq : c.req = fun _ => none := funext fun k => hS.req hcut k
    have T' := T.next hS.setup hd
    have hm0 : made ρ0 := ⟨i0, hi0, hρ0⟩
    have W' := T.within made
    refine ⟨_, ps1, stage_round hS.setup hreq T'.table,
      ⟨fun h => absurd hcut h, fun _ => trivial, fun _ _ h => h⟩,
      { hcore with idle := hidle }, ⟨hst.heap, hst.wf, hst.ctx, hst.kind, hst.places, hst.ways,
        fun i hi => ?_⟩, fun i hi => h6 i (hst.later.subset hi), fun h => (by cases h),
      fun _ => ⟨hcut, fun _ => ⟨_, _, rfl, T'⟩, R1.making.old, h3, fun U T hb => ?_,
        ⟨rfl, fun _ => Iff.rfl, fun h => Late.MayOut.mono W' h, fun h => ?_, fun h => ?_⟩⟩⟩
    · have hil : i < ps.length := by
        rw [← hW.finishedLen]; exact (List.getElem?_eq_some_iff.mp hi).1
      have hρ := List.getElem?_eq_getElem hil
      exact (h3 i _ (QueryWays.pre_get hst.places hρ)).mpr ((hfl i _ hρ).mp hi)
    · refine (total_prefix hst.places).trans_lt (total_lt (hb.more (hW.prevNone hcut) (hW.lateElem hcut))
        (fun π hπ => (prev_late hcore trivial π hπ).imp fun _ h => h.1)
        (fun π o h => W'.out h) (fun π t h => W'.elem h) (List.mem_of_getElem? hρ0) (fun o => ?_)
        (fun t => ?_) hgrew)
      · exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd hm0 h.1, fun h => Or.inl ⟨hm0, h⟩⟩
      · exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd hm0 h.1, fun h => Or.inl ⟨hm0, h⟩⟩
    · exact h.symm.imp (fun h => h.2) fun h => h
    · exact h.symm.imp (fun h => h.2) fun h => h

/-- **`World::id`** between two calls: the place is in the table, and the same places are finished. -/
theorem world_id_rep {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c w W heap ps) (hwf : WfHeap nodes heap)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ) :
    eval.query.world.World.id W p ⦃ r => ∃ ps', WorldRep nodes c w r.2 heap ps' ∧
      HStep nodes W heap ps r.2 heap ps' ∧ Done r.2 ps' = Done W ps ∧ match r.1 with
      | .Ok i => ps'[i.val]? = some ρ
      | .Err s => s = .Index ⦄ := by
  refine spec_mono (world_id_core hW.toWorldCore hp) ?_
  rintro ⟨r, W1⟩ ⟨ps1, added, hpre, hlen, hW1, he, hf, hwt, -, hask, -, hr⟩
  dsimp only at hW1 he hf hwt hr ⊢
  have hidle : (∀ b ∈ W1.waiting.val, b = false) ∧ StackRep W1.stack [] ∧ W1.wanted.val = [] ∧
      ∀ v ∈ W1.asked.val, v.val = [] :=
    ⟨fun b hb => by
      rw [hwt] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hW.idle.1 b hb
      · exact (List.mem_replicate.mp hb).2, by rw [he]; exact hW.idle.2.1,
      by rw [he]; exact hW.idle.2.2.1, fun v hv => by
        rw [hask] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact hW.idle.2.2.2 v hv
        · rw [(List.mem_replicate.mp hv).2]; simp [alloc.vec.Vec.new]⟩
  have hst1 : HStep nodes W heap ps W1 heap ps1 :=
    ⟨heapExtends_refl _, hwf, by rw [he], by rw [he], hpre, by rw [he],
      fun i hi => by rw [hf]; exact getElem?_app_false hi⟩
  refine ⟨ps1, { hW1 with idle := hidle }, hst1, ?_, hr⟩
  funext σ
  refine propext ⟨fun ⟨i, h1, h2⟩ => ?_, fun ⟨i, h1, h2⟩ => ⟨i, QueryWays.pre_get hpre h1,
    hst1.finished i h2⟩⟩
  rw [hf] at h2
  obtain ⟨hl, h2⟩ := getElem?_rep_false h2
  exact ⟨i, QueryWays.pre_get_lt hpre (by rw [← hW.finishedLen]; exact hl) h1, h2⟩

/-- **`World::ensure`** of a good place: its id, with its record finished, or a stop for the indices.
The world `w'` after it is the same one when nothing is read late, and otherwise that of the last
round, whose table holds what the round finds of every finished place (`Calm`). -/
theorem ensure_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c w W heap ps) (hC : Calm c n w (Done W ps)) (hwf : WfHeap nodes heap)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ) (hg : Late.GoodP w c.ann ρ) :
    eval.query.world.World.ensure W heap p ⦃ r => match r.1 with
      | .Ok id => ∃ w' ps', Stage c w' ∧ Next w w' ∧ WorldRep nodes c w' r.2.1 r.2.2 ps' ∧
          Calm c n w' (Done r.2.1 ps') ∧ HStep nodes W heap ps r.2.1 r.2.2 ps' ∧
          ps'[id.val]? = some ρ ∧ r.2.1.finished.val[id.val]? = some true
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.world.World.ensure
  refine spec_bind (Pₘ := fun r => match r.1 with
      | .Ok id => ∃ w' ps', Stage c w' ∧ Next w w' ∧ WorldRep nodes c w' r.2.1 r.2.2.1 ps' ∧
          Calm c n w' (Done r.2.1 ps') ∧ HStep nodes W heap ps r.2.1 r.2.2.1 ps' ∧
          ps'[id.val]? = some ρ ∧ r.2.1.finished.val[id.val]? = some true
      | .Err s => s = .Index) ?_ ?_
  swap
  · rintro ⟨r,t,g,⟨⟩⟩ h
    simpa only [uncurry,spec_ok] using h
  unfold eval.query.world.World.try_ensure
  rw [WorldStorage.try_id_eq,Std.bind_assoc]
  refine spec_bind (world_id_rep hW hwf hp) ?_
  rintro ⟨r, W1⟩ ⟨ps1, hW1, hst1, hdone, hr⟩
  dsimp only at hW1 hst1 hdone hr
  simp only [uncurry,bind_ok]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact hr
  | Ok id =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  dsimp only at hr
  have hC1 : Calm c n w (Done W1 ps1) := by rw [hdone]; exact hC
  have hil : id.val < W1.finished.val.length := by
    rw [hW1.finishedLen]; exact (List.getElem?_eq_some_iff.mp hr).1
  rw [vec_index_ok (List.getElem?_eq_getElem hil), bind_ok]
  cases hb : W1.finished.val[id.val] with
  | true =>
    simp only [↓reduceIte, spec_ok]
    exact ⟨w, ps1, hS, .refl w, hW1, hC1, hst1, hr,
      by rw [List.getElem?_eq_getElem hil, hb]⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine spec_bind (top_spec hW1.idle.2.1) ?_
  intro o ho
  have ho' : o = none := by simpa using ho
  subst ho'
  simp only [core.option.Option.is_some, Option.isSome_none, massert, Bool.false_eq_true,
    not_false_eq_true, ↓reduceIte, bind_ok]
  rw [direct_new_ids,Std.bind_assoc]
  refine spec_bind idSet_new_spec ?_
  intro is his
  simp only [uncurry,bind_ok,
    Lemma_irEvalQueryWorldRecordBuffer.schedule,Std.bind_assoc]
  have hbig := usize_big
  refine spec_bind (idSet_insert_spec his id (by simp; omega)) ?_
  rintro ⟨b, is1⟩ ⟨-, his1⟩
  dsimp only at his1 ⊢
  simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at his1
  set C0 := Done W1 ps1 with hC0
  have hW2 : WorldRep nodes c w { W1 with later := is1 } heap ps1 :=
    { hW1 with
      later := ⟨_, his1, fun i hi => ⟨ρ, by rw [List.mem_singleton.mp hi]; exact hr, hg⟩⟩ }
  unfold eval.query.world.World.try_ensure_loop
  set B := (heapRoom + 1) * (4 * Usize.max + 5 + Usize.max) with hB
  refine loop_ghost (r := fun a b : Nat => a < b) wellFounded_lt
    (fun x d => ∃ w1 ps2, Stage c w1 ∧ Next w w1 ∧ WorldRep nodes c w1 x.1 x.2.1 ps2 ∧
      HStep nodes W heap ps x.1 x.2.1 ps2 ∧ ps2[id.val]? = some ρ ∧
      ((x.2.2.2 = false ∧ d = 0 ∧ Calm c n w1 (Done x.1 ps2) ∧ x.1.finished.val[id.val]? = some true) ∨
        (x.2.2.2 = true ∧ d = 1 + (B - total Usize.max w1 ps2) ∧ Calm c n w1 C0 ∧ (∀ σ, C0 σ → σ ∈ ps2) ∧
          (∀ (i : Nat) (σ : Place), ps2[i]? = some σ → (x.1.finished.val[i]? = some true ↔ C0 σ)) ∧
          id.val ∈ x.1.later.items.val.map (·.val))))
    _ _ ?_ (1 + (B - total Usize.max w ps1)) _ ?_
  swap
  · refine ⟨w, ps1, hS, .refl w, hW2, ⟨hst1.heap, hst1.wf, hst1.ctx, hst1.kind, hst1.places, hst1.ways,
      hst1.finished⟩, hr, Or.inr ⟨rfl, rfl, hC1, fun σ ⟨i, h, _⟩ => List.mem_of_getElem? h,
      fun i σ hi => ⟨fun h => ⟨i, hi, h⟩, fun ⟨j, hj, h⟩ => ?_⟩, ?_⟩⟩
    · have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hW1.table.2.1).mp
        (hi.trans hj.symm)
      exact this ▸ h
    · show _ ∈ is1.items.val.map (·.val)
      rw [his1.1]; simp
  rintro ⟨W2, heap2, ⟨⟩, more⟩ d ⟨w1, ps2, hS1, hN, hWr, hst2, hr2, hcase⟩
  dsimp only at hWr hst2 hcase ⊢
  unfold eval.query.world.World.try_ensure_loop.body
  rcases hcase with ⟨rfl, -, hC2, hf2⟩ | ⟨rfl, rfl, hC2, hold, hfl, hin⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact ⟨w1, ps2, hS1, hN, hWr, hC2, hst2, hr2, hf2⟩
  simp only [↓reduceIte]
  refine spec_bind (ensure_round_spec hS1 hrep hδ hWr hC2 hfl hold hst2.wf) ?_
  rintro ⟨r2, W3, heap3,⟨⟩⟩ hr3
  simp only [uncurry]
  cases r2 with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact hr3
  | Ok m =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
    obtain ⟨w2, ps3, hS2, hN2, hW3, hst3, hlat, hno, hyes⟩ := hr3
    dsimp only at hW3 hst3 hlat hno hyes
    have hr3 := QueryWays.pre_get hst3.places hr2
    cases m with
    | false =>
      obtain ⟨-, hC3, hall⟩ := hno rfl
      exact ⟨0, ⟨w2, ps3, hS2, hN.trans hN2, hW3, hst2.trans hst3, hr3,
        Or.inl ⟨rfl, rfl, hC3, hall _ (hlat _ hin)⟩⟩, by omega⟩
    | true =>
      obtain ⟨hcut, hC3, hold3, hfl3, htot, -⟩ := hyes rfl
      have htot := htot _ _ (prev_late hWr.toWorldCore hcut)
      refine ⟨_, ⟨w2, ps3, hS2, hN.trans hN2, hW3, hst2.trans hst3, hr3,
        Or.inr ⟨rfl, rfl, hC3, hold3, hfl3, hlat _ hin⟩⟩, ?_⟩
      have hle := (total_le (prev_late hW3.toWorldCore (hN2.2.1 hcut))).trans
        (Nat.mul_le_mul_right _ hW3.placesRoom)
      rw [← hB] at hle
      omega

theorem try_ensure_direct (W : eval.query.world.World) (heap : eval.heap.Heap)
    (p : eval.outcome.Place) :
    W.try_ensure Lemma_irEvalQueryWorldRoundBuffer heap p () = (do
      let (r,t,h) ← W.ensure heap p
      ok (r,t,h,())) := WorldStorage.restore_three _

theorem record_eq (W : eval.query.world.World) (heap : eval.heap.Heap)
    (p : eval.outcome.Place) :
    W.record heap p = (do
      let (r, self1, heap1) ← eval.query.world.World.ensure W heap p
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ← eval.query.table.PlaceTable.record self1.table val
        let full ← WorldStorage.material self1 r1
        let r2 ← eval.query.table.Record.copy full
        ok (core.result.Result.Ok r2, self1, heap1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            eval.query.table.Record (core.convert.FromSame eval.storage.Stop)
            residual
        ok (r1, self1, heap1)) := by
  unfold eval.query.world.World.record eval.query.world.World.try_record
  rw [try_ensure_direct]
  simp only [Std.bind_assoc,uncurry,bind_ok]
  congr 1
  funext x
  rcases x with ⟨r,t,h⟩
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
    WorldStorage.copy_eq,Std.bind_assoc,uncurry,bind_ok]

/-- **`World::record`** of a good place: its exact record in the world `w'` after it (`ensure_spec`), or
a stop for the indices. -/
theorem record_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldRep nodes c w W heap ps) (hC : Calm c n w (Done W ps)) (hwf : WfHeap nodes heap)
    {p : eval.outcome.Place} {ρ : Place} (hp : PlaceRep nodes heap p ρ) (hg : Late.GoodP w c.ann ρ) :
    eval.query.world.World.record W heap p ⦃ r => match r.1 with
      | .Ok rc => ∃ w' ps' a, Stage c w' ∧ Next w w' ∧ WorldRep nodes c w' r.2.1 r.2.2 ps' ∧
          Calm c n w' (Done r.2.1 ps') ∧ HStep nodes W heap ps r.2.1 r.2.2 ps' ∧
          Done r.2.1 ps' ρ ∧
          RecordRep nodes r.2.2 ps' r.2.1.ways rc a ∧ Late.ARec.Rep w' ρ a ∧
          ∀ j ∈ rc.ways.items.val.map (·.val), j < r.2.1.ways.ways.val.length
      | .Err s => s = .Index ⦄ := by
  rw [Lemma.Link.WorldEnsure.record_eq]
  refine spec_bind (ensure_spec hS hrep hδ hW hC hwf hp hg) ?_
  rintro ⟨r, W1, heap1⟩ hr
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact hr
  | Ok id =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨w1, ps1, hS1, hN, hW1, hC1, hst, hi, hf⟩ := hr
    dsimp only at hW1 hC1 hst hi hf
    refine spec_bind (placeTable_record_spec hW1.table (List.getElem?_eq_some_iff.mp hi).1) ?_
    intro r1 hr1
    obtain ⟨full,res,a, ha, hex, hwl, hsz⟩ := hW1.records id.val ρ r1 hi hf hr1
    rw [res.material,bind_ok]
    refine spec_bind (record_copy_spec ha hsz) ?_
    rintro r2 ⟨h2, -, hwe⟩
    simp only [spec_ok]
    exact ⟨w1, ps1, a, hS1, hN, hW1, hC1, hst, ⟨id.val, hi, hf⟩, h2, hex, by rw [hwe]; exact hwl⟩

end Lemma.Link.WorldEnsure
