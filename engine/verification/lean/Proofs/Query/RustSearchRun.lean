module

public import Proofs.Query.RustSearchLoop

/-! `search` of `astep.rs` as a whole, over the tree of `LoopEnv.K`.

`search_spec`: the memo of the fixed entries is made (`search_loop0_spec`), the loop visits every
leaf (`search_loop1_spec`), and then:

- no leaf misses a place: `Ok` of what was gathered, exact for the closure of the outcomes within the
  depth limit of the done leaves, with their reads (each once) and `any`; `more` unchanged;
- some leaf misses a place: `Err` of the first place missing, the others appended to `more`
  (`search_loop2_spec`); the places missing are exactly those of the leaves, each once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.MemoSpec Lemma.Link.TableSpec Lemma.Link.QueryTable
open Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Classical

/-- **The tail of `missing`** pushed on `more` (`search_loop2`). -/
theorem search_loop2_spec (more missing : alloc.vec.Vec eval.outcome.Place)
    (hroom : more.val.length + missing.val.length ≤ Usize.max) :
    eval.query.astep.search_loop2 more missing 1#usize ⦃ m =>
      m.val = more.val ++ missing.val.drop 1 ⦄ := by
  unfold eval.query.astep.search_loop2
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.outcome.Place × Usize => missing.val.length + 1 - q.2.val)
    (inv := fun q => 1 ≤ q.2.val ∧ q.2.val ≤ max 1 missing.val.length ∧
      q.1.val = more.val ++ (missing.val.take q.2.val).drop 1)
  · rintro ⟨m, k⟩ ⟨hk1, hk, he⟩
    dsimp only at hk1 hk he ⊢
    unfold eval.query.astep.search_loop2.body
    by_cases hlt : k < alloc.vec.Vec.len missing
    · have hlt' : k.val < missing.val.length := by
        simp only [alloc.vec.Vec.len] at hlt; scalar_tac
      obtain ⟨x, hx⟩ : ∃ x, missing.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      simp only [hlt, ↓reduceIte, vec_index_ok hx, bind_ok]
      have hml : m.val.length < Usize.max := by
        rw [he]
        simp only [List.length_append, List.length_drop, List.length_take]
        omega
      obtain ⟨m1, hm1, hm1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec m x (by omega))
      rw [hm1, bind_ok]
      obtain ⟨k1, hk1', hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      rw [hk1', bind_ok, spec_ok]
      have hk1'' : k1.val = k.val + 1 := by simpa using hk1v
      dsimp only
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rw [hm1v, he, hk1'', List.take_add_one, hx]
      rw [List.drop_append_of_le_length (by simp; omega)]
      simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : missing.val.length ≤ k.val := by
        simp only [alloc.vec.Vec.len] at hlt; scalar_tac
      rw [he, List.take_of_length_le hge]
  · refine ⟨by simp, by simp, ?_⟩
    rcases missing.val with _ | ⟨x, l⟩ <;> simp

/-- What `search` gives, over the tree of `L.K` with every leaf visited. -/
def SearchPostAt (L : LoopEnv) (paid : Nat → Nat) (more : alloc.vec.Vec eval.outcome.Place) :
    (core.result.Result eval.query.astep.Gathered eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place → Prop
  | (res, heap, depths, more') =>
    HeapExtends L.heap0 heap ∧ WfHeap L.nodes heap ∧ CellsSmall heap ∧ DepthRep L.nodes heap depths ∧
    Grow L.nodes L.Ob (paid L.T) L.heap0 heap ∧
    match res with
    | .Ok g => more' = more ∧ (∀ q, ¬ Missed L.K (fun gs => Reach L.K gs ∧ (L.K gs).IsLeaf) q) ∧
        ∃ a rs any, GatheredRep L.nodes heap g a rs any ∧
          Exact (Clo (DoneOut L.K L.lim (fun gs => Reach L.K gs ∧ (L.K gs).IsLeaf))) a ∧
          (∀ ρ, ρ ∈ rs ↔ DoneRead L.K L.lim (fun gs => Reach L.K gs ∧ (L.K gs).IsLeaf) ρ) ∧
          (any = true ↔ ∃ o, DoneOut L.K L.lim (fun gs => Reach L.K gs ∧ (L.K gs).IsLeaf) o) ∧
          a.size ≤ L.T ∧ rs.length ≤ L.T * L.Cr
    | .Err q => ∃ π ms tl, PlaceRep L.nodes heap q π ∧ (π :: ms).Nodup ∧
        (∀ x, x ∈ π :: ms ↔ Missed L.K (fun gs => Reach L.K gs ∧ (L.K gs).IsLeaf) x) ∧
        more'.val = more.val ++ tl ∧ List.Forall₂ (PlaceRep L.nodes heap) tl ms ∧ tl.length < L.T

abbrev SearchPost (L : LoopEnv) := SearchPostAt L (fun n => n * (L.Cost + 5))

theorem searchPostAt_uniform {L : LoopEnv} {paid : Nat → Nat} {more r}
    (h : SearchPostAt L paid more r) (hle : paid L.T ≤ uniformCharge L L.T) :
    SearchPost L more r := by
  obtain ⟨res, heap, depths, more'⟩ := r
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, grow_mono_c h.2.2.2.2.1 hle, h.2.2.2.2.2⟩

theorem nodup_of_forall₂ {α β γ δ : Type} {R : α → β → Prop} {f : α → γ} {g : β → δ}
    (hR : ∀ a a' b b', R a b → R a' b' → f a = f a' → g b = g b') :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (m.map g).Nodup → (l.map f).Nodup
  | _, _, .nil, _ => List.nodup_nil
  | _, _, .cons hab hr, hn => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn ⊢
    refine ⟨?_, nodup_of_forall₂ hR hr hn.2⟩
    rintro ⟨a', ha', he⟩
    obtain ⟨b', hb', hr'⟩ := forall₂_mem_left hr ha'
    exact hn.1 ⟨b', hb', hR _ _ _ _ hr' hab he⟩

theorem aRep_empty_size : ARep.empty.size = 0 := by
  simp [ARep.size, ARep.empty, ARep.parts, AParts.size, AParts.empty]

/-- The state before the first visit, with the five generated initializers. -/
theorem search_initial_at {L : LoopEnv} {Lim : Nat} {look : eval.query.astep.Look}
    {mode : eval.query.astep.Mode}
    (H : LoopFacts L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      mode look.reps look.limit)
    {paid : Nat → Nat}
    (depths : eval.query.table.DepthTable) (fixed : Slice eval.outcome.Entry)
    (hfR : fixed.val = L.fixedR) (hw : WfHeap L.nodes L.heap0) (hcs : CellsSmall L.heap0)
    (hD : DepthRep L.nodes L.heap0 depths)
    (hfx : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL)
    (hnd : (L.fixedL.map (·.place)).Nodup) :
    ∃ m0 m1 c0 g0 k0, eval.outcome.Memo.new = ok m0 ∧
      eval.query.astep.search_loop0 fixed m0 0#usize = ok m1 ∧
      eval.query.astep.Choices.new = ok c0 ∧ eval.query.astep.Gathered.new = ok g0 ∧
      eval.table.KeyTable.new = ok k0 ∧
      LoopInvAt L paid (L.heap0, depths, m1, c0, g0, alloc.vec.Vec.new _, k0, true) := by
  obtain ⟨m0, hm0, hm0e, hm0o⟩ := spec_imp_exists new_ord_spec
  obtain ⟨m0', hm0', -, -, hm0s⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
  obtain rfl := Result.ok_injective (hm0.symm.trans hm0')
  have hH0 : Lemma.Bytes.MemoHigh m0 0 := ⟨by rw [hm0e]; simp, by rw [hm0s]; simp⟩
  have hndR : (fixed.val.map (·.place)).Nodup := by
    rw [hfR]
    exact nodup_of_forall₂ (fun e e' x x' he he' hee => placeRep_eq (hee ▸ he.1) he'.1) hfx hnd
  obtain ⟨m1, hm1, hm1v⟩ := spec_imp_exists (search_loop0_spec fixed hndR
    (by have := H.room.fixed; rw [hfR]; omega) ⟨hm0e, hm0o⟩ hH0)
  obtain ⟨g0, hg0, hg0v⟩ := spec_imp_exists (gathered_new_spec L.nodes L.heap0)
  obtain ⟨k0, hk0, hk0e, hk0w⟩ := spec_imp_exists TableSpec.new_spec
  obtain ⟨c0, hc0e, hc0⟩ : ∃ c0, eval.query.astep.Choices.new = ok c0 ∧ ChoicesRep c0 [] :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, fun i f hf => by simp at hf⟩
  have hinv : LoopInvAt L paid (L.heap0, depths, m1, c0, g0, alloc.vec.Vec.new eval.outcome.Place, k0, true) := by
    refine ⟨heapExtends_refl _, hw, hcs, hD, fun _ => ⟨[], [], ⟨hc0, by rw [← hfR]; exact hm1v.1, .nil,
      .nil _, by simpa using hnd, hfx⟩, ?_, grow_mono_c (grow_refl L.nodes L.Ob L.heap0) (Nat.zero_le _)⟩, fun h => absurd h (by simp),
      (Lemma.Bytes.MemoHigh.mono hm1v.2 (by rw [hfR]; omega) :
        Lemma.Bytes.MemoHigh m1 (L.fixedR.length + L.D))⟩
    have hb : ∀ gs, ¬ Before L.K [] gs := before_root
    have hdo : ∀ o, ¬ DoneOut L.K L.lim (Before L.K []) o := by
      rintro o ⟨gs, rs, hgs, -⟩
      exact hb gs hgs
    have hex : Exact (Clo (DoneOut L.K L.lim (Before L.K []))) ARep.empty :=
      exact_congr (clo_congr fun o => ⟨fun h => h.elim, fun h => absurd h (hdo o)⟩) exact_empty
    refine ⟨ARep.empty, [], false, [], hg0v, hex, ?_, ?_, seenRep_nil hk0e hk0w, ?_, ?_, ?_, ?_⟩
    · intro ρ
      constructor
      · intro h
        exact absurd h List.not_mem_nil
      · rintro ⟨gs, -, -, hgs, -⟩
        exact absurd hgs (hb gs)
    · constructor
      · intro h
        exact absurd h Bool.false_ne_true
      · rintro ⟨o, ho⟩
        exact absurd ho (hdo o)
    · intro q
      constructor
      · intro h
        exact absurd h List.not_mem_nil
      · rintro ⟨gs, hgs, -⟩
        exact absurd hgs (hb gs)
    · simp [aRep_empty_size, rankR]
    · simp
    · simp
  exact ⟨m0,m1,c0,g0,k0,hm0,hm1,hc0e,hg0,hk0,hinv⟩

theorem search_initial {L : LoopEnv} {Lim : Nat} {look : eval.query.astep.Look}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode}
    (H : LoopHyp L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request place
      mode look.reps look.limit)
    {paid : Nat → Nat}
    (depths : eval.query.table.DepthTable) (fixed : Slice eval.outcome.Entry)
    (hfR : fixed.val = L.fixedR) (hw : WfHeap L.nodes L.heap0) (hcs : CellsSmall L.heap0)
    (hD : DepthRep L.nodes L.heap0 depths)
    (hfx : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL)
    (hnd : (L.fixedL.map (·.place)).Nodup) :
    ∃ m0 m1 c0 g0 k0, eval.outcome.Memo.new = ok m0 ∧
      eval.query.astep.search_loop0 fixed m0 0#usize = ok m1 ∧
      eval.query.astep.Choices.new = ok c0 ∧ eval.query.astep.Gathered.new = ok g0 ∧
      eval.table.KeyTable.new = ok k0 ∧
      LoopInvAt L paid (L.heap0, depths, m1, c0, g0, alloc.vec.Vec.new _, k0, true) :=
  search_initial_at (look := look) H.toLoopFacts depths fixed hfR hw hcs hD hfx hnd

/-- **`search`**: over the tree of `L.K`, from the heap `L.heap0`. -/
theorem search_spec_charged_at {L : LoopEnv} {Lim : Nat} {look : eval.query.astep.Look}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode}
    (H : LoopFacts L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      mode look.reps look.limit)
    {paid : Nat → Nat}
    (depths : eval.query.table.DepthTable) (fixed : Slice eval.outcome.Entry)
    (more : alloc.vec.Vec eval.outcome.Place)
    (hfR : fixed.val = L.fixedR) (hw : WfHeap L.nodes L.heap0) (hcs : CellsSmall L.heap0)
    (hD : DepthRep L.nodes L.heap0 depths)
    (hfx : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL)
    (hnd : (L.fixedL.map (·.place)).Nodup)
    (hmore : more.val.length + L.T ≤ Usize.max)
    (run : ∀ m0 m c g t, eval.outcome.Memo.new = ok m0 →
      eval.query.astep.search_loop0 fixed m0 0#usize = ok m →
      eval.query.astep.Choices.new = ok c → eval.query.astep.Gathered.new = ok g →
      eval.table.KeyTable.new = ok t →
      LoopInvAt L paid (L.heap0, depths, m, c, g, alloc.vec.Vec.new _, t, true) →
      eval.query.astep.search_loop1 L.heap0 depths place mode look.ctx.program look.ctx.annotations
        look.ctx.tables look.ctx.request look.reps look.limit m c g (alloc.vec.Vec.new _) t true
          ⦃ LoopPostAt L paid ⦄) :
    eval.query.astep.search L.heap0 depths look place mode fixed more ⦃ SearchPostAt L paid more ⦄ := by
  unfold eval.query.astep.search
  obtain ⟨m0,m1,c0,g0,k0,hm0,hm1,hc0e,hg0,hk0,hinv⟩ :=
    search_initial_at (look := look) (paid := paid) H depths fixed hfR hw hcs hD hfx hnd
  simp only [hm0, hm1, hc0e, bind_ok, hg0, hk0]
  refine spec_bind (run m0 m1 c0 g0 k0 hm0 hm1 hc0e hg0 hk0 hinv) ?_
  rintro ⟨heap1, depths1, g1, missing⟩ ⟨hx1, hw1, hcs1, hD1, seen1, hfin, hcells⟩
  obtain ⟨a, rs, any, ms, hg, hex, hrd, hany, hseen, hmiss, hsz, hrl, hml⟩ := hfin
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  show (if decide (missing.val.length = 0) = true then _ else _) ⦃ SearchPostAt L paid more ⦄
  have hlen : missing.val.length = ms.length := hseen.1.length_eq
  by_cases hemp : ms = []
  · subst hemp
    have hz : missing.val.length = 0 := by simpa using hlen
    simp only [hz, decide_true, ↓reduceIte, spec_ok]
    refine ⟨hx1, hw1, hcs1, hD1, hcells, rfl, fun q h => by simpa using (hmiss q).mpr h,
      a, rs, any, hg, hex, hrd, hany, hsz, hrl⟩
  · obtain ⟨π, ms', rfl⟩ : ∃ π ms', ms = π :: ms' := by
      cases ms with
      | nil => exact absurd rfl hemp
      | cons π ms' => exact ⟨π, ms', rfl⟩
    have hnz : ¬ missing.val.length = 0 := by
      rw [hlen]; simp
    simp only [hnz, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨m', hm', hm'v⟩ := spec_imp_exists (search_loop2_spec more missing (by
      have h1 : missing.val.length ≤ L.T := hlen ▸ hml
      omega))
    rw [hm', bind_ok]
    obtain ⟨x, hx0, hxr⟩ := Lists.forall₂_getElem?_right hseen.1 (i := 0) (b := π) rfl
    rw [vec_index_ok hx0, bind_ok, spec_ok]
    refine ⟨hx1, hw1, hcs1, hD1, hcells, π, ms', missing.val.drop 1, hxr, hseen.2.1, hmiss, hm'v, ?_,
      by simp only [List.length_drop]; simp only [List.length_cons] at hlen hml; omega⟩
    have := hseen.1
    rcases hm : missing.val with _ | ⟨y, l⟩
    · rw [hm] at this; cases this
    · rw [hm] at this
      cases this with
      | cons _ hrest => simpa using hrest

theorem search_spec_charged {L : LoopEnv} {Lim : Nat} {look : eval.query.astep.Look}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode}
    (H : LoopHyp L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request place
      mode look.reps look.limit)
    {paid : Nat → Nat} (C : SearchCharge L look.ctx place paid)
    (depths : eval.query.table.DepthTable) (fixed : Slice eval.outcome.Entry)
    (more : alloc.vec.Vec eval.outcome.Place)
    (hfR : fixed.val = L.fixedR) (hw : WfHeap L.nodes L.heap0) (hcs : CellsSmall L.heap0)
    (hD : DepthRep L.nodes L.heap0 depths)
    (hfx : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL)
    (hnd : (L.fixedL.map (·.place)).Nodup)
    (hmore : more.val.length + L.T ≤ Usize.max) :
    eval.query.astep.search L.heap0 depths look place mode fixed more ⦃ SearchPostAt L paid more ⦄ :=
  search_spec_charged_at (look := look) H.toLoopFacts depths fixed more hfR hw hcs hD hfx hnd hmore
    (fun _ _ _ _ _ _ _ _ _ _ inv => search_loop1_spec_charged H C _ _ _ _ _ _ _ _ inv)

theorem search_spec {L : LoopEnv} {Lim : Nat} {look : eval.query.astep.Look}
    {place : eval.outcome.Place} {mode : eval.query.astep.Mode}
    (H : LoopHyp L Lim look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request place
      mode look.reps look.limit)
    (depths : eval.query.table.DepthTable) (fixed : Slice eval.outcome.Entry)
    (more : alloc.vec.Vec eval.outcome.Place)
    (hfR : fixed.val = L.fixedR) (hw : WfHeap L.nodes L.heap0) (hcs : CellsSmall L.heap0)
    (hD : DepthRep L.nodes L.heap0 depths)
    (hfx : List.Forall₂ (EntryRep L.nodes L.heap0) L.fixedR L.fixedL)
    (hnd : (L.fixedL.map (·.place)).Nodup)
    (hmore : more.val.length + L.T ≤ Usize.max) :
    eval.query.astep.search L.heap0 depths look place mode fixed more ⦃ SearchPost L more ⦄ :=
  search_spec_charged H (uniform_searchCharge _ _ _) depths fixed more hfR hw hcs hD hfx hnd hmore

end Lemma.Link.QuerySearch
