module
public import Proofs.Steps.KeyedOut
public import Proofs.Steps.GivenSpecs

/-! `lookup_out` of `core/src/eval/keyed.rs` against `lookupOut`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.Lists

namespace Lemma.Proofs

open Lemma.Ir

theorem kd_key_matches_loop_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap.cells.val) (key.val.map (·.val)) kv)
    (ks : Slice primitives.Sc) (sl : List Sc) (hks : List.Forall₂ ScRep ks.val sl)
    (ok1 : Bool) (i : Usize) (hi : i.val ≤ key.val.length)
    (hl : ok1 = true → key.val.length = ks.val.length) :
    eval.keyed.key_matches_loop heap key ks ok1 i ⦃ r =>
      (r = true ↔ (ok1 = true ∧ List.Forall₂ partMatches (kv.drop i.val) (sl.drop i.val))) ⦄ := by
  have hlk : kv.length = key.val.length := by simpa using hk.length_eq.symm
  have hls : sl.length = ks.val.length := hks.length_eq.symm
  unfold eval.keyed.key_matches_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => if q.1 = true then key.val.length - q.2.val + 1 else 0)
    (inv := fun q => q.2.val ≤ key.val.length ∧ (q.1 = true → key.val.length = ks.val.length) ∧
      ((q.1 = true ∧ List.Forall₂ partMatches (kv.drop q.2.val) (sl.drop q.2.val)) ↔
        (ok1 = true ∧ List.Forall₂ partMatches (kv.drop i.val) (sl.drop i.val))))
  · rintro ⟨o, j⟩ ⟨hj, hlo, hiff⟩
    simp only at hj hlo hiff ⊢
    unfold eval.keyed.key_matches_loop.body
    cases o with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      rw [← hiff]
      simp
    | true =>
      simp only [↓reduceIte]
      have hlen := hlo rfl
      split_ifs with hlt
      · have hlt' : j.val < key.val.length := by simpa [Slice.len_val] using hlt
        step as ⟨x, hx⟩
        step as ⟨s, hs⟩
        have hxr : ValueRep nodes heap.cells.val x.val kv[j.val] := by
          obtain ⟨_, h⟩ := kd_forall₂_getElem hk (j := j.val) (by simpa using hlt')
          simpa [hx] using h
        have hsr : ScRep s sl[j.val] := by
          obtain ⟨_, h⟩ := kd_forall₂_getElem hks (j := j.val) (by omega)
          simpa [hs] using h
        step with kd_part_matches_spec heap x kv[j.val] s sl[j.val] nodes hxr hsr as ⟨b, hb⟩
        step as ⟨j', hj'⟩
        have hd1 : kv.drop j.val = kv[j.val] :: kv.drop (j.val + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hd2 : sl.drop j.val = sl[j.val] :: sl.drop (j.val + 1) :=
          List.drop_eq_getElem_cons (by omega)
        refine ⟨by omega, fun _ => hlen, ?_, ?_⟩
        · rw [← hiff, hj', hd1, hd2, List.forall₂_cons]
          simp only [hb, true_and]
        · cases b <;> simp
          omega
      · have hlt' : ¬ j.val < key.val.length := by simpa [Slice.len_val] using hlt
        simp only [spec_ok]
        have h1 : kv.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
        have h2 : sl.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
        rw [← hiff, h1, h2]
        simp
  · exact ⟨hi, hl, Iff.rfl⟩

theorem kd_key_matches_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap.cells.val) (key.val.map (·.val)) kv)
    (ks : Slice primitives.Sc) (sl : List Sc) (hks : List.Forall₂ ScRep ks.val sl) :
    eval.keyed.key_matches heap key ks ⦃ r => (r = true ↔ List.Forall₂ partMatches kv sl) ⦄ := by
  unfold eval.keyed.key_matches
  have hlk : kv.length = key.val.length := by simpa using hk.length_eq.symm
  have hls : sl.length = ks.val.length := hks.length_eq.symm
  refine spec_mono (kd_key_matches_loop_spec heap key kv hk ks sl hks _ 0#usize (by simp) ?_) ?_
  · intro h
    simp only [Slice.len, decide_eq_true_eq] at h
    have := congrArg Aeneas.Std.UScalar.val h
    simpa using this
  · intro r hr
    rw [hr]
    simp only [Slice.len, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      have := h.length_eq
      apply Aeneas.Std.UScalar.eq_of_val_eq
      rw [Slice.len_val, Slice.len_val]
      simp only [Slice.length]
      omega

theorem kd_scalars_of_loop_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (vs : Slice Usize) (xs : List Value)
    (hvs : List.Forall₂ (ValueRep nodes heap.cells.val) (vs.val.map (·.val)) xs)
    (scalars : alloc.vec.Vec primitives.Sc) (sl0 : List Sc)
    (hsc : List.Forall₂ ScRep scalars.val sl0) (i : Usize) (hi : i.val ≤ vs.val.length)
    (hb : scalars.val.length + (vs.val.length - i.val) ≤ Usize.max) :
    eval.keyed.scalars_of_loop heap vs scalars i ⦃ r =>
      match r with
      | none => (xs.drop i.val).mapM scOf = none
      | some v => ∃ t, (xs.drop i.val).mapM scOf = some t ∧ List.Forall₂ ScRep v.val (sl0 ++ t) ⦄ := by
  have hlen : xs.length = vs.val.length := by simpa using hvs.length_eq.symm
  unfold eval.keyed.scalars_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec primitives.Sc × Usize) => vs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ vs.val.length ∧
      q.1.val.length + (vs.val.length - q.2.val) ≤ Usize.max ∧
      ∃ sl', List.Forall₂ ScRep q.1.val sl' ∧
        ((xs.drop q.2.val).mapM scOf).map (sl' ++ ·) = ((xs.drop i.val).mapM scOf).map (sl0 ++ ·))
  · rintro ⟨c, j⟩ ⟨hj, hcb, sl', hc, hiff⟩
    simp only at hj hcb hc hiff ⊢
    unfold eval.keyed.scalars_of_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < vs.val.length := by simpa [Slice.len_val] using hlt
      step as ⟨x, hx⟩
      have hxr : ValueRep nodes heap.cells.val x.val xs[j.val] := by
        obtain ⟨_, h⟩ := kd_forall₂_getElem hvs (j := j.val) (by simpa using hlt')
        simpa [hx] using h
      have hdrop : xs.drop j.val = xs[j.val] :: xs.drop (j.val + 1) :=
        List.drop_eq_getElem_cons (by omega)
      step with kd_sc_of_spec heap x xs[j.val] nodes hxr as ⟨o, ho⟩
      cases o with
      | none =>
        simp only [spec_ok]
        cases hsx : scOf xs[j.val] with
        | none =>
          simp only [hsx] at ho
          have hm : (xs.drop j.val).mapM scOf = none := by
            rw [hdrop, List.mapM_cons]; simp [hsx]
          rw [hm] at hiff
          simp only [Option.map_none] at hiff
          cases hh : (xs.drop i.val).mapM scOf with
          | none => rfl
          | some t => rw [hh] at hiff; simp at hiff
        | some t => simp [hsx, KdOptSc] at ho
      | some y =>
        cases hsx : scOf xs[j.val] with
        | none => simp [hsx, KdOptSc] at ho
        | some y' =>
          simp only [hsx, KdOptSc] at ho
          have hcl : c.val.length < Usize.max := by omega
          step as ⟨c', hc'⟩
          step as ⟨j', hj'⟩
          have hl' : c'.val.length = c.val.length + 1 := by simp [hc']
          refine ⟨by omega, by omega, ?_, by omega⟩
          refine ⟨sl' ++ [y'], ?_, ?_⟩
          · rw [hc']
            exact List.rel_append hc (.cons ho .nil)
          · rw [hj']
            rw [hdrop, List.mapM_cons, hsx] at hiff
            rw [← hiff]
            cases hh : (xs.drop (j.val + 1)).mapM scOf with
            | none => simp
            | some t => simp
    · have hlt' : ¬ j.val < vs.val.length := by simpa [Slice.len_val] using hlt
      simp only [spec_ok]
      have h0 : xs.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [h0] at hiff
      simp only [List.mapM_nil, Option.pure_def, Option.map_some, List.append_nil] at hiff
      cases hh : (xs.drop i.val).mapM scOf with
      | none => rw [hh] at hiff; simp at hiff
      | some t =>
        rw [hh] at hiff
        simp only [Option.map_some, Option.some.injEq] at hiff
        exact ⟨t, rfl, by rw [← hiff]; exact hc⟩
  · exact ⟨hi, hb, sl0, hsc, rfl⟩

theorem kd_lookup_loop0_spec (rows copy : alloc.vec.Vec eval.heap.Row) (i : Usize)
    (hi : i.val ≤ rows.val.length) (hb : copy.val.length + (rows.val.length - i.val) ≤ Usize.max) :
    eval.keyed.lookup_out_loop0 rows copy i ⦃ r => r.val = copy.val ++ rows.val.drop i.val ⦄ := by
  unfold eval.keyed.lookup_out_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.heap.Row × Usize) => rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rows.val.length ∧
      q.1.val.length + (rows.val.length - q.2.val) ≤ Usize.max ∧
      q.1.val ++ rows.val.drop q.2.val = copy.val ++ rows.val.drop i.val)
  · rintro ⟨c, j⟩ ⟨hj, hcb, hc⟩
    simp only at hj hcb hc ⊢
    unfold eval.keyed.lookup_out_loop0.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < rows.val.length := by
        have h1 : j.val < (alloc.vec.Vec.len rows).val := hlt
        simpa [alloc.vec.Vec.len_val] using h1
      step as ⟨r, hr⟩
      step with kd_copy_ids_spec (alloc.vec.Vec.deref r.key) as ⟨v, hv⟩
      have hcl : c.val.length < Usize.max := by omega
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      have hvr : v = r.key := (alloc.vec.Vec.eq_iff _ _).mpr (by rw [hv, s1_deref_val])
      have hrr : ({ r with key := v } : eval.heap.Row) = r := by subst hvr; rfl
      have hl' : c'.val.length = c.val.length + 1 := by simp [hc']
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hc', hj', hrr, ← hc, List.drop_eq_getElem_cons hlt', hr]
      simp
    · have hlt' : ¬ j.val < rows.val.length := by
        intro h1; apply hlt
        show j.val < (alloc.vec.Vec.len rows).val
        simpa [alloc.vec.Vec.len_val] using h1
      simp only [spec_ok]
      rw [← hc, List.drop_of_length_le (by omega)]
      simp
  · exact ⟨hi, hb, rfl⟩

open Classical in
/-- The rows whose key matches the scalars. -/
noncomputable def KdRowMatch (sl : List Sc) (r : Instance × List Value) : Bool :=
  decide (List.Forall₂ partMatches r.2 sl)

theorem kd_lookup_loop1_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : alloc.vec.Vec eval.heap.Row) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap.cells.val rows.val rl)
    (ks : alloc.vec.Vec primitives.Sc) (sl : List Sc) (hks : List.Forall₂ ScRep ks.val sl) :
    eval.keyed.lookup_out_loop1 heap.cells rows ks none 0#usize ⦃ r =>
      match rl.find? (KdRowMatch sl) with
      | none => r = none
      | some (I, _) => ∃ k, r = some k ∧ InstanceRep nodes heap.cells.val k.val I ⦄ := by
  have hlen : rows.val.length = rl.length := kd_rowsRep_length hrows
  unfold eval.keyed.lookup_out_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : Option Usize × Usize) =>
      if q.1.isNone then rows.val.length - q.2.val + 1 else 0)
    (inv := fun q => q.2.val ≤ rows.val.length ∧
      match q.1 with
      | none => (rl.take q.2.val).find? (KdRowMatch sl) = none
      | some k => ∃ I ks0, rl.find? (KdRowMatch sl) = some (I, ks0) ∧
          InstanceRep nodes heap.cells.val k.val I)
  · rintro ⟨found, j⟩ ⟨hj, hinv⟩
    simp only at hj hinv ⊢
    unfold eval.keyed.lookup_out_loop1.body
    cases found with
    | some k =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      obtain ⟨I, ks0, h1, h2⟩ := hinv
      rw [h1]
      exact ⟨k, rfl, h2⟩
    | none =>
      dsimp only at hinv
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      split_ifs with hlt
      · have hlt' : j.val < rows.val.length := by
          have h1 : j.val < (alloc.vec.Vec.len rows).val := hlt
          simpa [alloc.vec.Vec.len_val] using h1
        step as ⟨r, hr⟩
        obtain ⟨I, ksj, hrl, hI, hks'⟩ := kd_rowsRep_get hrows j.val hlt'
        have hrlj : rl[j.val] = (I, ksj) := by
          rw [List.getElem?_eq_getElem (by omega)] at hrl
          exact Option.some.inj hrl
        step with kd_key_matches_spec { cells := heap.cells } (alloc.vec.Vec.deref r.key) ksj
          (by rw [hr]; simpa [ids, s1_deref_val] using hks') (alloc.vec.Vec.deref ks) sl
          (by simpa [s1_deref_val] using hks) as ⟨b, hb⟩
        have hbm : b = true ↔ KdRowMatch sl (I, ksj) = true := by
          rw [hb]; simp [KdRowMatch]
        have htake : rl.take (j.val + 1) = rl.take j.val ++ [(I, ksj)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hrlj]; simp
        cases b with
        | true =>
          simp only [↓reduceIte]
          step as ⟨j', hj'⟩
          have hm : KdRowMatch sl (I, ksj) = true := hbm.mp rfl
          have hfind : rl.find? (KdRowMatch sl) = some (I, ksj) := by
            have := List.take_append_drop j.val rl
            rw [← this, List.find?_append, hinv, Option.none_or]
            rw [List.drop_eq_getElem_cons (by omega), hrlj]
            simp [hm]
          refine ⟨by omega, ⟨I, ksj, hfind, ?_⟩, by simp⟩
          rw [hr]
          exact hI
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          step as ⟨j', hj'⟩
          have hm : ¬ KdRowMatch sl (I, ksj) = true := fun h => by simpa using hbm.mpr h
          refine ⟨by omega, ?_, by simp; omega⟩
          rw [hj', htake, List.find?_append, hinv]
          simp [show KdRowMatch sl (I, ksj) = false by simpa using hm]
      · have hlt' : ¬ j.val < rows.val.length := by
          intro h1; apply hlt
          show j.val < (alloc.vec.Vec.len rows).val
          simpa [alloc.vec.Vec.len_val] using h1
        simp only [spec_ok]
        have : rl.take j.val = rl := List.take_of_length_le (by omega)
        rw [this] at hinv
        rw [hinv]
        trivial
  · exact ⟨by simp, by simp⟩

theorem kd_conflict_symm {a b : List Value} (h : Conflict a b) : Conflict b a := by
  obtain ⟨vs, h1, h2⟩ := h
  exact ⟨vs, h2, h1⟩

theorem kd_lookup_unique (rl : List (Instance × List Value)) (hD : Distinct rl) (sl : List Sc)
    (x y : Instance × List Value) (hx : x ∈ rl) (hy : y ∈ rl)
    (mx : List.Forall₂ partMatches x.2 sl) (my : List.Forall₂ partMatches y.2 sl) : x = y := by
  by_contra hne
  have : Std.Symm (fun r s : Instance × List Value => ¬ Conflict r.2 s.2) :=
    ⟨fun a b h hc => h (kd_conflict_symm hc)⟩
  exact (List.Pairwise.forall hD hx hy hne) ⟨sl, mx, my⟩

theorem kd_lookup_find_some (rl : List (Instance × List Value)) (hD : Distinct rl) (sl : List Sc)
    (I : Instance) (ks0 : List Value) (h : rl.find? (KdRowMatch sl) = some (I, ks0)) :
    ∃ hh : (∃ r, ∃ key, (r, key) ∈ rl ∧ List.Forall₂ partMatches key sl), hh.choose = I := by
  classical
  have hm : KdRowMatch sl (I, ks0) = true := List.find?_some h
  have hmem : (I, ks0) ∈ rl := List.mem_of_find?_eq_some h
  have hmatch : List.Forall₂ partMatches ks0 sl := by simpa [KdRowMatch] using hm
  have hh : ∃ r, ∃ key, (r, key) ∈ rl ∧ List.Forall₂ partMatches key sl := ⟨I, ks0, hmem, hmatch⟩
  refine ⟨hh, ?_⟩
  obtain ⟨hc1, hc2⟩ := hh.choose_spec.choose_spec
  have := kd_lookup_unique rl hD sl _ _ hc1 hmem hc2 hmatch
  exact (Prod.mk.inj this).1

theorem kd_lookup_find_none (rl : List (Instance × List Value)) (sl : List Sc)
    (h : rl.find? (KdRowMatch sl) = none) :
    ¬ (∃ r, ∃ key, (r, key) ∈ rl ∧ List.Forall₂ partMatches key sl) := by
  rintro ⟨r, key, hmem, hm⟩
  have := List.find?_eq_none.mp h (r, key) hmem
  simp [KdRowMatch, hm] at this

theorem kd_lookup_out_spec (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (frame : Usize) (Φ : Frame) (vs : Slice Usize) (xs : List Value)
    (hpe : PureEnv ctx heap c)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs)
    (hD : ∀ rows vs', xs = .keyed rows :: vs' → Distinct rows) :
    eval.keyed.lookup_out ctx heap frame vs ⦃ r =>
      Grew ctx.program.exprs.nodes.val heap r.2 2 ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2.cells.val r.1 (lookupOut c Φ xs) ⦄ := by
  have hwf : WfHeap ctx.program.exprs.nodes.val heap.cells.val := hpe.2.2.1
  have hroomH : HeapRoom heap := hpe.2.2.2.2.1
  have hlen : heap.cells.val.length + 2 < Usize.max := by unfold HeapRoom at hroomH; omega
  have hgrew0 : Grew ctx.program.exprs.nodes.val heap heap 2 := (Grew.refl hwf).mono (by omega)
  unfold eval.keyed.lookup_out
  step as ⟨b, hb⟩
  cases xs with
  | nil =>
    have h0 : vs.val = [] := by
      have := hvs.length_eq; simpa using this
    have hb' : b = true := by rw [hb]; simp [h0]
    simp only [hb', ↓reduceIte, spec_ok]
    exact ⟨hgrew0, trivial⟩
  | cons x xs' =>
    have hl1 : vs.val.length = xs'.length + 1 := by simpa using hvs.length_eq
    have hb' : b = false := by
      have : ¬ (vs.length = 0) := by
        show ¬ vs.val.length = 0
        omega
      simpa [this] using hb
    simp only [hb', Bool.false_eq_true, ↓reduceIte]
    step as ⟨i0, hi0⟩
    have hv0 : ValueRep ctx.program.exprs.nodes.val heap.cells.val i0.val x := by
      obtain ⟨_, h⟩ := kd_forall₂_getElem hvs (j := 0) (by simp [hl1])
      simpa [hi0] using h
    have hbd : i0.val < heap.cells.val.length := by
      have h1 : vs.val[0] = i0 := hi0.symm
      cases hv0 with
      | bool h | num h _ _ | amt h _ _ _ | text h _ | range h _ _ | list h _ | inst h _ | keyed h _ =>
        exact (List.getElem?_eq_some_iff.mp h).1
    step as ⟨c0, hc0⟩
    have hnone : ∀ cc : eval.heap.Cell, heap.cells.val[i0.val]? = some cc → lookupOut c Φ (x :: xs') = none →
        True := fun _ _ _ => trivial
    cases hv0 with
    | bool h =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | num h _ _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | amt h _ _ _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | text h _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | range h _ _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | list h _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | inst h _ =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      simp only [spec_ok, lookupOut]
      exact ⟨hgrew0, trivial⟩
    | @keyed _ rows rl h hr =>
      rw [(List.getElem?_eq_some_iff.mp h).2] at hc0
      subst hc0
      dsimp only
      have hrmax := rows.property
      step with kd_lookup_loop0_spec rows (alloc.vec.Vec.new eval.heap.Row) 0#usize (by simp)
        (by simp [alloc.vec.Vec.new]) as ⟨rows1, hrows1⟩
      step with kd_copy_tail_spec vs 1#usize as ⟨keys, hkeys⟩
      have hkv : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val)
          ((alloc.vec.Vec.deref keys).val.map (·.val)) xs' := by
        rw [s1_deref_val, hkeys]
        have := kd_forall₂_drop hvs 1
        simpa [List.map_drop] using this
      have hkmax := keys.property
      step with kd_scalars_of_loop_spec heap (alloc.vec.Vec.deref keys) xs' hkv
        (alloc.vec.Vec.new primitives.Sc) [] .nil 0#usize (by simp)
        (by simp [alloc.vec.Vec.new]) as ⟨o, ho⟩
      have hrows1' : rows1.val = rows.val := by simpa [alloc.vec.Vec.new] using hrows1
      have hr1 : RowsRep ctx.program.exprs.nodes.val heap.cells.val rows1.val rl := by
        rw [hrows1']; exact hr
      have hDl : Distinct rl := hD rl xs' rfl
      cases o with
      | none =>
        simp only [spec_ok]
        simp only [List.drop_zero] at ho
        simp only [lookupOut, ho, Option.map_none]
        exact ⟨hgrew0, trivial⟩
      | some ks =>
        obtain ⟨t, ht, hks⟩ := ho
        simp only [List.drop_zero, List.nil_append] at ht hks
        dsimp only
        step with kd_lookup_loop1_spec heap rows1 rl hr1 ks t hks as ⟨found, hfound⟩
        simp only [lookupOut, ht, Option.map_some]
        cases hfm : rl.find? (KdRowMatch t) with
        | none =>
          rw [hfm] at hfound
          subst hfound
          have hreq : ReqRep ctx.program.exprs.nodes.val heap.cells.val (eval.heap.Req.Match keys)
              (.match_ xs') := by
            show List.Forall₂ _ (ids keys) xs'
            have := hkv
            rwa [s1_deref_val] at this
          obtain ⟨o1, heap1, hr1', hg1, hout⟩ := kdRaise1_proof ctx heap c frame Φ _ _ hpe hΦ hreq
          dsimp only
          rw [hr1']
          refine spec_bind (Pₘ := fun x => x = (o1, heap1)) ((spec_ok _).mpr rfl) ?_
          intro x hx
          subst hx
          apply (spec_ok _).mpr
          rw [dite_eq_right (kd_lookup_find_none rl t hfm)]
          exact ⟨hg1, (show OutcomeRep _ _ _ _ from hout)⟩
        | some p =>
          obtain ⟨I, ks0⟩ := p
          rw [hfm] at hfound
          obtain ⟨k, hk, hkI⟩ := hfound
          subst hk
          dsimp only
          step with value_inst_spec heap k I hwf (by omega) hkI as ⟨i1, heap1, hg1, hv1⟩
          obtain ⟨hh, hch⟩ := kd_lookup_find_some rl hDl t I ks0 hfm
          rw [dite_eq_left hh, hch]
          exact ⟨hg1.mono (by omega), (show OutcomeRep _ _ _ _ from .val hv1)⟩

end Lemma.Proofs
