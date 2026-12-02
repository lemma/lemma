module
public import Proofs.Steps.ListsCells

/-! Package S3: reading the memo (`get`), and the places of a rule (`places_of`, `element_places`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir


theorem vec_index_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize) (x : T)
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

theorem vec_index_usize_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize) (x : T)
    (h : v.val[i.val]? = some x) : v.index_usize i = ok x := by
  simp [alloc.vec.Vec.index_usize, h]

theorem same_place_spec (a b : eval.outcome.Place) :
    eval.outcome.same_place a b ⦃ r => r = true ↔ (a.frame = b.frame ∧ a.expr = b.expr) ⦄ := by
  unfold eval.outcome.same_place
  by_cases h : a.frame = b.frame <;> simp [h]

/-- The entry of a place: none, or the first entry of the place. -/
def FirstEntry (E : List eval.outcome.Entry) (place : eval.outcome.Place) (f : Nat) : Prop :=
  ∃ e, E[f]? = some e ∧ (e.place.frame = place.frame ∧ e.place.expr = place.expr) ∧
    ∀ e' ∈ E.take f, ¬ (e'.place.frame = place.frame ∧ e'.place.expr = place.expr)

theorem index_of_loop_spec (self : eval.outcome.Memo) (place : eval.outcome.Place)
    (found : Option Usize) (i : Usize) (hi : i.val ≤ self.entries.val.length)
    (hnone : found = none → ∀ e ∈ self.entries.val.take i.val,
      ¬ (e.place.frame = place.frame ∧ e.place.expr = place.expr))
    (hsome : ∀ f, found = some f → f.val < i.val ∧ FirstEntry self.entries.val place f.val) :
    eval.outcome.Memo.index_of_loop self place found i ⦃ r =>
      (r = none → ∀ e ∈ self.entries.val,
        ¬ (e.place.frame = place.frame ∧ e.place.expr = place.expr)) ∧
      ∀ f, r = some f → FirstEntry self.entries.val place f.val ⦄ := by
  unfold eval.outcome.Memo.index_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option Usize × Usize) =>
      if q.1.isNone then self.entries.val.length - q.2.val else 0)
    (inv := fun q => q.2.val ≤ self.entries.val.length ∧
      (q.1 = none → ∀ e ∈ self.entries.val.take q.2.val,
        ¬ (e.place.frame = place.frame ∧ e.place.expr = place.expr)) ∧
      ∀ f, q.1 = some f → f.val < q.2.val ∧ FirstEntry self.entries.val place f.val)
  · rintro ⟨fnd, j⟩ ⟨hj, hn, hs⟩
    simp only at hj hn hs ⊢
    unfold eval.outcome.Memo.index_of_loop.body
    cases fnd with
    | some f =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      refine ⟨by simp, fun f' hf' => ?_⟩
      cases hf'
      exact (hs f rfl).2
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      simp only [alloc.vec.Vec.len]
      split_ifs with hlt
      · have hlt' : j.val < self.entries.val.length := by scalar_tac
        rw [vec_index_ok self.entries j _ (List.getElem?_eq_getElem hlt')]
        simp only [Std.bind_ok]
        step with same_place_spec self.entries.val[j.val].place place as ⟨b1, hb1⟩
        have hQ := hb1
        by_cases hb : b1 = true
        · simp only [hb, ↓reduceIte, Std.bind_ok]
          step as ⟨j', hj'⟩
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by scalar_tac, (fun h => by cases h), ?_, by scalar_tac⟩
          intro f hf
          cases hf
          refine ⟨by scalar_tac, self.entries.val[j.val], List.getElem?_eq_getElem hlt', hQ.mp hb,
            fun e' he' => hn rfl e' he'⟩
        · have hb' : b1 = false := by simpa using hb
          simp only [hb', Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
          step as ⟨j', hj'⟩
          simp only [Option.isNone_none, ↓reduceIte]
          refine ⟨by scalar_tac, fun _ e he => ?_, (fun f hf => by cases hf), by scalar_tac⟩
          rw [hj', List.take_add_one, List.getElem?_eq_getElem hlt'] at he
          rcases List.mem_append.mp he with he | he
          · exact hn rfl e he
          · simp only [Option.toList_some, List.mem_singleton] at he
            subst he
            exact fun hq => hb (hQ.mpr hq)
      · simp only [spec_ok]
        have hjn : j.val = self.entries.val.length := by scalar_tac
        refine ⟨?_, fun f hf => by cases hf⟩
        intro _ e he
        have := hn rfl e (by rw [hjn] at *; simpa using he)
        exact this
  · exact ⟨hi, hnone, hsome⟩

theorem placeRep_iff {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    (hwf : WfHeap nodes cs) (hprog : WfExprs nodes) {p q : eval.outcome.Place} {π σ : Place}
    (hp : PlaceRep nodes cs p π) (hq : PlaceRep nodes cs q σ) :
    (q.frame = p.frame ∧ q.expr = p.expr) ↔ σ = π := by
  constructor
  · rintro ⟨h1, h2⟩
    have hf := frameFun hq.1 π.frame (by rw [h1]; exact hp.1)
    have he := exprFun hq.2 π.expr (by rw [h2]; exact hp.2)
    cases σ; cases π; simp_all
  · rintro rfl
    exact ⟨UScalar.eq_of_val_eq (hwf.2.2.2.2.2.2.1 _ _ _ hq.1 hp.1),
      UScalar.eq_of_val_eq (hprog.2.1 _ _ _ hq.2 hp.2)⟩

theorem memo_transfer {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    (hwf : WfHeap nodes cs) (hprog : WfExprs nodes) {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes cs p π) :
    ∀ (E : List eval.outcome.Entry) (es : List Entry), List.Forall₂ (EntryRep nodes cs) E es →
      ((∀ e ∈ E, ¬ (e.place.frame = p.frame ∧ e.place.expr = p.expr)) →
        Memo.ofEntries es π = none) ∧
      ∀ f, FirstEntry E p f → ∃ e x, E[f]? = some e ∧ EntryRep nodes cs e x ∧
        Memo.ofEntries es π = some x.outcome := by
  intro E es h
  induction h with
  | nil =>
    refine ⟨fun _ => by simp [Memo.ofEntries], fun f hf => ?_⟩
    obtain ⟨e, he, _⟩ := hf
    simp at he
  | @cons e x E' es' hr hrest ih =>
    have hiff := placeRep_iff hwf hprog hp hr.1
    constructor
    · intro hall
      have hne : ¬ x.place = π := fun h => hall e (by simp) (hiff.mpr h)
      have := (ih.1 (fun e' he' => hall e' (by simp [he'])))
      simp only [Memo.ofEntries] at this ⊢
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact this
    · intro f hf
      obtain ⟨e0, he0, hq, hfirst⟩ := hf
      cases f with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at he0
        subst he0
        refine ⟨e, x, rfl, hr, ?_⟩
        simp only [Memo.ofEntries]
        rw [List.find?_cons_of_pos (by simpa using hiff.mp hq)]
        simp
      | succ k =>
        simp only [List.getElem?_cons_succ] at he0
        have hne : ¬ x.place = π := by
          intro h
          exact hfirst e (by simp) (hiff.mpr h)
        obtain ⟨e1, x1, he1, hr1, hm⟩ := ih.2 k ⟨e0, he0, hq, fun e' he' => hfirst e' (by simp [he'])⟩
        refine ⟨e1, x1, by simpa using he1, hr1, ?_⟩
        simp only [Memo.ofEntries] at hm ⊢
        rw [List.find?_cons_of_neg (by simpa using hne)]
        exact hm

theorem index_of_spec (self : eval.outcome.Memo) (place : eval.outcome.Place) :
    eval.outcome.Memo.index_of self place ⦃ r =>
      (r = none → ∀ e ∈ self.entries.val,
        ¬ (e.place.frame = place.frame ∧ e.place.expr = place.expr)) ∧
      ∀ f, r = some f → FirstEntry self.entries.val place f.val ⦄ := by
  unfold eval.outcome.Memo.index_of
  exact index_of_loop_spec self place none 0#usize (by simp) (by simp) (by simp)

theorem get_spec {nodes : List ir.program.Node} {cs : List eval.heap.Cell}
    (memo : eval.outcome.Memo) (es : List Entry) (hmemo : MemoRep nodes cs memo es)
    (hwf : WfHeap nodes cs) (hprog : WfExprs nodes) (p : eval.outcome.Place) (π : Place)
    (hp : PlaceRep nodes cs p π) :
    eval.reads.get memo p ⦃ r => match r, Memo.ofEntries es π with
      | none, none => True
      | some o, some o' => OutcomeRep nodes cs o o'
      | _, _ => False ⦄ := by
  unfold eval.reads.get
  step with index_of_spec memo p as ⟨o, hnone, hsome⟩
  have ht := memo_transfer hwf hprog hp memo.entries.val es hmemo
  cases o with
  | none =>
    simp only [spec_ok]
    rw [ht.1 (hnone rfl)]
    trivial
  | some f =>
    obtain ⟨e, x, he, hr, hm⟩ := ht.2 f.val (hsome f rfl)
    simp only []
    rw [vec_index_usize_ok memo.entries f e he]
    simp only [Std.bind_ok, spec_ok]
    rw [hm]
    exact hr.2.1



theorem slice_index_ok {T : Type} (v : Slice T) (i : Usize) (x : T)
    (h : v.val[i.val]? = some x) : Slice.index_usize v i = ok x := by
  simp [Slice.index_usize, h]

theorem places_of_loop_spec (frame : Usize) (exprs : Slice Usize)
    (places : alloc.vec.Vec eval.outcome.Place) (i : Usize) (hi : i.val ≤ exprs.val.length)
    (h : places.val = (exprs.val.take i.val).map fun e => ⟨frame, e⟩) :
    eval.reads.places_of_loop frame exprs places i ⦃ r =>
      r.val = exprs.val.map fun e => ⟨frame, e⟩ ⦄ := by
  unfold eval.reads.places_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Place × Usize) => exprs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ exprs.val.length ∧
      q.1.val = (exprs.val.take q.2.val).map fun e => ⟨frame, e⟩)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    unfold eval.reads.places_of_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < exprs.val.length := by
        have := Slice.len_val exprs
        scalar_tac
      step as ⟨x, hx⟩
      have hl : c.val.length < Usize.max := by
        have hp := exprs.property
        rw [hc]; simp only [List.length_map, List.length_take]; scalar_tac
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj', List.take_add_one, List.getElem?_eq_getElem hlt']
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, hx]
    · simp only [spec_ok]
      have : j.val = exprs.val.length := by
        have := Slice.len_val exprs
        scalar_tac
      rw [hc, this]; simp
  · exact ⟨hi, h⟩

theorem places_of_spec (frame : Usize) (exprs : Slice Usize) :
    eval.reads.places_of frame exprs ⦃ r => r.val = exprs.val.map fun e => ⟨frame, e⟩ ⦄ := by
  unfold eval.reads.places_of
  exact places_of_loop_spec frame exprs _ 0#usize (by simp) (by simp)

theorem places_rep_aux {nodes : List ir.program.Node} {cs : List eval.heap.Cell} (frame : Usize)
    (Φ : Frame) (hΦ : FrameRep nodes cs frame.val Φ) (L : List Usize) :
    ∀ (xs : List Expr), List.Forall₂ (ExprRep nodes) (L.map (·.val)) xs →
      List.Forall₂ (PlaceRep nodes cs) (L.map fun e => (⟨frame, e⟩ : eval.outcome.Place))
        (xs.map fun e => ⟨Φ, e⟩) := by
  induction L with
  | nil => intro xs hx; cases hx; exact .nil
  | cons a l ih =>
    intro xs hx
    cases hx with
    | cons ha hl => exact .cons ⟨hΦ, ha⟩ (ih _ hl)

theorem places_of_rep {nodes : List ir.program.Node} {cs : List eval.heap.Cell} (frame : Usize)
    (Φ : Frame) (exprs : Slice Usize) (xs : List Expr)
    (hΦ : FrameRep nodes cs frame.val Φ)
    (hx : List.Forall₂ (ExprRep nodes) (exprs.val.map (·.val)) xs) :
    eval.reads.places_of frame exprs ⦃ r =>
      List.Forall₂ (PlaceRep nodes cs) r.val (xs.map fun e => ⟨Φ, e⟩) ⦄ := by
  apply spec_mono (places_of_spec frame exprs)
  intro r hr
  rw [hr]
  exact places_rep_aux frame Φ hΦ exprs.val xs hx

theorem frame_cap_ext {nodes : List ir.program.Node} {cs cs' : List eval.heap.Cell} {frame : Usize}
    {Φ : Frame} (hΦ : FrameRep nodes cs frame.val Φ) (hp : cs <+: cs')
    (hcap : ∀ i bs o, cs[frame.val]? = some (.Frame i bs o) → bs.val.length < Usize.max) :
    ∀ i bs o, cs'[frame.val]? = some (.Frame i bs o) → bs.val.length < Usize.max := by
  cases hΦ with
  | mk h0 hi hb ho =>
    rename_i ij bs0 o0 I bl ol
    intro i bs o hh
    have := cell_eq hh (getElem?_ext hp h0)
    cases this
    exact hcap ij bs0 o0 h0

end Lemma.Link.Lists
