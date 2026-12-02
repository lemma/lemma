module
public import Proofs.Steps.PureSources

/-! Package S1: reading the memo (`core/src/eval/reads.rs`, `core/src/eval/outcome.rs`): `get`,
`gather` and `force` against `Memo.ofEntries`, `Gets` and `Forces`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The first entry whose place the comparison says is the place. -/
theorem s1_index_of_loop (memo : eval.outcome.Memo) (place : eval.outcome.Place)
    (P : eval.outcome.Entry → Bool)
    (hP : ∀ c ∈ memo.entries.val, eval.outcome.same_place c.place place = ok (P c))
    (found : Option Usize) (i : Usize) (hi : i.val ≤ memo.entries.val.length)
    (hf : found.map (·.val) = (memo.entries.val.findIdx? P).bind (Option.guard fun k => decide (k < i.val))) :
    eval.outcome.Memo.index_of_loop memo place found i
      ⦃ r => r.map (·.val) = memo.entries.val.findIdx? P ⦄ := by
  unfold eval.outcome.Memo.index_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option Usize × Usize) => memo.entries.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ memo.entries.val.length ∧
      q.1.map (·.val) = (memo.entries.val.findIdx? P).bind (Option.guard fun k => decide (k < q.2.val)))
  · rintro ⟨fnd, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.outcome.Memo.index_of_loop.body
    generalize hF : memo.entries.val.findIdx? P = F at hq ⊢
    by_cases hn : fnd.isSome
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hn
      simp only [core.option.Option.is_none, hk, Option.isNone_some]
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      subst hk
      cases F with
      | none => simp at hq
      | some f =>
        by_cases hfj : f < j.val
        · simp [Option.guard, hfj] at hq
          simp [hq]
        · simp [Option.guard, hfj] at hq
    · have hn' : fnd = none := by simpa using hn
      subst hn'
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hF1 : ∀ k, F = some k → ∃ h : k < memo.entries.val.length,
          P (memo.entries.val[k]) = true ∧ ∀ (i : ℕ) (hi : i < k), ¬ P (memo.entries.val[i]'(by omega)) = true := by
        intro k hk
        rw [← hF] at hk
        exact List.findIdx?_eq_some_iff_getElem.mp hk
      have hF0 : F = none → ∀ x ∈ memo.entries.val, P x = false := by
        intro h
        rw [← hF] at h
        exact List.findIdx?_eq_none_iff.mp h
      have hge : ∀ f, F = some f → j.val ≤ f := by
        intro f hf'
        by_contra hlt
        rw [hf'] at hq
        simp [Option.guard, show f < j.val by omega] at hq
      step*
      · rename_i hlt
        subst e_post
        have hj' : j.val < memo.entries.val.length := by scalar_tac
        rw [hP _ (List.getElem_mem hj')]
        simp only [Aeneas.Std.bind_ok]
        split
        · rename_i hl
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by omega⟩
          simp only [Option.map_some]
          cases hFc : F with
          | none =>
            have := hF0 hFc _ (List.getElem_mem hj')
            simp [hl] at this
          | some f =>
            obtain ⟨hfl, hfp, hfb⟩ := hF1 f hFc
            have hjf := hge f hFc
            have : f = j.val := by
              by_contra hne
              exact hfb j.val (by omega) (by simpa using hl)
            subst this
            simp [Option.guard, hi2]
        · rename_i hl
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, by omega⟩
          simp only [Option.map_none]
          cases hFc : F with
          | none => rfl
          | some f =>
            obtain ⟨hfl, hfp, hfb⟩ := hF1 f hFc
            have hjf := hge f hFc
            have : f ≠ j.val := by
              intro heq
              subst heq
              exact hl (by simpa using hfp)
            simp only [Option.bind_some, Option.guard, hi2]
            simp [show ¬ f < j.val + 1 by omega]
      · rename_i hlt
        have hj' : j.val = memo.entries.val.length := by scalar_tac
        cases hFc : F with
        | none => rfl
        | some f =>
          obtain ⟨hfl, _, _⟩ := hF1 f hFc
          have := hge f hFc
          omega
  · exact ⟨hi, hf⟩


open Classical in
theorem s1_ofEntries_cons (e : Entry) (es : List Entry) (π : Place) :
    Memo.ofEntries (e :: es) π = if e.place = π then some e.outcome else Memo.ofEntries es π := by
  unfold Memo.ofEntries
  by_cases h : e.place = π <;> simp [h]

theorem s1_ofEntries_nil (π : Place) : Memo.ofEntries [] π = none := by
  simp [Memo.ofEntries]

open Classical in
/-- What the first entry of a place is, in the Rust and in the Lean. -/
theorem s1_find_entry {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {P : eval.outcome.Entry → Bool} {π : Place}
    {l : List eval.outcome.Entry} {es : List Entry} (h : List.Forall₂ (EntryRep nodes cells) l es)
    (hP : ∀ e x, EntryRep nodes cells e x → (P e = true ↔ x.place = π)) :
    (l.findIdx? P = none → Memo.ofEntries es π = none) ∧
    ∀ k, l.findIdx? P = some k → ∃ e x, l[k]? = some e ∧ EntryRep nodes cells e x ∧
      Memo.ofEntries es π = some x.outcome := by
  induction h with
  | nil => exact ⟨fun _ => s1_ofEntries_nil π, fun k hk => by simp at hk⟩
  | @cons e x l' es' hx _ ih =>
    rw [s1_ofEntries_cons]
    by_cases hp : P e = true
    · have hpl : x.place = π := (hP e x hx).mp hp
      refine ⟨fun hn => by simp [hp] at hn, fun k hk => ?_⟩
      simp only [List.findIdx?_cons, hp, ↓reduceIte, Option.some.injEq] at hk
      subst hk
      exact ⟨e, x, rfl, hx, by simp [hpl]⟩
    · have hpl : ¬ x.place = π := fun hh => hp ((hP e x hx).mpr hh)
      simp only [hpl, ↓reduceIte]
      refine ⟨fun hn => ih.1 ?_, fun k hk => ?_⟩
      · simpa [List.findIdx?_cons, hp] using hn
      · simp only [List.findIdx?_cons, hp, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hk
        obtain ⟨k', hk', rfl⟩ := hk
        obtain ⟨e', x', h1, h2, h3⟩ := ih.2 k' hk'
        exact ⟨e', x', by simpa using h1, h2, h3⟩

theorem s1_wf_frame_inj {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (h : WfHeap nodes cells) : ∀ i j Φ, FrameRep nodes cells i Φ → FrameRep nodes cells j Φ → i = j := by
  obtain ⟨_, _, _, _, _, _, hf, _, _, _, _⟩ := h
  exact hf

/-- Two places of the Rust are equal exactly when the places they stand for are. -/
theorem s1_place_eq {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hwf : WfHeap nodes cells) (hwe : WfExprs nodes) {p q : eval.outcome.Place} {x y : Place}
    (hp : PlaceRep nodes cells p x) (hq : PlaceRep nodes cells q y) :
    (p.frame = q.frame ∧ p.expr = q.expr) ↔ x = y := by
  obtain ⟨hpf, hpe⟩ := hp
  obtain ⟨hqf, hqe⟩ := hq
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1] at hpf
    rw [h2] at hpe
    cases x; cases y
    simp only [Place.mk.injEq]
    exact ⟨Lists.frameFun hpf _ hqf, Lists.exprFun hpe _ hqe⟩
  · rintro rfl
    exact ⟨UScalar.eq_of_val_eq (s1_wf_frame_inj hwf _ _ _ hpf hqf),
      UScalar.eq_of_val_eq (hwe.2.1 _ _ _ hpe hqe)⟩

theorem s1_same_place_spec {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hwf : WfHeap nodes cells) (hwe : WfExprs nodes) {p q : eval.outcome.Place} {x y : Place}
    (hp : PlaceRep nodes cells p x) (hq : PlaceRep nodes cells q y) :
    eval.outcome.same_place p q ⦃ r => r = true ↔ x = y ⦄ := by
  rw [← s1_place_eq hwf hwe hp hq]
  unfold eval.outcome.same_place
  by_cases h : p.frame = q.frame <;> simp [h]

theorem s1_index_entry (memo : eval.outcome.Memo) (i : Usize) (e : eval.outcome.Entry)
    (h : memo.entries.val[i.val]? = some e) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.outcome.Entry) memo.entries i
      = ok e := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

theorem s1_get_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes) {memo : eval.outcome.Memo}
    {es : List Entry} (hm : MemoRep nodes heap.cells.val memo es) {place : eval.outcome.Place}
    {π : Place} (hp : PlaceRep nodes heap.cells.val place π) :
    eval.reads.get memo place ⦃ r =>
      OptOutcomeRep nodes heap.cells.val r (Memo.ofEntries es π) ⦄ := by
  let P : eval.outcome.Entry → Bool := fun e => decide (e.place.frame = place.frame ∧
    e.place.expr = place.expr)
  have hP : ∀ c ∈ memo.entries.val, eval.outcome.same_place c.place place = ok (P c) := by
    intro c _
    unfold eval.outcome.same_place
    by_cases h : c.place.frame = place.frame <;> simp [P, h]
  have hP' : ∀ e x, EntryRep nodes heap.cells.val e x → (P e = true ↔ x.place = π) := by
    intro e x hx
    simp only [P, decide_eq_true_eq]
    exact s1_place_eq hwf hwe hx.1 hp
  have hfind := s1_index_of_loop memo place P hP none 0#usize (by simp) (by simp [Option.guard])
  have hent := s1_find_entry hm hP'
  unfold eval.reads.get eval.outcome.Memo.index_of
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    have := hent.1 ho.symm
    simp [this, OptOutcomeRep]
  | some i =>
    simp only [Option.map_some] at ho
    obtain ⟨e, x, h1, h2, h3⟩ := hent.2 i.val ho.symm
    have hix : memo.entries.index_usize i = ok e := by
      simp [alloc.vec.Vec.index_usize, h1]
    simp only [hix, bind_ok, spec_ok]
    rw [h3]
    exact h2.2.1

end Lemma.Link
