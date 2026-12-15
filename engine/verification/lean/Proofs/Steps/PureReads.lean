module
public import Proofs.Steps.PureSources

/-! Package S1: reading the memo (`engine/src/core/eval/reads.rs`, `engine/src/core/eval/outcome.rs`): `get`,
`gather` and `force` against `Memo.ofEntries`, `Gets` and `Forces`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

open Classical in
theorem s1_ofEntries_cons (e : Entry) (es : List Entry) (π : Place) :
    Memo.ofEntries (e :: es) π = if e.place = π then some e.outcome else Memo.ofEntries es π := by
  unfold Memo.ofEntries
  by_cases h : e.place = π <;> simp [h]

theorem s1_ofEntries_nil (π : Place) : Memo.ofEntries [] π = none := by
  simp [Memo.ofEntries]

open Classical in
/-- What the first entry of a place is, in the Rust and in the Lean. -/
theorem s1_find_entry {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {P : eval.outcome.Entry → Bool} {π : Place}
    {l : List eval.outcome.Entry} {es : List Entry} (h : List.Forall₂ (EntryRep nodes heap) l es)
    (hP : ∀ e x, EntryRep nodes heap e x → (P e = true ↔ x.place = π)) :
    (l.findIdx? P = none → Memo.ofEntries es π = none) ∧
    ∀ k, l.findIdx? P = some k → ∃ e x, l[k]? = some e ∧ EntryRep nodes heap e x ∧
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

theorem s1_wf_frame_inj {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (h : WfHeap nodes heap) : ∀ i j Φ, FrameRep nodes heap i Φ → FrameRep nodes heap j Φ → i = j := by
  obtain ⟨_, _, _, _, _, _, hf, _, _, _, _⟩ := h
  exact hf

/-- Two places of the Rust are equal exactly when the places they stand for are. -/
theorem s1_place_eq {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes) {p q : eval.outcome.Place} {x y : Place}
    (hp : PlaceRep nodes heap p x) (hq : PlaceRep nodes heap q y) :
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

theorem s1_same_place_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes) {p q : eval.outcome.Place} {x y : Place}
    (hp : PlaceRep nodes heap p x) (hq : PlaceRep nodes heap q y) :
    eval.outcome.same_place p q ⦃ r => r = true ↔ x = y ⦄ := by
  rw [← s1_place_eq hwf hwe hp hq]
  unfold eval.outcome.same_place
  by_cases h : p.frame = q.frame <;> simp [h]

theorem s1_index_entry (memo : eval.outcome.Memo) (i : Usize) (e : eval.outcome.Entry)
    (h : memo.entries.val[i.val]? = some e) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.outcome.Entry) memo.entries i
      = ok e := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

/-- `get`: the outcome of the entry of a place (`Lists.memo_get_spec`). -/
theorem s1_get_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes) {memo : eval.outcome.Memo}
    {es : List Entry} (hm : Lists.MemoReads nodes heap memo es)
    {place : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap place π) :
    eval.reads.get memo place ⦃ r =>
      OptOutcomeRep nodes heap r (Memo.ofEntries es π) ⦄ :=
  Lists.memo_get_spec hwf hwe hm.1 hm.2 hp

end Lemma.Link
