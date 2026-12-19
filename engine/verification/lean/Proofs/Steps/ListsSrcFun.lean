module
public import Proofs.Steps.ListsHeapFun
public import Proofs.Memo.Index

/-! An id stands for one subject, source, outcome and place; the memo gives the outcome
of the entry of a place (`memo_get_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir

theorem forall₂_fun {α β : Type} {R : α → β → Prop} (hf : ∀ a x y, R a x → R a y → x = y)
    {l : List α} {a b : List β} (h : List.Forall₂ R l a) (h' : List.Forall₂ R l b) : a = b := by
  induction h generalizing b with
  | nil => cases h'; rfl
  | cons hx _ ih =>
    cases h' with
    | cons hx' hr' => rw [hf _ _ _ hx hx', ih hr']

theorem valuesFun {nodes : List ir.program.Node} {heap : eval.heap.Heap} {l : List Nat}
    {a b : List Value} (h : List.Forall₂ (ValueRep nodes heap) l a)
    (h' : List.Forall₂ (ValueRep nodes heap) l b) : a = b :=
  forall₂_fun (R := ValueRep nodes heap) (fun _ _ _ hx hy => valueFun hx _ hy) h h'

theorem thunksFun {nodes : List ir.program.Node} {heap : eval.heap.Heap} {l : List Nat}
    {a b : List Ir.Thunk} (h : List.Forall₂ (ThunkRep nodes heap) l a)
    (h' : List.Forall₂ (ThunkRep nodes heap) l b) : a = b :=
  forall₂_fun (R := ThunkRep nodes heap) (fun _ _ _ hx hy => thunkFun hx _ hy) h h'

theorem subjectFun {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {s s' : Subject} (h : SubjectRep nodes heap i s) (h' : SubjectRep nodes heap i s') : s = s' := by
  cases h with
  | mk h hp hm _ hb =>
    cases h' with
    | mk h' hp' hm' _ hb' =>
      cases cell_eq h h'
      rw [pathFun hp _ hp', optNatRep_fun hm hm']
      have hb2 := forall₂_fun (R := fun (e : eval.heap.Enclosing) (p : Expr × Nat) =>
          ExprRep nodes e.operator.val p.1 ∧ WordRep e.position p.2) (fun e x y hx hy =>
          Prod.ext (exprFun hx.1 _ hy.1) (hx.2.1.symm.trans hy.2.1)) hb hb'
      rw [hb2]

theorem reqFun {nodes : List ir.program.Node} {heap : eval.heap.Heap} {r : eval.heap.Req}
    {q q' : Requirement} (h : ReqRep nodes heap r q) (h' : ReqRep nodes heap r q') : q = q' := by
  cases r <;> cases q <;> cases q' <;> simp only [ReqRep] at h h' <;> try rfl
  · obtain ⟨t, ht, hT⟩ := h
    obtain ⟨t', ht', hT'⟩ := h'
    rw [ht] at ht'
    cases ht'
    rw [tyRep_fun hT hT']
  · rw [valueFun h _ h']
  · rw [← h.1, ← h'.1, valuesFun h.2.2 h'.2.2]
  · rw [← h, ← h']
  · rw [← h.1, ← h'.1, valuesFun h.2.2 h'.2.2]
  · obtain ⟨hm, hu, q, hq, -, rfl⟩ := h
    obtain ⟨hm', hu', q', hq', -, rfl⟩ := h'
    rw [natRep_fun hm hm', natRep_fun hu hu', numberRep_fun hq hq']
  · rw [natRep_fun h.1 h'.1, natRep_fun h.2.1 h'.2.1, valueFun h.2.2 _ h'.2.2]
  · rw [valueFun h _ h']
  · rw [valuesFun h.2 h'.2]
  · rw [valueFun h _ h']
  · rw [valuesFun h.2 h'.2]
  · rw [natRep_fun h.1 h'.1, valuesFun h.2.2 h'.2.2]

/-- The requirement that a rule builds (`eval.heap.Requirement`, whose ids are in vectors of its own
and whose number is a rational) is the requirement `q`: the meaning of `ReqRep` for a requirement
that is not yet a cell of the heap. -/
def RequirementRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.heap.Requirement → Requirement → Prop
  | .Present, .present => True
  | .Shape t, .shape T => TyRep t T
  | .DivisorNotZero, .divisorNotZero => True
  | .StepPositive u, .stepPositive v => ValueRep nodes heap u.val v
  | .InsideDomain o vs, .insideDomain op ws =>
    opIr o = op ∧ List.Forall₂ (ValueRep nodes heap) (ids vs) ws
  | .WithinExactLimit o, .withinExactLimit op => opIr o = op
  | .PrecisionEnough o vs, .precisionEnough op ws =>
    opIr o = op ∧ List.Forall₂ (ValueRep nodes heap) (ids vs) ws
  | .ScalePositive m u q, .scalePositive m' u' s =>
    NatRep m m' ∧ NatRep u u' ∧ Rational.Valid q ∧ Rational.toQ q = s
  | .ListNotEmpty, .listNotEmpty => True
  | .ExactScalePositive m u x, .exactScalePositive m' u' v =>
    NatRep m m' ∧ NatRep u u' ∧ ValueRep nodes heap x.val v
  | .CountWhole u, .countWhole v => ValueRep nodes heap u.val v
  | .Match vs, .match_ ws => List.Forall₂ (ValueRep nodes heap) (ids vs) ws
  | .KeyContainsValue u, .keyContainsValue v => ValueRep nodes heap u.val v
  | .KeysDistinct a, .keysDistinct x => List.Forall₂ (ValueRep nodes heap) (ids a) x
  | .Stated g vs, .stated g' ws => NatRep g g' ∧ List.Forall₂ (ValueRep nodes heap) (ids vs) ws
  | _, _ => False

theorem sourceFun {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {s s' : Source} (h : SourceRep nodes heap i s) (h' : SourceRep nodes heap i s') : s = s' := by
  cases h with
  | mk h hs hr =>
    cases h' with
    | mk h' hs' hr' =>
      cases cell_eq h h'
      rw [subjectFun hs hs', reqFun hr hr']

theorem sourcesFun {nodes : List ir.program.Node} {heap : eval.heap.Heap} {l : List Nat}
    {a b : List Source} (h : List.Forall₂ (SourceRep nodes heap) l a)
    (h' : List.Forall₂ (SourceRep nodes heap) l b) : a = b :=
  forall₂_fun (R := SourceRep nodes heap) (fun _ _ _ hx hy => sourceFun hx hy) h h'

theorem sourcesRepFun {nodes : List ir.program.Node} {heap : eval.heap.Heap} {i : Nat}
    {a b : List Source} (h : SourcesRep nodes heap i a) (h' : SourcesRep nodes heap i b) :
    a = b := by
  obtain ⟨s, hs, -, ha⟩ := h
  obtain ⟨s', hs', -, hb⟩ := h'
  rw [hs] at hs'
  cases hs'
  exact sourcesFun ha hb

theorem outcomeFun {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {o : eval.outcome.Outcome} {x y : Outcome} (h : OutcomeRep nodes heap o x)
    (h' : OutcomeRep nodes heap o y) : x = y := by
  cases h with
  | val hv =>
    cases h' with
    | val hv' => rw [valueFun hv _ hv']
  | violation hne h =>
    cases h' with
    | violation hne' h' => simp [sourcesRepFun h h']

theorem placeFun {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {p : eval.outcome.Place} {x y : Place} (h : PlaceRep nodes heap p x) (h' : PlaceRep nodes heap p y) :
    x = y := by
  obtain ⟨hf, he⟩ := h
  obtain ⟨hf', he'⟩ := h'
  cases x; cases y
  simp only [Place.mk.injEq]
  exact ⟨frameFun hf _ hf', exprFun he _ he'⟩

theorem placesFun {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {l : List eval.outcome.Place} {a b : List Place} (h : List.Forall₂ (PlaceRep nodes heap) l a)
    (h' : List.Forall₂ (PlaceRep nodes heap) l b) : a = b :=
  forall₂_fun (R := PlaceRep nodes heap) (fun _ _ _ hx hy => placeFun hx hy) h h'

/-- The item at a position of the left list of a relation has a related item at the position of the
right one. -/
theorem forall₂_getElem?_left {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {i : Nat} {a : α} (hi : l[i]? = some a) :
    ∃ b, m[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hr _ ih =>
    cases i with
    | zero => simp at hi; subst hi; exact ⟨_, rfl, hr⟩
    | succ i => simpa using ih (by simpa using hi)

/-- The item at a position of the right list of a relation has a related item at the position of
the left one. -/
theorem forall₂_getElem?_right {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {i : Nat} {b : β} (hi : m[i]? = some b) :
    ∃ a, l[i]? = some a ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hr _ ih =>
    cases i with
    | zero => simp at hi; subst hi; exact ⟨_, rfl, hr⟩
    | succ i => simpa using ih (by simpa using hi)

/-- Two places of the Rust are equal exactly when the places they stand for are. -/
theorem placeRep_eq_iff {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes) {p q : eval.outcome.Place} {x y : Place}
    (hp : PlaceRep nodes heap p x) (hq : PlaceRep nodes heap q y) : p = q ↔ x = y := by
  constructor
  · rintro rfl
    exact placeFun hp hq
  · rintro rfl
    rw [MemoSpec.place_eq_iff]
    exact ⟨UScalar.eq_of_val_eq (hwf.2.2.2.2.2.2.1 _ _ _ hp.1 hq.1),
      UScalar.eq_of_val_eq (hwe.2.1 _ _ _ hp.2 hq.2)⟩

/-- The places of the entries of the memo have no duplicates when those of the entries they stand
for have none. -/
theorem entries_nodup {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes) {E : List eval.outcome.Entry}
    {es : List Entry} (h : List.Forall₂ (EntryRep nodes heap) E es)
    (hnd : (es.map (·.place)).Nodup) : (E.map (·.place)).Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons e x E' es' hx _ ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd ⊢
    refine ⟨?_, ih hnd.2⟩
    rintro ⟨e', he', hpl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he'
    obtain ⟨x', hx'm, hx'⟩ := forall₂_getElem?_left ‹List.Forall₂ _ E' es'› hi
    exact hnd.1 ⟨x', List.mem_of_getElem? hx'm, ((placeRep_eq_iff hwf hwe hx'.1 hx.1).mp hpl)⟩

/-- The outcome of the entry at a position of entries whose places have no duplicates. -/
theorem ofEntries_getElem {es : List Entry} (hnd : (es.map (·.place)).Nodup) {i : Nat} {x : Entry}
    (h : es[i]? = some x) : Memo.ofEntries es x.place = some x.outcome := by
  induction es generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [Memo.ofEntries]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      have hne : ¬ y.place = x.place := fun hyx =>
        hnd.1 ⟨x, List.mem_of_getElem? h, hyx.symm⟩
      have := ih hnd.2 h
      simp only [Memo.ofEntries] at this ⊢
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact this

/-- The place that no entry has has no outcome. -/
theorem ofEntries_none {es : List Entry} {π : Place} (h : ∀ x ∈ es, x.place ≠ π) :
    Memo.ofEntries es π = none := by
  simp only [Memo.ofEntries, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
  exact h

/-- `get`: the outcome of the entry of a place, by the index of the memo
(`MemoSpec.index_of_spec`), when the entries have no two of a place. -/
theorem memo_get_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes) {memo : eval.outcome.Memo}
    {es : List Entry} (hm : MemoEntriesRep nodes heap memo es) (hnd : (es.map (·.place)).Nodup)
    {place : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap place π) :
    eval.reads.get memo place ⦃ r => OptOutcomeRep nodes heap r (Memo.ofEntries es π) ⦄ := by
  unfold eval.reads.get
  obtain ⟨o, ho, hf⟩ := spec_imp_exists (MemoSpec.index_of_spec memo place hm.2)
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp only [core.option.Option.map_none, spec_ok]
    have : Memo.ofEntries es π = none := by
      apply ofEntries_none
      intro x hx hxπ
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
      obtain ⟨e, he, hex⟩ := forall₂_getElem?_right hm.1 hi
      exact hf i e he ((placeRep_eq_iff hwf hwe hex.1 hp).mpr hxπ)
    rw [this]
    trivial
  | some i =>
    obtain ⟨e, he, hep⟩ := hf
    obtain ⟨x, hx, hex⟩ := forall₂_getElem?_left hm.1 he
    simp only [core.option.Option.map_some,
      eval.reads.get.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOutcome,
      eval.reads.get.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOutcome.call_once]
    have hix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.outcome.Entry)
        memo.entries i = ok e := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, he]
    simp only [hix, bind_ok, bind_tc_ok, spec_ok]
    have hxπ : x.place = π := (placeRep_eq_iff hwf hwe hex.1 hp).mp hep
    rw [← hxπ, ofEntries_getElem hnd hx]
    exact hex.2

end Lemma.Link.Lists
