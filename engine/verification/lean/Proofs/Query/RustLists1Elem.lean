module

public import Proofs.Query.RustLists1Comp
public import Proofs.Query.RustOutcome
public import Proofs.Steps.CursorBase
public import Proofs.Steps.ListsFound
public import Proofs.Steps.ListsOperand

/-! The element places and forcing of
`astep/lists.rs`.

- `length_spec`: `length` is the number of elements of the list.
- `element_places_spec`: `element_places` gives the thunks of the elements and their places with
  an expression, `elementPlaces` (three new cells per element at most).
- `thunk_read_ready`, `thunk_read_pending`: a ready thunk gives its value, a pending one its place.
- `forced_of_ready`, `forced_of_pending`: what forcing an element may give: a ready thunk its value as a rep
  (`ARep.ofOutcome`) and no place; a pending one the rep of its place when it is not empty, with the
  place; none when it is empty; `Err` with the place exactly when it is not given. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- `length`: the number of elements of a list or a table. -/
theorem length_spec (list : Usize) {x : Value} {ts : List Thunk}
    (hx : ValueRep nodes heap list.val x) (hts : x.asList? = some ts) :
    eval.query.astep.lists.length heap list ⦃ n => n.val = ts.length ⦄ := by
  unfold eval.query.astep.lists.length
  obtain ⟨o, ho, hov⟩ := spec_imp_exists (list_len_spec (nodes := nodes) heap list x hx)
  rw [ho, bind_ok]
  rw [hts] at hov
  cases o with
  | none => simp at hov
  | some n =>
    simp only [spec_ok, -reduceCtorEq]
    simpa using hov

theorem elementPlaces_take_succ {op : Expr} {Φ : Ir.Frame} {ts : List Thunk} {cond : Expr} {k : Nat}
    (hk : k < ts.length) :
    (elementPlaces op Φ ts cond).take (k + 1) =
      (elementPlaces op Φ ts cond).take k ++ [⟨Φ.extend op ts[k] (k + 1), cond⟩] := by
  rw [List.take_add_one, elementPlaces_get, List.getElem?_eq_getElem hk]
  rfl

/-- **`element_places`**: the thunks of the elements of the list and the places of `expr` in their
frames (`elementPlaces`), at most three new cells per element. -/
theorem element_places_spec (hw : WfHeap nodes heap) (hprog : WfExprs nodes)
    (hroom : ListRoom heap) (place : eval.outcome.Place) (list expr : Usize) {x : Value}
    {ts : List Thunk} {Φ : Ir.Frame} {op cond : Expr}
    (hx : ValueRep nodes heap list.val x) (hts : x.asList? = some ts)
    (hΦ : FrameRep nodes heap place.frame.val Φ) (hop : ExprRep nodes place.expr.val op)
    (he : ExprRep nodes expr.val cond) :
    eval.query.astep.lists.element_places heap place list expr ⦃ r =>
      Grew nodes heap r.2 (3 * ts.length) ∧ List.Forall₂ (fun (i : Usize) t => ThunkRep nodes r.2 i.val t) r.1.1.val ts ∧
      List.Forall₂ (PlaceRep nodes r.2) r.1.2.val (elementPlaces op Φ ts cond) ⦄ := by
  have hlen : ts.length ≤ stepRoom := hroom.asList_len hx hts
  have hr1 : heap.cells.val.length ≤ heapRoom := hroom.1
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  unfold eval.query.astep.lists.element_places
  obtain ⟨n, hn, hnv⟩ := spec_imp_exists (length_spec (nodes := nodes) (heap := heap) list hx hts)
  rw [hn, bind_ok]
  have hel : (elementPlaces op Φ ts cond).length = ts.length := by simp [elementPlaces]
  refine spec_bind (Pₘ := fun (y : eval.heap.Heap × alloc.vec.Vec Usize ×
      alloc.vec.Vec eval.outcome.Place) =>
      Grew nodes heap y.1 (3 * ts.length) ∧ List.Forall₂ (fun (i : Usize) t => ThunkRep nodes y.1 i.val t) y.2.1.val ts ∧
      List.Forall₂ (PlaceRep nodes y.1) y.2.2.val (elementPlaces op Φ ts cond)) ?_ ?_
  · unfold eval.query.astep.lists.element_places_loop
    apply loop.spec_decr_nat
      (measure := fun y : eval.heap.Heap × alloc.vec.Vec Usize × alloc.vec.Vec eval.outcome.Place ×
        Usize => ts.length - y.2.2.2.val)
      (inv := fun y => y.2.2.2.val ≤ ts.length ∧ Grew nodes heap y.1 (3 * y.2.2.2.val) ∧
        List.Forall₂ (fun (i : Usize) t => ThunkRep nodes y.1 i.val t) y.2.1.val (ts.take y.2.2.2.val) ∧
        List.Forall₂ (PlaceRep nodes y.1) y.2.2.1.val
          ((elementPlaces op Φ ts cond).take y.2.2.2.val))
    · rintro ⟨h, tv, pv, k⟩ ⟨hk, hg, htv, hpv⟩
      dsimp only at hk hg htv hpv ⊢
      unfold eval.query.astep.lists.element_places_loop.body
      by_cases hkn : k.val < ts.length
      · have hlt : k < n := by show k.val < n.val; omega
        simp only [hlt, ↓reduceIte]
        have hc := hg.2.2.1
        obtain ⟨⟨t, h1⟩, hel1, hg1, ht⟩ := spec_imp_exists
          (element_spec h list k x ts hg.2.1 (by omega) (heapExtends_value hg.1 hx) hts hkn)
        rw [hel1, bind_ok]
        simp only [Std.uncurry_apply_pair]
        obtain ⟨tv1, htp, htv1⟩ := Lemma.Link.gv_push_ok tv t (by
          have := htv.length_eq
          simp only [List.length_take] at this
          omega)
        rw [htp, bind_ok]
        obtain ⟨i, hi, hiv⟩ := Cursor.usize_succ (k := k) (by omega)
        rw [hi, bind_ok]
        have hg01 : Grew nodes heap h1 (3 * k.val + 2) := hg.trans hg1
        have hnat : WordRep i (k.val + 1) := ⟨hiv, by unfold wordLimit; scalar_tac⟩
        obtain ⟨⟨p, h2⟩, hep, hg2, hp⟩ := spec_imp_exists
          (element_place_spec h1 place.expr place.frame t i expr Φ op ts[k.val] (k.val + 1) cond
            hg1.2.1 hprog (by have := hg01.2.2.1; omega) (heapExtends_frame hg01.1 hΦ) hop ht hnat
            he)
        rw [hep, bind_ok]
        simp only [Std.uncurry_apply_pair]
        obtain ⟨pv1, hpp, hpv1⟩ := Lemma.Link.gv_push_ok pv p (by
          have := hpv.length_eq
          simp only [List.length_take] at this
          omega)
        rw [hpp, bind_ok, spec_ok]
        have hg02 : Grew nodes heap h2 (3 * (k.val + 1)) := (hg01.trans hg2).mono (by omega)
        refine ⟨⟨by rw [hiv]; omega, by rw [hiv]; exact hg02, ?_, ?_⟩, by rw [hiv]; omega⟩
        · rw [htv1, hiv, List.take_add_one, List.getElem?_eq_getElem hkn]
          exact List.rel_append (htv.imp fun _ _ h => heapExtends_thunk (heapExtends_trans hg1.1 hg2.1) h)
            (.cons (heapExtends_thunk hg2.1 ht) .nil)
        · rw [hpv1, hiv, elementPlaces_take_succ hkn]
          exact List.rel_append
            (hpv.imp fun _ _ h => placeRep_mono (nodesMono_refl nodes) (heapExtends_trans hg1.1 hg2.1) h)
            (.cons hp .nil)
      · have hnk : ¬ k < n := by intro h'; have : k.val < n.val := h'; omega
        simp only [hnk, ↓reduceIte, spec_ok]
        have hke : k.val = ts.length := by omega
        rw [hke] at hg htv hpv
        rw [List.take_length] at htv
        rw [← hel, List.take_length] at hpv
        exact ⟨hg, htv, hpv⟩
    · refine ⟨by simp, by simpa using Grew.refl hw, by simp, by simp⟩
  · rintro ⟨h1, tv, pv⟩ hpost
    simp only [Std.uncurry_apply_pair, spec_ok]
    exact hpost

/-- `thunk_read` of a ready thunk: its value. -/
theorem thunk_read_ready {t : Usize} {u : Value} (ht : ThunkRep nodes heap t.val (.ready u)) :
    eval.query.astep.lists.thunk_read heap t ⦃ r =>
      ∃ v, r = .Ok v ∧ ValueRep nodes heap v.val u ⦄ := by
  unfold eval.query.astep.lists.thunk_read
  cases ht with
  | ready h hv =>
    rw [given_index_cell heap t _ h, bind_ok]
    exact (spec_ok _).mpr ⟨_, rfl, hv⟩

/-- `thunk_read` of a pending thunk: its place. -/
theorem thunk_read_pending {t : Usize} {e : Expr} {Ψ : Ir.Frame}
    (ht : ThunkRep nodes heap t.val (.pending e Ψ)) :
    eval.query.astep.lists.thunk_read heap t ⦃ r =>
      ∃ p, r = .Err p ∧ PlaceRep nodes heap p ⟨Ψ, e⟩ ⦄ := by
  unfold eval.query.astep.lists.thunk_read
  cases ht with
  | pending h he hf =>
    rw [given_index_cell heap t _ h, bind_ok]
    exact (spec_ok _).mpr ⟨_, rfl, hf, he⟩

/-- **`forced_of` of a ready thunk**: its value as a rep, no place, the heap unchanged. -/
theorem forced_of_ready (hw : WfHeap nodes heap) {look : eval.query.astep.Look} {t : Usize}
    {u : Value} (ht : ThunkRep nodes heap t.val (.ready u)) :
    eval.query.astep.lists.forced_of heap look t ⦃ r => r.2 = heap ∧
      ∃ a, r.1 = .Ok (some (a, none)) ∧ RepRep nodes heap a (ARep.ofOutcome (.val u)) ⦄ := by
  unfold eval.query.astep.lists.forced_of
  obtain ⟨r, hr, v, rfl, hv⟩ := spec_imp_exists (thunk_read_ready ht)
  rw [hr, bind_ok]
  obtain ⟨a, ha, har⟩ := spec_imp_exists
    (rep_of_outcome_spec hw (OutcomeRep.val (x := u) (v := v) hv))
  simp only
  rw [ha, bind_ok]
  exact (spec_ok _).mpr ⟨rfl, a, rfl, har⟩

/-- **`forced_of` of a pending thunk**: the heap unchanged; `Err` only with its place, when the place
is not given (and `Ok` only when it is); none when the rep of the place is empty; else that rep
and the place. -/
theorem forced_of_pending (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    {look : eval.query.astep.Look} {gv : List Place} {R : Place → ARec}
    (hrr : ReadRepsRep nodes heap look.reps gv R)
    (hsz : ∀ ρ ∈ gv, (R ρ).rep.size + 2 ≤ Usize.max)
    {t : Usize} {e : Expr} {Ψ : Ir.Frame} (ht : ThunkRep nodes heap t.val (.pending e Ψ)) :
    eval.query.astep.lists.forced_of heap look t ⦃ r => r.2 = heap ∧
      (∀ x, r.1 = .Err x → ∃ q, x = .Need q ∧ PlaceRep nodes heap q ⟨Ψ, e⟩ ∧ (⟨Ψ, e⟩ : Place) ∉ gv) ∧
      (∀ y, r.1 = .Ok y → (⟨Ψ, e⟩ : Place) ∈ gv ∧
        (y = none ↔ (R ⟨Ψ, e⟩).rep.isEmptyB = true) ∧
        ∀ a q, y = some (a, q) → RepRep nodes heap a (R ⟨Ψ, e⟩).rep ∧
          ∃ p, q = some p ∧ PlaceRep nodes heap p ⟨Ψ, e⟩) ⦄ := by
  unfold eval.query.astep.lists.forced_of
  obtain ⟨r, hr, p, rfl, hp⟩ := spec_imp_exists (thunk_read_pending ht)
  rw [hr, bind_ok]
  simp only
  obtain ⟨r1, hr1, hr1e, hr1o⟩ := spec_imp_exists (rep_of_spec hn hw hrr hp)
  rw [hr1, bind_ok]
  cases r1 with
  | Err q' =>
    obtain ⟨hq', hπg⟩ := (hr1e q').mp rfl
    simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err']
    refine (spec_ok _).mpr ⟨rfl, fun q hq => ?_, fun y hy => by cases hy⟩
    cases hq
    exact ⟨p, hq', hp, hπg⟩
  | Ok val =>
    obtain ⟨hπg, hvr⟩ := hr1o val rfl
    simp only [QueryWorld.branch_ok', bind_ok]
    obtain ⟨b, hb, hbv⟩ := spec_imp_exists (rep_isEmptyB_spec hvr)
    rw [hb, bind_ok]
    cases b with
    | true =>
      simp only [↓reduceIte]
      refine (spec_ok _).mpr ⟨rfl, (fun q hq => by cases hq), fun y hy => ?_⟩
      cases hy
      exact ⟨hπg, ⟨fun _ => hbv.symm, fun _ => rfl⟩, fun a q h => by cases h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨r2, hr2, hr2v⟩ := spec_imp_exists (rep_copy_spec hvr (hsz _ hπg))
      rw [hr2, bind_ok]
      refine (spec_ok _).mpr ⟨rfl, (fun q hq => by cases hq), fun y hy => ?_⟩
      cases hy
      refine ⟨hπg, ⟨(fun h => by cases h), (fun h => by rw [← hbv] at h; cases h)⟩,
        fun a q h => ?_⟩
      cases h
      exact ⟨hr2v, p, rfl, hp⟩

end Lemma.Link.QueryLists
