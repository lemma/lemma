module
public import Proofs.Steps.ListsMemo
public import Proofs.Steps.PureOrders
public import Proofs.Steps.ListsBKeep

/-! Package S3 part B: `Pure.sortThunks`, the stable sort of the thunks by the operand values of
their keys (`eval.lists.sort_thunks`: an insertion sort that finds the place of each element). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The element `x` goes after the element `y` of a sorted list (`insertStable` goes on past it). -/
def lbCont (d : Bool) (x y : Value) : Bool :=
  if d then opCmp y x != some .lt else opCmp y x != some .gt

theorem lb_insertIdx {α : Type} (l : List α) (x : α) :
    ∀ (a : Nat), a ≤ l.length → l.insertIdx a x = l.take a ++ x :: l.drop a := by
  induction l with
  | nil =>
    intro a ha
    have : a = 0 := by simpa using ha
    subst this; simp
  | cons y ys ih =>
    intro a ha
    cases a with
    | zero => simp
    | succ a' =>
      rw [List.insertIdx_succ_cons, ih a' (by simpa using ha)]
      simp

/-- The index at which an element is inserted: the elements before it go before, the element at it
does not. -/
def InsertAt (d : Bool) (x : Value) (acc : List (Value × Thunk)) (a : Nat) : Prop :=
  a ≤ acc.length ∧ (∀ j y, acc[j]? = some y → j < a → lbCont d x y.1 = true) ∧
    ∀ y, acc[a]? = some y → lbCont d x y.1 = false

theorem lb_insertStable_eq (d : Bool) (x : Value × Thunk) :
    ∀ (acc : List (Value × Thunk)) (a : Nat), InsertAt d x.1 acc a →
      insertStable d x acc = acc.take a ++ x :: acc.drop a
  | [], a, ha => by
    have : a = 0 := by simpa [InsertAt] using ha.1
    subst this; simp [insertStable]
  | y :: ys, 0, ha => by
    have := ha.2.2 y (by simp)
    simp only [insertStable]
    rw [show (if d = true then opCmp y.1 x.1 != some Ordering.lt
        else opCmp y.1 x.1 != some Ordering.gt) = lbCont d x.1 y.1 from rfl, this]
    simp
  | y :: ys, a + 1, ha => by
    have hc : lbCont d x.1 y.1 = true := ha.2.1 0 y (by simp) (by omega)
    have := lb_insertStable_eq d x ys a ⟨by simpa using ha.1,
      fun j z hj hja => ha.2.1 (j + 1) z (by simpa using hj) (by omega),
      fun z hz => ha.2.2 z (by simpa using hz)⟩
    simp only [insertStable]
    rw [show (if d = true then opCmp y.1 x.1 != some Ordering.lt
        else opCmp y.1 x.1 != some Ordering.gt) = lbCont d x.1 y.1 from rfl, hc]
    simp [this]

theorem lb_after_eq (d : Bool) (r : Option math.orders.Order) (p : Option Ordering) :
    (match r, p with
      | none, none => True
      | some o, some q => OrderingRep o q
      | _, _ => False) →
    (if d = true then
      (match r with
        | none => ok false
        | some o => match o with
          | math.orders.Order.Less => ok true
          | math.orders.Order.Equal => ok false
          | math.orders.Order.Greater => ok false)
     else
      (match r with
        | none => ok false
        | some o => match o with
          | math.orders.Order.Less => ok false
          | math.orders.Order.Equal => ok false
          | math.orders.Order.Greater => ok true) : Result Bool) =
    ok (!(if d then p != some .lt else p != some .gt)) := by
  intro h
  rcases r with _ | o <;> rcases p with _ | q
  · cases d <;> simp
  · exact False.elim h
  · exact False.elim h
  · cases o <;> cases q <;> first | exact False.elim h | (cases d <;> simp)

theorem lb_sort_inner_spec {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} (hP : PureEnv ctx heap c) (d : Bool) (ks : Slice Usize)
    (sorted_keys sorted : alloc.vec.Vec Usize) (acc : List (Value × Thunk)) (i : Usize)
    (hik : i.val < ks.val.length) (x : Value)
    (hx : ValueRep ctx.program.exprs.nodes.val heap.cells.val ks.val[i.val].val x)
    (hkeys : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids sorted_keys) (acc.map (·.1)))
    (hlen : sorted.val.length = sorted_keys.val.length)
    (at0 : Usize) (passing : Bool) (hat : at0.val ≤ sorted.val.length)
    (hpre : ∀ j y, acc[j]? = some y → j < at0.val → lbCont d x y.1 = true)
    (hpass : passing = false → ∀ y, acc[at0.val]? = some y → lbCont d x y.1 = false) :
    eval.lists.sort_thunks_loop0_loop0 heap d ks sorted_keys sorted i at0 passing ⦃ r =>
      InsertAt d x acc r.val ⦄ := by
  have hl := hkeys.length_eq
  simp only [ids, List.length_map] at hl
  unfold eval.lists.sort_thunks_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Bool) =>
      if q.2 = true then sorted.val.length - q.1.val + 1 else 0)
    (inv := fun q => q.1.val ≤ sorted.val.length ∧
      (∀ j y, acc[j]? = some y → j < q.1.val → lbCont d x y.1 = true) ∧
      (q.2 = false → ∀ y, acc[q.1.val]? = some y → lbCont d x y.1 = false))
  · rintro ⟨a, p⟩ ⟨ha, hpr, hps⟩
    simp only at ha hpr hps ⊢
    unfold eval.lists.sort_thunks_loop0_loop0.body
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨by omega, hpr, hps rfl⟩
    · simp only [↓reduceIte]
      by_cases hlt : a < alloc.vec.Vec.len sorted
      · have hlt' : a.val < sorted.val.length := by
          have : a.val < (alloc.vec.Vec.len sorted).val := hlt
          simpa [alloc.vec.Vec.len] using this
        simp only [hlt, ↓reduceIte]
        have hlt2 : a.val < sorted_keys.val.length := by omega
        rw [Lists.vec_index_ok sorted_keys a _ (List.getElem?_eq_getElem hlt2)]
        simp only [Std.bind_ok]
        step as ⟨i3, hi3⟩
        have hlt3 : a.val < acc.length := by omega
        obtain ⟨ya, hya, hyr⟩ := s1_forall₂_getElem hkeys (i := a.val) (by simpa [ids] using hlt2)
        have hya' : (acc.map (·.1))[a.val]? = some (acc[a.val]'hlt3).1 := by
          simp [List.getElem?_eq_getElem hlt3]
        rw [hya'] at hya
        have hya2 := Option.some.inj hya
        subst hya2
        have hyr' : ValueRep ctx.program.exprs.nodes.val heap.cells.val sorted_keys.val[a.val].val
            (acc[a.val]'hlt3).1 := by
          simpa [ids] using hyr
        have hxr : ValueRep ctx.program.exprs.nodes.val heap.cells.val i3.val x := by rw [hi3]; exact hx
        obtain ⟨r, hr, hm⟩ := pure_opCmp ctx heap c sorted_keys.val[a.val] i3
          (acc[a.val]'hlt3).1 x hP hyr' hxr
        rw [hr]
        simp only [Std.bind_ok]
        obtain ⟨p, hp⟩ : ∃ p, opCmp (acc[a.val]'hlt3).1 x = p := ⟨_, rfl⟩
        rw [hp] at hm
        have hkey : lbCont d x (acc[a.val]'hlt3).1 = (if d then p != some Ordering.lt
            else p != some Ordering.gt) := by simp [lbCont, hp]
        apply spec_bind (Pₘ := fun b => b = !lbCont d x (acc[a.val]'hlt3).1)
        · rcases r with _ | o <;> rcases p with _ | q
          · cases d <;> simp [hkey, spec_ok]
          · exact False.elim hm
          · exact False.elim hm
          · cases o <;> cases q <;>
              first | exact False.elim hm | (cases d <;> simp [hkey, spec_ok])
        · intro b hb
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hco : lbCont d x (acc[a.val]'hlt3).1 = true := by simpa using hb.symm
            step as ⟨at1, hat1⟩
            refine ⟨by omega, fun j y hj hja => ?_, fun h => absurd h (by simp), by simp; omega⟩
            by_cases hje : j = a.val
            · have : y = acc[a.val]'hlt3 := by
                have h1 := List.getElem?_eq_getElem hlt3
                rw [hje] at hj
                rw [hj] at h1
                exact Option.some.inj h1
              rw [this]; exact hco
            · exact hpr j y hj (by omega)
          · simp only [↓reduceIte, spec_ok]
            have hco' : lbCont d x (acc[a.val]'hlt3).1 = false := by simpa using hb.symm
            refine ⟨by omega, hpr, fun _ y hy => ?_, by simp⟩
            have h0 := List.getElem?_eq_getElem hlt3
            rw [hy] at h0
            rw [Option.some.inj h0]
            exact hco'
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hlt' : ¬ a.val < sorted.val.length := by
          intro h; apply hlt
          show a.val < (alloc.vec.Vec.len sorted).val
          simpa [alloc.vec.Vec.len] using h
        have hae : a.val = sorted.val.length := by omega
        refine ⟨by omega, hpr, fun y hy => ?_⟩
        have := (List.getElem?_eq_some_iff.mp hy).1
        omega
  · exact ⟨hat, hpre, hpass⟩

/-- The sorted list after the first `i` elements. -/
def lbAcc (d : Bool) (xs : List Value) (ts' : List Thunk) (i : Nat) : List (Value × Thunk) :=
  ((xs.zip ts').take i).foldl (fun acc x => insertStable d x acc) []

theorem lbAcc_succ (d : Bool) (xs : List Value) (ts' : List Thunk) (i : Nat)
    (hx : i < xs.length) (ht : i < ts'.length) :
    lbAcc d xs ts' (i + 1) = insertStable d (xs[i], ts'[i]) (lbAcc d xs ts' i) := by
  unfold lbAcc
  rw [List.take_add_one, List.foldl_append]
  have : (xs.zip ts')[i]? = some (xs[i], ts'[i]) := by
    simp [List.getElem?_zip_eq_some, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem ht]
  rw [this]
  rfl

theorem lbAcc_full (d : Bool) (xs : List Value) (ts' : List Thunk) (i : Nat)
    (h : min xs.length ts'.length ≤ i) :
    lbAcc d xs ts' i = ((xs.zip ts').foldl (fun acc x => insertStable d x acc) []) := by
  unfold lbAcc
  rw [List.take_of_length_le (by simpa using h)]

theorem lb_insert_rep {α β : Type} {R : α → β → Prop} {L : List α} {M : List β}
    (h : List.Forall₂ R L M) (a : Nat) (y : α) (y' : β) (hy : R y y') :
    List.Forall₂ R (L.take a ++ y :: L.drop a) (M.take a ++ y' :: M.drop a) :=
  List.rel_append (List.forall₂_take a h) (.cons hy (List.forall₂_drop a h))

theorem lb_length_insertStable (d : Bool) (x : Value × Thunk) :
    ∀ acc : List (Value × Thunk), (insertStable d x acc).length = acc.length + 1
  | [] => by simp [insertStable]
  | y :: ys => by
    simp only [insertStable]
    split_ifs <;> simp [lb_length_insertStable d x ys]

theorem lb_acc_length (d : Bool) (xs : List Value) (ts' : List Thunk) :
    ∀ i, i ≤ min xs.length ts'.length → (lbAcc d xs ts' i).length = i
  | 0, _ => by simp [lbAcc]
  | i + 1, h => by
    rw [lbAcc_succ d xs ts' i (by omega) (by omega), lb_length_insertStable,
      lb_acc_length d xs ts' i (by omega)]

theorem lb_rep_get {β : Type} {R : Nat → β → Prop} {l : List Usize} {m : List β}
    (h : List.Forall₂ R (l.map (·.val)) m) (i : Nat) (hi : i < l.length) (hm : i < m.length) :
    R (l[i]).val m[i] := by
  have := (List.forall₂_iff_get.mp h).2 i (by simpa using hi) hm
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_map] at this
  exact this

theorem lb_sort_outer_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hP : PureEnv ctx heap c) (d : Bool) (ts ks : Slice Usize) (ts' : List Thunk) (xs : List Value)
    (hts : List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap.cells.val)
      (ts.val.map (·.val)) ts')
    (hks : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val)
      (ks.val.map (·.val)) xs)
    (sorted_keys sorted : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ ts.val.length ∧ i.val ≤ ks.val.length)
    (hkeys : List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids sorted_keys)
      ((lbAcc d xs ts' i.val).map (·.1)))
    (hths : List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap.cells.val) (ids sorted)
      ((lbAcc d xs ts' i.val).map (·.2)))
    (hlen : sorted.val.length = sorted_keys.val.length) :
    eval.lists.sort_thunks_loop0 heap d ts ks sorted_keys sorted i ⦃ r =>
      List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap.cells.val) (ids r)
        (sortThunks d ts' xs) ⦄ := by
  have hlt := hts.length_eq
  have hlk := hks.length_eq
  simp only [List.length_map] at hlt hlk
  unfold eval.lists.sort_thunks_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × alloc.vec.Vec Usize × Usize) =>
      ts.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ ts.val.length ∧ q.2.2.val ≤ ks.val.length ∧
      List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids q.1)
        ((lbAcc d xs ts' q.2.2.val).map (·.1)) ∧
      List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap.cells.val) (ids q.2.1)
        ((lbAcc d xs ts' q.2.2.val).map (·.2)) ∧ q.2.1.val.length = q.1.val.length)
  · rintro ⟨sk, so, j⟩ ⟨hj1, hj2, hk1, hk2, hl⟩
    simp only at hj1 hj2 hk1 hk2 hl ⊢
    unfold eval.lists.sort_thunks_loop0.body
    have hdone : ¬ (j.val < ts.val.length ∧ j.val < ks.val.length) →
        List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap.cells.val) (ids so)
          (sortThunks d ts' xs) := by
      intro hnot
      have hmin : min xs.length ts'.length ≤ j.val := by omega
      unfold sortThunks
      rw [← lbAcc_full d xs ts' j.val hmin]
      exact hk2
    by_cases h1 : j.val < ts.val.length
    · have h1' : j < Slice.len ts := by
        have := Slice.len_val ts
        show j.val < (Slice.len ts).val
        scalar_tac
      by_cases h2 : j.val < ks.val.length
      · have h2' : j < Slice.len ks := by
          have := Slice.len_val ks
          show j.val < (Slice.len ks).val
          scalar_tac
        simp only [h1', h2', ↓reduceIte]
        have hxj : ValueRep ctx.program.exprs.nodes.val heap.cells.val ks.val[j.val].val
            xs[j.val] := lb_rep_get hks j.val h2 (by omega)
        obtain ⟨at0, hat, hins⟩ := spec_imp_exists
          (lb_sort_inner_spec hP d ks sk so (lbAcc d xs ts' j.val) j h2 xs[j.val] hxj hk1 hl
            0#usize true (by simp) (fun _ _ _ h => absurd h (by simp))
            (fun h => absurd h (by simp)))
        rw [hat]
        simp only [Std.bind_ok]
        have hlsk : sk.val.length = (lbAcc d xs ts' j.val).length := by
          have := hk1.length_eq; simpa [ids] using this
        have hlso : so.val.length = (lbAcc d xs ts' j.val).length := by omega
        have hxj' : j.val < xs.length := by omega
        have htj' : j.val < ts'.length := by omega
        have hacc := lbAcc_succ d xs ts' j.val hxj' htj'
        have hnew := lb_insertStable_eq d (xs[j.val], ts'[j.val]) _ at0.val hins
        have hjt : ThunkRep ctx.program.exprs.nodes.val heap.cells.val
            ts.val[j.val].val ts'[j.val] := lb_rep_get hts j.val h1 (by omega)
        have hacclen : (lbAcc d xs ts' j.val).length = j.val :=
          lb_acc_length d xs ts' j.val (by omega)
        have hskmax : sk.val.length < Usize.max := by
          have := ts.property
          omega
        have hsomax : so.val.length < Usize.max := by omega
        have hmeas : ts.val.length - (j.val + 1) < ts.val.length - j.val := by omega
        have hsuc : lbAcc d xs ts' (j.val + 1) =
            (lbAcc d xs ts' j.val).take at0.val ++ (xs[j.val], ts'[j.val]) ::
              (lbAcc d xs ts' j.val).drop at0.val := by
          rw [hacc]; exact hnew
        by_cases hlt3 : at0 < alloc.vec.Vec.len so
        · have hlt3' : at0.val < so.val.length := by
            have : at0.val < (alloc.vec.Vec.len so).val := hlt3
            simpa [alloc.vec.Vec.len] using this
          simp only [hlt3, ↓reduceIte]
          step as ⟨i4, hi4⟩
          have hsk_at : at0.val < sk.val.length := by omega
          step as ⟨sk2, hsk2⟩
          step as ⟨i5, hi5⟩
          step as ⟨so2, hso2⟩
          step as ⟨j', hj'⟩
          have hi4r : ValueRep ctx.program.exprs.nodes.val heap.cells.val i4.val xs[j.val] := by
            rw [hi4]; exact hxj
          have hi5r : ThunkRep ctx.program.exprs.nodes.val heap.cells.val i5.val ts'[j.val] := by
            rw [hi5]; exact hjt
          have hsk2' : sk2.val = sk.val.take at0.val ++ i4 :: sk.val.drop at0.val := by
            rw [hsk2]; exact lb_insertIdx sk.val i4 at0.val (by omega)
          have hso2' : so2.val = so.val.take at0.val ++ i5 :: so.val.drop at0.val := by
            rw [hso2]; exact lb_insertIdx so.val i5 at0.val (by omega)
          refine ⟨by omega, by omega, ?_, ?_, ?_, by omega⟩
          · rw [hj', hsuc]
            have := lb_insert_rep hk1 at0.val i4.val xs[j.val] hi4r
            simp only [ids, hsk2', List.map_append, List.map_take, List.map_drop,
              List.map_cons] at this ⊢
            simpa [List.map_take, List.map_drop] using this
          · rw [hj', hsuc]
            have := lb_insert_rep hk2 at0.val i5.val ts'[j.val] hi5r
            simp only [ids, hso2', List.map_append, List.map_take, List.map_drop,
              List.map_cons] at this ⊢
            simpa [List.map_take, List.map_drop] using this
          · rw [hso2', hsk2']
            simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
            omega
        · have hat_eq : at0.val = so.val.length := by
            have : ¬ at0.val < so.val.length := by
              intro h; apply hlt3
              show at0.val < (alloc.vec.Vec.len so).val
              simpa [alloc.vec.Vec.len] using h
            have := hins.1
            omega
          simp only [hlt3, ↓reduceIte]
          step as ⟨i4, hi4⟩
          step as ⟨sk2, hsk2⟩
          step as ⟨i5, hi5⟩
          step as ⟨so2, hso2⟩
          step as ⟨j', hj'⟩
          have hi4r : ValueRep ctx.program.exprs.nodes.val heap.cells.val i4.val xs[j.val] := by
            rw [hi4]; exact hxj
          have hi5r : ThunkRep ctx.program.exprs.nodes.val heap.cells.val i5.val ts'[j.val] := by
            rw [hi5]; exact hjt
          have hsk2' : sk2.val = sk.val.take at0.val ++ i4 :: sk.val.drop at0.val := by
            have hat_sk : at0.val = sk.val.length := by omega
            rw [hsk2, hat_sk]
            simp
          have hso2' : so2.val = so.val.take at0.val ++ i5 :: so.val.drop at0.val := by
            rw [hso2, hat_eq]
            simp
          refine ⟨by omega, by omega, ?_, ?_, ?_, by omega⟩
          · rw [hj', hsuc]
            have := lb_insert_rep hk1 at0.val i4.val xs[j.val] hi4r
            simp only [ids, hsk2', List.map_append, List.map_take, List.map_drop,
              List.map_cons] at this ⊢
            simpa [List.map_take, List.map_drop] using this
          · rw [hj', hsuc]
            have := lb_insert_rep hk2 at0.val i5.val ts'[j.val] hi5r
            simp only [ids, hso2', List.map_append, List.map_take, List.map_drop,
              List.map_cons] at this ⊢
            simpa [List.map_take, List.map_drop] using this
          · rw [hso2', hsk2']
            simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
            omega
      · have h2' : ¬ j < Slice.len ks := by
          have := Slice.len_val ks
          intro h; have : j.val < (Slice.len ks).val := h
          scalar_tac
        simp only [h1', h2', ↓reduceIte, spec_ok]
        exact hdone (fun h => h2 h.2)
    · have h1' : ¬ j < Slice.len ts := by
        have := Slice.len_val ts
        intro h; have : j.val < (Slice.len ts).val := h
        scalar_tac
      simp only [h1', ↓reduceIte, spec_ok]
      exact hdone (fun h => h1 h.1)
  · exact ⟨hi.1, hi.2, hkeys, hths, hlen⟩

theorem pure_sortThunks : Pure.sortThunks := by
  intro ctx heap c d ts ks ts' xs hP hts hks
  have h := lb_sort_outer_spec hP d ts ks ts' xs hts hks (alloc.vec.Vec.new Usize)
    (alloc.vec.Vec.new Usize) 0#usize (by simp) (by simp [ids, lbAcc]) (by simp [ids, lbAcc])
    (by simp)
  obtain ⟨r, hr, hp⟩ := spec_imp_exists h
  exact ⟨r, hr, hp⟩

end Lemma.Link
