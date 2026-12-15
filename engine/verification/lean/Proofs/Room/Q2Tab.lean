module
public import Proofs.Room.Q1Cnt
public import Proofs.Plan.Pl2Base

/-! `plan::room` (`query_room`), the tables and vectors of counts: `lookup` and `mem_of` give the
first entry of a label of a definition, zero when there is none; `sup_into` puts the greatest of a
count and that entry in it; `zeros`, `same_counts`, `put_add`, `put_max`, `put_add_all`,
`greatest`; `op_at` and `abs_t` read from the innermost. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

/-- The count zero of the Rust. -/
def zeroC : plan.room.Cnt :=
  { v := 0#u128, ei := 0#u128, el := 0#u128, fa := 0#u128, ee := 0#u128, fe := 0#u128 }

theorem zeroC_rep : CntRep zeroC Room.Cnt.zero :=
  ⟨by simp [zeroC, cl_zero, Room.Cnt.zero], by simp [zeroC, cl_zero, Room.Cnt.zero],
    by simp [zeroC, cl_zero, Room.Cnt.zero], by simp [zeroC, cl_zero, Room.Cnt.zero],
    by simp [zeroC, cl_zero, Room.Cnt.zero], by simp [zeroC, cl_zero, Room.Cnt.zero]⟩

theorem cnt_zero_eq : plan.room.cnt_zero = ok zeroC := rfl

/-- The first entry of the label `l` in a row of a table. -/
def rfind {β : Type} (v : List (Usize × β)) (l : Nat) : Option β :=
  (v.find? fun p => decide (p.1.val = l)).map (·.2)

/-- The row of the definition `d` of a table, empty when there is none. -/
def trow {β : Type} (t : List (alloc.vec.Vec (Usize × β))) (d : Nat) : List (Usize × β) :=
  ((t[d]?).map (·.val)).getD []

/-- The count of the label `l` of the definition `d` of a table (`lookup`). -/
def tget (t : List (alloc.vec.Vec (Usize × plan.room.Cnt))) (d l : Nat) : plan.room.Cnt :=
  (rfind (trow t d) l).getD zeroC

/-- The value of the label `l` of the definition `d` of a table of `u128` (`mem_of`). -/
def mgetU (t : List (alloc.vec.Vec (Usize × U128))) (d l : Nat) : U128 :=
  (rfind (trow t d) l).getD 0#u128

/-- A table of the Rust stands for counts by definition and label. -/
def TabRep (t : List (alloc.vec.Vec (Usize × plan.room.Cnt))) (f : Nat → Nat → Room.Cnt) : Prop :=
  ∀ d l, CntRep (tget t d l) (f d l)

theorem rfind_take_succ {β : Type} (v : List (Usize × β)) (l i : Nat) (x : Usize × β)
    (hx : v[i]? = some x) :
    rfind (v.take (i + 1)) l =
      match rfind (v.take i) l with
      | some y => some y
      | none => if x.1.val = l then some x.2 else none := by
  unfold rfind
  rw [List.take_add_one, hx]
  simp only [Option.toList_some, List.find?_append]
  cases h : List.find? (fun p => decide (p.1.val = l)) (List.take i v) with
  | some y => simp
  | none =>
    simp only [Option.none_or, Option.map_none]
    by_cases hl : x.1.val = l <;> simp [hl]

theorem rfind_take_some {β : Type} (v : List (Usize × β)) (l i : Nat) (y : β)
    (h : rfind (v.take i) l = some y) : rfind v l = some y := by
  have hv : v = v.take i ++ v.drop i := (List.take_append_drop i v).symm
  unfold rfind at h ⊢
  rw [hv, List.find?_append]
  cases hf : List.find? (fun p => decide (p.1.val = l)) (List.take i v) with
  | none => rw [hf] at h; simp at h
  | some z => rw [hf] at h; simpa using h

theorem trow_len {β : Type} (t : Slice (alloc.vec.Vec (Usize × β))) (d : Usize)
    (h : d.val < t.val.length) : (trow t.val d.val).length = (t.val[d.val]).val.length := by
  simp [trow, List.getElem?_eq_getElem h]

/-- The loop of `lookup`. -/
theorem lookup_loop_spec (t : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (d l n : Usize)
    (hn : n.val = (trow t.val d.val).length) :
    plan.room.lookup_loop t d l zeroC n false 0#usize ⦃ r => r = tget t.val d.val l.val ⦄ := by
  unfold plan.room.lookup_loop plan.room.lookup_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : plan.room.Cnt × Bool × Usize) => n.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ n.val ∧
      (q.2.1 = true → rfind ((trow t.val d.val).take q.2.2.val) l.val = some q.1) ∧
      (q.2.1 = false → rfind ((trow t.val d.val).take q.2.2.val) l.val = none ∧ q.1 = zeroC))
  · rintro ⟨out, found, i⟩ ⟨hi, ht, hf⟩
    dsimp only at hi ht hf ⊢
    cases found with
    | true =>
      simp only [↓reduceIte, spec_ok]
      unfold tget
      rw [rfind_take_some _ _ _ _ (ht rfl)]
      rfl
    | false =>
      obtain ⟨hnone, hout⟩ := hf rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hin : i < n
      · have hin' : i.val < n.val := by scalar_tac
        have hd : d.val < t.val.length := by
          by_contra hc
          have : trow t.val d.val = [] := by
            simp [trow, List.getElem?_eq_none (by omega : t.val.length ≤ d.val)]
          rw [this] at hn; simp at hn; omega
        have hlen := trow_len t d hd
        simp only [hin, ↓reduceIte]
        rw [slice_at d (List.getElem?_eq_getElem hd)]
        have hiv : i.val < (t.val[d.val]).val.length := by omega
        have hx : (t.val[d.val]).val[i.val]? = some (t.val[d.val]).val[i.val] :=
          List.getElem?_eq_getElem hiv
        simp only [bind_ok, alloc.vec.Vec.index_slice_index]
        have hrow : trow t.val d.val = (t.val[d.val]).val := by
          simp [trow, List.getElem?_eq_getElem hd]
        step as ⟨k, c, hkc⟩
        have hx' : (t.val[d.val]).val[i.val]? = some (k, c) := by rw [hx, hkc]
        have hstep := rfind_take_succ (trow t.val d.val) l.val i.val (k, c)
          (by rw [hrow]; exact hx')
        rw [hnone] at hstep
        simp only at hstep
        by_cases hl : k = l
        · have hl' : k.val = l.val := by rw [hl]
          simp only [hl, ↓reduceIte]
          rw [vec_idx i hx']
          simp only [bind_ok]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · intro _
            rw [hi2, hstep]; simp [hl']
          · exact fun h => absurd h (by decide)
        · have hl' : ¬ k.val = l.val := by
            intro h; exact hl (by scalar_tac)
          simp only [hl, ↓reduceIte, bind_ok]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · exact fun h => absurd h (by decide)
          · intro _; rw [hi2, hstep]; simp [hl', hout]
      · have hin' : ¬ i.val < n.val := by scalar_tac
        simp only [hin, ↓reduceIte, spec_ok]
        have hie : i.val = (trow t.val d.val).length := by omega
        rw [hie, List.take_length] at hnone
        unfold tget
        rw [hnone, hout]
        rfl
  · refine ⟨by simp, by simp, fun _ => ⟨by simp [rfind], rfl⟩⟩

theorem lookup_spec (t : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (d l : Usize) :
    plan.room.lookup t d l ⦃ r => r = tget t.val d.val l.val ⦄ := by
  unfold plan.room.lookup
  rw [cnt_zero_eq]
  simp only [bind_ok]
  by_cases hd : d < Slice.len t
  · have hd' : d.val < t.val.length := (slice_len_lt t d).mp hd
    simp only [hd, ↓reduceIte]
    rw [slice_at d (List.getElem?_eq_getElem hd')]
    simp only [bind_ok]
    apply lookup_loop_spec
    rw [trow_len t d hd', alloc.vec.Vec.len_val]
  · have hd' : ¬ d.val < t.val.length := fun h => hd ((slice_len_lt t d).mpr h)
    simp only [hd, ↓reduceIte, bind_ok]
    apply lookup_loop_spec
    simp [trow, List.getElem?_eq_none (by omega : t.val.length ≤ d.val)]

/-- The loop of `mem_of`. -/
theorem mem_of_loop_spec (t : Slice (alloc.vec.Vec (Usize × U128))) (d l n : Usize)
    (hn : n.val = (trow t.val d.val).length) :
    plan.room.mem_of_loop t d l 0#u128 n false 0#usize ⦃ r => r = mgetU t.val d.val l.val ⦄ := by
  unfold plan.room.mem_of_loop plan.room.mem_of_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Bool × Usize) => n.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ n.val ∧
      (q.2.1 = true → rfind ((trow t.val d.val).take q.2.2.val) l.val = some q.1) ∧
      (q.2.1 = false → rfind ((trow t.val d.val).take q.2.2.val) l.val = none ∧ q.1 = 0#u128))
  · rintro ⟨out, found, i⟩ ⟨hi, ht, hf⟩
    dsimp only at hi ht hf ⊢
    cases found with
    | true =>
      simp only [↓reduceIte, spec_ok]
      unfold mgetU
      rw [rfind_take_some _ _ _ _ (ht rfl)]
      rfl
    | false =>
      obtain ⟨hnone, hout⟩ := hf rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hin : i < n
      · have hin' : i.val < n.val := by scalar_tac
        have hd : d.val < t.val.length := by
          by_contra hc
          have : trow t.val d.val = [] := by
            simp [trow, List.getElem?_eq_none (by omega : t.val.length ≤ d.val)]
          rw [this] at hn; simp at hn; omega
        have hlen := trow_len t d hd
        simp only [hin, ↓reduceIte]
        rw [slice_at d (List.getElem?_eq_getElem hd)]
        have hiv : i.val < (t.val[d.val]).val.length := by omega
        have hx : (t.val[d.val]).val[i.val]? = some (t.val[d.val]).val[i.val] :=
          List.getElem?_eq_getElem hiv
        simp only [bind_ok, alloc.vec.Vec.index_slice_index]
        have hrow : trow t.val d.val = (t.val[d.val]).val := by
          simp [trow, List.getElem?_eq_getElem hd]
        step as ⟨k, c, hkc⟩
        have hx' : (t.val[d.val]).val[i.val]? = some (k, c) := by rw [hx, hkc]
        have hstep := rfind_take_succ (trow t.val d.val) l.val i.val (k, c)
          (by rw [hrow]; exact hx')
        rw [hnone] at hstep
        simp only at hstep
        by_cases hl : k = l
        · have hl' : k.val = l.val := by rw [hl]
          simp only [hl, ↓reduceIte]
          rw [vec_idx i hx']
          simp only [bind_ok]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · intro _
            rw [hi2, hstep]; simp [hl']
          · exact fun h => absurd h (by decide)
        · have hl' : ¬ k.val = l.val := by
            intro h; exact hl (by scalar_tac)
          simp only [hl, ↓reduceIte, bind_ok]
          step as ⟨i2, hi2⟩
          refine ⟨by omega, ?_, ?_, by omega⟩
          · exact fun h => absurd h (by decide)
          · intro _; rw [hi2, hstep]; simp [hl', hout]
      · have hin' : ¬ i.val < n.val := by scalar_tac
        simp only [hin, ↓reduceIte, spec_ok]
        have hie : i.val = (trow t.val d.val).length := by omega
        rw [hie, List.take_length] at hnone
        unfold mgetU
        rw [hnone, hout]
        rfl
  · refine ⟨by simp, by simp, fun _ => ⟨by simp [rfind], rfl⟩⟩

theorem mem_of_spec (t : Slice (alloc.vec.Vec (Usize × U128))) (d l : Usize) :
    plan.room.mem_of t d l ⦃ r => r = mgetU t.val d.val l.val ⦄ := by
  unfold plan.room.mem_of
  by_cases hd : d < Slice.len t
  · have hd' : d.val < t.val.length := (slice_len_lt t d).mp hd
    simp only [hd, ↓reduceIte]
    rw [slice_at d (List.getElem?_eq_getElem hd')]
    simp only [bind_ok]
    apply mem_of_loop_spec
    rw [trow_len t d hd', alloc.vec.Vec.len_val]
  · have hd' : ¬ d.val < t.val.length := fun h => hd ((slice_len_lt t d).mpr h)
    simp only [hd, ↓reduceIte, bind_ok]
    apply mem_of_loop_spec
    simp [trow, List.getElem?_eq_none (by omega : t.val.length ≤ d.val)]

theorem lookup_rep (t : Slice (alloc.vec.Vec (Usize × plan.room.Cnt))) (f : Nat → Nat → Room.Cnt)
    (ht : TabRep t.val f) (d l : Usize) :
    plan.room.lookup t d l ⦃ r => CntRep r (f d.val l.val) ⦄ :=
  spec_mono (lookup_spec t d l) fun _ hr => hr ▸ ht d.val l.val

/-! ## Vectors of counts by definition -/

/-- A vector of `n` counts of the Rust stands for counts by definition, each saturated. -/
def VRep (xs : List U128) (n : Nat) (f : Nat → Nat) : Prop :=
  xs.length = n ∧ ∀ i (h : i < xs.length), xs[i].val = cl (f i)

theorem put_add_spec (xs : Slice U128) (n : Nat) (f : Nat → Nat) (hx : VRep xs.val n f) (g : Usize)
    (x : U128) (X : Nat) (hX : x.val = cl X) :
    plan.room.put_add xs g x ⦃ r =>
      VRep r.val n (fun i => if i = g.val then f i + X else f i) ⦄ := by
  unfold plan.room.put_add
  by_cases hg : g < Slice.len xs
  · have hg' : g.val < xs.val.length := (slice_len_lt xs g).mp hg
    simp only [hg, ↓reduceIte]
    rw [slice_at g (List.getElem?_eq_getElem hg')]
    simp only [bind_ok]
    step with sat_add_cl xs.val[g.val] x (f g.val) X (hx.2 _ hg') hX as ⟨y, hy⟩
    step as ⟨r, hr⟩
    rw [hr, Slice.set_val_eq]
    refine ⟨by simp [hx.1], ?_⟩
    intro i hi
    simp only [List.getElem_set]
    by_cases hig : g.val = i
    · subst hig; simp [hy]
    · have : ¬ i = g.val := fun h => hig h.symm
      simp only [hig, ↓reduceIte, this]
      exact hx.2 i (by simpa using hi)
  · have hg' : ¬ g.val < xs.val.length := fun h => hg ((slice_len_lt xs g).mpr h)
    simp only [hg, ↓reduceIte, spec_ok]
    refine ⟨hx.1, ?_⟩
    intro i hi
    have : ¬ i = g.val := by omega
    simp only [this, ↓reduceIte]
    exact hx.2 i hi

theorem put_max_spec (xs : Slice U128) (n : Nat) (f : Nat → Nat) (hx : VRep xs.val n f) (g : Usize)
    (x : U128) (X : Nat) (hX : x.val = cl X) :
    plan.room.put_max xs g x ⦃ r =>
      VRep r.val n (fun i => if i = g.val then max (f i) X else f i) ⦄ := by
  unfold plan.room.put_max
  by_cases hg : g < Slice.len xs
  · have hg' : g.val < xs.val.length := (slice_len_lt xs g).mp hg
    simp only [hg, ↓reduceIte]
    rw [slice_at g (List.getElem?_eq_getElem hg')]
    simp only [bind_ok]
    step with max_cl xs.val[g.val] x (f g.val) X (hx.2 _ hg') hX as ⟨y, hy⟩
    step as ⟨r, hr⟩
    rw [hr, Slice.set_val_eq]
    refine ⟨by simp [hx.1], ?_⟩
    intro i hi
    simp only [List.getElem_set]
    by_cases hig : g.val = i
    · subst hig; simp [hy]
    · have : ¬ i = g.val := fun h => hig h.symm
      simp only [hig, ↓reduceIte, this]
      exact hx.2 i (by simpa using hi)
  · have hg' : ¬ g.val < xs.val.length := fun h => hg ((slice_len_lt xs g).mpr h)
    simp only [hg, ↓reduceIte, spec_ok]
    refine ⟨hx.1, ?_⟩
    intro i hi
    have : ¬ i = g.val := by omega
    simp only [this, ↓reduceIte]
    exact hx.2 i hi

/-- `put_add_all`: `x` added at every definition of `gs` (once per occurrence). -/
theorem put_add_all_spec (gs : Slice Usize) (xs : Slice U128) (n : Nat) (f : Nat → Nat)
    (hx : VRep xs.val n f) (x : U128) (X : Nat) (hX : x.val = cl X) :
    plan.room.put_add_all xs gs x ⦃ r =>
      VRep r.val n (fun i => f i + (gs.val.filter fun g => g.val = i).length * X) ⦄ := by
  unfold plan.room.put_add_all plan.room.put_add_all_loop plan.room.put_add_all_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Slice U128 × Usize) => gs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ gs.val.length ∧
      VRep q.1.val n (fun i => f i + ((gs.val.take q.2.val).filter fun g => g.val = i).length * X))
  · rintro ⟨ys, j⟩ ⟨hj, hy⟩
    dsimp only at hj hy ⊢
    by_cases hjl : j < Slice.len gs
    · have hjl' : j.val < gs.val.length := (slice_len_lt gs j).mp hjl
      simp only [hjl, ↓reduceIte]
      rw [slice_at j (List.getElem?_eq_getElem hjl')]
      simp only [bind_ok]
      step with put_add_spec ys n _ hy gs.val[j.val] x X hX as ⟨ys1, hys1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      refine ⟨hys1.1, fun i hi => ?_⟩
      rw [hys1.2 i hi, hj1, List.take_add_one, List.getElem?_eq_getElem hjl']
      simp only [Option.toList_some, List.filter_append, List.length_append]
      by_cases hgi : i = (gs.val[j.val]).val
      · simp only [hgi, ↓reduceIte, List.filter_cons, decide_true, List.filter_nil,
          List.length_singleton]
        congr 1; ring
      · have : ¬ (gs.val[j.val]).val = i := fun h => hgi h.symm
        simp [hgi, this]
    · have hjl' : ¬ j.val < gs.val.length := fun h => hjl ((slice_len_lt gs j).mpr h)
      simp only [hjl, ↓reduceIte, spec_ok]
      have hje : j.val = gs.val.length := by omega
      rw [hje, List.take_length] at hy
      exact hy
  · refine ⟨by simp, ?_⟩
    refine ⟨hx.1, fun i hi => ?_⟩
    simp [hx.2 i hi]

/-- `zeros n`: `n` zeros. -/
theorem zeros_spec (n : Usize) : plan.room.zeros n ⦃ r => r.val = List.replicate n.val 0#u128 ⦄ := by
  unfold plan.room.zeros plan.room.zeros_loop plan.room.zeros_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U128 × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val = List.replicate q.2.val 0#u128)
  · rintro ⟨out, i⟩ ⟨hi, ho⟩
    dsimp only at hi ho ⊢
    by_cases hin : i < n
    · have hin' : i.val < n.val := by scalar_tac
      simp only [hin, ↓reduceIte]
      have hl : out.val.length < Usize.max := by rw [ho]; simp; scalar_tac
      step with alloc.vec.Vec.push_spec out _ hl as ⟨o1, ho1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ho1, ho, hi1, List.replicate_succ']
    · have : i.val = n.val := by scalar_tac
      simp only [hin, ↓reduceIte, spec_ok]
      rw [ho, this]
  · exact ⟨by simp, by simp⟩

theorem zeros_rep (n : Usize) : plan.room.zeros n ⦃ r => VRep r.val n.val (fun _ => 0) ⦄ :=
  spec_mono (zeros_spec n) fun r hr => ⟨by simp [hr], fun i hi => by simp [hr, cl_zero]⟩

/-- `same_counts` is true exactly when the two lists are equal. -/
theorem same_counts_spec (a b : Slice U128) :
    plan.room.same_counts a b ⦃ r => (r = true ↔ a.val = b.val) ⦄ := by
  unfold plan.room.same_counts plan.room.same_counts_loop plan.room.same_counts_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => a.val.length + 1 - q.2.val - (if q.1 then 0 else 1))
    (inv := fun q => q.2.val ≤ a.val.length ∧
      (q.1 = true ↔ (a.val.length = b.val.length ∧ a.val.take q.2.val = b.val.take q.2.val)))
  · rintro ⟨same, i⟩ ⟨hi, hs⟩
    dsimp only at hi hs ⊢
    cases same with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
      intro h
      apply (Bool.false_ne_true (hs.mpr ⟨h ▸ rfl, by rw [h]⟩))
    | true =>
      obtain ⟨hlen, htk⟩ := hs.mp rfl
      simp only [↓reduceIte]
      by_cases hia : i < Slice.len a
      · have hia' : i.val < a.val.length := (slice_len_lt a i).mp hia
        have hib' : i.val < b.val.length := by omega
        simp only [hia, ↓reduceIte]
        rw [slice_at i (List.getElem?_eq_getElem hia'), slice_at i (List.getElem?_eq_getElem hib')]
        simp only [bind_ok]
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, ?_⟩
        · simp only [hi1, List.take_add_one, List.getElem?_eq_getElem hia',
            List.getElem?_eq_getElem hib', htk, Option.toList_some, List.append_cancel_left_eq,
            List.singleton_inj, decide_eq_true_eq, hlen, true_and]
        · by_cases h : a.val[i.val] = b.val[i.val] <;> simp [h] <;> omega
      · have hia' : ¬ i.val < a.val.length := fun h => hia ((slice_len_lt a i).mpr h)
        simp only [hia, ↓reduceIte, spec_ok, true_iff]
        have hie : i.val = a.val.length := by omega
        rw [hie, List.take_length, hlen, List.take_length] at htk
        exact htk
  · refine ⟨by simp, ?_⟩
    constructor
    · intro h
      have := congrArg UScalar.val (of_decide_eq_true h)
      simpa using this
    · intro h
      apply decide_eq_true
      exact UScalar.eq_of_val_eq (by simpa using h)

/-- `greatest`: the greatest of a list, zero when it is empty. -/
theorem greatest_spec (xs : Slice U128) :
    plan.room.greatest xs ⦃ r => r.val = (xs.val.map (·.val)).foldr max 0 ⦄ := by
  unfold plan.room.greatest plan.room.greatest_loop plan.room.greatest_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : U128 × Usize) => xs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ xs.val.length ∧
      q.1.val = ((xs.val.take q.2.val).map (·.val)).foldr max 0)
  · rintro ⟨m, i⟩ ⟨hi, hm⟩
    dsimp only at hi hm ⊢
    by_cases hil : i < Slice.len xs
    · have hil' : i.val < xs.val.length := (slice_len_lt xs i).mp hil
      simp only [hil, ↓reduceIte]
      rw [slice_at i (List.getElem?_eq_getElem hil')]
      simp only [bind_ok]
      step with max_spec m xs.val[i.val] as ⟨m1, hm1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hm1, hi1, hm, List.take_add_one, List.getElem?_eq_getElem hil']
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      rw [List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil]
      generalize ((xs.val.take i.val).map (·.val)) = L
      induction L with
      | nil => simp
      | cons a L ih => simp only [List.foldr_cons]; rw [← ih]; omega
    · have hil' : ¬ i.val < xs.val.length := fun h => hil ((slice_len_lt xs i).mpr h)
      simp only [hil, ↓reduceIte, spec_ok]
      have hie : i.val = xs.val.length := by omega
      rw [hm, hie, List.take_length]
  · exact ⟨by simp, by simp⟩

/-- `table_bytes`: `Room.tableBytes`, saturated. -/
theorem table_bytes_spec (e : U128) (E : Nat) (he : e.val = cl E) :
    plan.room.table_bytes e ⦃ r => r.val = cl (Room.tableBytes E) ⦄ := by
  unfold plan.room.table_bytes
  have h4 : (4#u128 : U128).val = cl 4 := by
    rw [cl_of_le (by unfold planCap; omega)]; rfl
  have h32 : (32#u128 : U128).val = cl 32 := by
    rw [cl_of_le (by unfold planCap; omega)]; rfl
  have h8 : plan.room.B_USIZE.val = cl 8 := by
    rw [cl_of_le (by unfold planCap; omega)]; simp [plan.room.B_USIZE]
  step with sat_mul_cl 4#u128 e 4 E h4 he as ⟨a, ha⟩
  step with sat_add_cl a 32#u128 (4 * E) 32 ha h32 as ⟨b, hb⟩
  step with sat_mul_cl b plan.room.B_USIZE (4 * E + 32) 8 hb h8 as ⟨c, hc⟩
  rw [hc]
  rfl

/-- `key_parts`: `Room.Kd` with `definitions` the definitions, saturated. -/
theorem key_parts_spec (r : U128) (R : Nat) (hr : r.val = cl R) (dn : U128) (D : Nat)
    (hd : dn.val = cl D) :
    plan.room.key_parts r dn ⦃ x => x.val = cl (2 * R + (R + 1) * D) ⦄ := by
  unfold plan.room.key_parts
  have h2 : (2#u128 : U128).val = cl 2 := by
    rw [cl_of_le (by unfold planCap; omega)]; rfl
  have h1 : (1#u128 : U128).val = cl 1 := by
    rw [cl_of_le (by unfold planCap; omega)]; rfl
  step with sat_mul_cl 2#u128 r 2 R h2 hr as ⟨a, ha⟩
  step with sat_add_cl r 1#u128 R 1 hr h1 as ⟨b, hb⟩
  step with sat_mul_cl b dn (R + 1) D hb hd as ⟨c, hc⟩
  step with sat_add_cl a c (2 * R) ((R + 1) * D) ha hc as ⟨x, hx⟩
  exact hx

theorem same_sites (a b : alloc.vec.Vec U128) :
    plan.room.same_counts (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b)
      ⦃ r => r = true → a = b ⦄ := by
  refine spec_mono (same_counts_spec _ _) fun r hr h => ?_
  exact alloc.vec.Vec.ext a b (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hr.mp h)

end Lemma.Link.RoomQ
