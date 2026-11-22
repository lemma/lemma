import LemmaVerified.Analysis

/-!
# Foundations of proof 2: loops and the types of the checker

Loop lemmas in invariant form (`slice_inv`, `index_inv`, `vec_inv`, and their variants
for loops whose state is a Rust `Result`), and the meaning of the checker's types:
`absTy` maps `program.Ty` to `LemmaCore.Ty`, and `Sem s ty` states that a synthesized
type `s` (`check.Syn`) describes `ty`. Each type helper of `core/ir/src/check.rs` is
shown to return `ok`, with the meaning of its result.
-/

open Aeneas Aeneas.Std Result ControlFlow
open LemmaIr

namespace LemmaVerified

variable {T σ β A E : Type}

/-! ## Loops -/

/-- A loop over a slice, by an invariant on the number of elements done. -/
theorem slice_inv
    (body : core.slice.iter.Iter T × σ → Result (ControlFlow (core.slice.iter.Iter T × σ) β))
    (s : Slice T) (fin : σ → β) (Inv : Nat → σ → Prop)
    (hstep : ∀ i st, (h : i < s.val.length) → Inv i st →
      ∃ st', body (⟨s, i⟩, st) = ok (cont (⟨s, i + 1⟩, st')) ∧ Inv (i + 1) st')
    (hdone : ∀ i st, s.val.length ≤ i → body (⟨s, i⟩, st) = ok (done (fin st)))
    (i : Nat) (st : σ) (hi : Inv i st) (hle : i ≤ s.val.length) :
    ∃ st', loop body (⟨s, i⟩, st) = ok (fin st') ∧ Inv s.val.length st' := by
  induction h : s.val.length - i generalizing i st with
  | zero =>
    have he : i = s.val.length := by omega
    subst he
    exact ⟨st, by rw [loop, hdone _ st (Nat.le_refl _)]; simp, hi⟩
  | succ k ih =>
    have hlt : i < s.val.length := by omega
    obtain ⟨st', hb, hinv⟩ := hstep i st hlt hi
    obtain ⟨st'', hl, ha⟩ := ih (i + 1) st' hinv (by omega) (by omega)
    exact ⟨st'', by rw [loop, hb]; simpa using hl, ha⟩

/-- A loop over a slice whose state is a Rust `Result` that a step keeps once `Err`. -/
theorem slice_result
    (body : core.slice.iter.Iter T × core.result.Result A E →
      Result (ControlFlow (core.slice.iter.Iter T × core.result.Result A E) β))
    (s : Slice T) (fin : core.result.Result A E → β) (P : Nat → A → Prop)
    (hstep : ∀ i a, (h : i < s.val.length) → P i a →
      ∃ r, body (⟨s, i⟩, .Ok a) = ok (cont (⟨s, i + 1⟩, r)) ∧ ∀ a', r = .Ok a' → P (i + 1) a')
    (herr : ∀ i e, i < s.val.length →
      ∃ e', body (⟨s, i⟩, .Err e) = ok (cont (⟨s, i + 1⟩, .Err e')))
    (hdone : ∀ i st, s.val.length ≤ i → body (⟨s, i⟩, st) = ok (done (fin st)))
    (a : A) (ha : P 0 a) :
    ∃ r, loop body (⟨s, 0⟩, .Ok a) = ok (fin r) ∧ ∀ a', r = .Ok a' → P s.val.length a' := by
  obtain ⟨r, hl, hr⟩ := slice_inv body s fin (fun i st => ∀ a', st = .Ok a' → P i a')
    (by
      intro i st hi hinv
      cases st with
      | Ok a0 => exact hstep i a0 hi (hinv a0 rfl)
      | Err e0 =>
        obtain ⟨e', he⟩ := herr i e0 hi
        exact ⟨_, he, fun a' h => by cases h⟩)
    hdone 0 (.Ok a) (fun a' h => by cases h; exact ha) (Nat.zero_le _)
  exact ⟨r, hl, hr⟩

/-- A `while i < n` loop with state `(st, i)`, by an invariant on `i`. -/
theorem index_inv
    (body : σ × Usize → Result (ControlFlow (σ × Usize) β))
    (n : Nat) (fin : σ → β) (Inv : Nat → σ → Prop)
    (hstep : ∀ (i : Usize) (st : σ), i.val < n → Inv i.val st →
      ∃ (st' : σ) (j : Usize), body (st, i) = ok (cont (st', j)) ∧ j.val = i.val + 1 ∧ Inv (i.val + 1) st')
    (hdone : ∀ (i : Usize) (st : σ), n ≤ i.val → body (st, i) = ok (done (fin st)))
    (i : Usize) (st : σ) (hi : Inv i.val st) (hle : i.val ≤ n) :
    ∃ st', loop body (st, i) = ok (fin st') ∧ Inv n st' := by
  induction h : n - i.val generalizing i st with
  | zero =>
    have he : i.val = n := by omega
    exact ⟨st, by rw [loop, hdone i st (by omega)]; simp, he ▸ hi⟩
  | succ k ih =>
    have hlt : i.val < n := by omega
    obtain ⟨st', j, hb, hj, hinv⟩ := hstep i st hlt hi
    obtain ⟨st'', hl, ha⟩ := ih j st' (by rw [hj]; exact hinv) (by omega) (by omega)
    exact ⟨st'', by rw [loop, hb]; simpa using hl, ha⟩

/-- An index loop whose state is a Rust `Result` that a step keeps once `Err`. -/
theorem index_result
    (body : core.result.Result A E × Usize → Result (ControlFlow (core.result.Result A E × Usize) β))
    (n : Nat) (fin : core.result.Result A E → β) (P : Nat → A → Prop)
    (hstep : ∀ (i : Usize) (a : A), i.val < n → P i.val a →
      ∃ (r : core.result.Result A E) (j : Usize), body (.Ok a, i) = ok (cont (r, j)) ∧ j.val = i.val + 1 ∧
        ∀ a', r = .Ok a' → P (i.val + 1) a')
    (herr : ∀ (i : Usize) (e : E), i.val < n →
      ∃ (e' : E) (j : Usize), body (.Err e, i) = ok (cont (.Err e', j)) ∧ j.val = i.val + 1)
    (hdone : ∀ (i : Usize) (st : core.result.Result A E), n ≤ i.val →
      body (st, i) = ok (done (fin st)))
    (a : A) (ha : P 0 a) :
    ∃ r, loop body (.Ok a, 0#usize) = ok (fin r) ∧ ∀ a', r = .Ok a' → P n a' := by
  obtain ⟨r, hl, hr⟩ := index_inv body n fin (fun i st => ∀ a', st = .Ok a' → P i a')
    (by
      intro i st hi hinv
      cases st with
      | Ok a0 => exact hstep i a0 hi (hinv a0 rfl)
      | Err e0 =>
        obtain ⟨e', j, he, hj⟩ := herr i e0 hi
        exact ⟨_, j, he, hj, fun a' h => by cases h⟩)
    hdone 0#usize (.Ok a) (fun a' h => by cases h; exact ha) (by simp)
  exact ⟨r, hl, hr⟩

/-- A loop over an owned vector, by an invariant on the elements left. -/
theorem vec_inv
    (body : alloc.vec.into_iter.IntoIter T × σ →
      Result (ControlFlow (alloc.vec.into_iter.IntoIter T × σ) β))
    (fin : σ → β) (Inv : List T → σ → Prop)
    (hstep : ∀ it x l st, itList it = x :: l → Inv (x :: l) st →
      ∃ it' st', body (it, st) = ok (cont (it', st')) ∧ itList it' = l ∧ Inv l st')
    (hdone : ∀ it st, itList it = [] → body (it, st) = ok (done (fin st)))
    (it : alloc.vec.into_iter.IntoIter T) (st : σ) (hi : Inv (itList it) st) :
    ∃ st', loop body (it, st) = ok (fin st') ∧ Inv [] st' := by
  induction h : itList it generalizing it st with
  | nil => exact ⟨st, by rw [loop, hdone it st h]; simp, h ▸ hi⟩
  | cons x l ih =>
    rw [h] at hi
    obtain ⟨it', st', hb, hl, hinv⟩ := hstep it x l st h hi
    obtain ⟨st'', hr, ha⟩ := ih it' st' (by rw [hl]; exact hinv) hl
    exact ⟨st'', by rw [loop, hb]; simpa using hr, ha⟩

/-! ## Basic operations -/

theorem slice_index (s : Slice T) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val] := by
  simp [Slice.index_usize, h]

theorem vec_index (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  simp [alloc.vec.Vec.index_usize, h]

theorem vec_index_usize (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_usize v i = ok v.val[i.val] := by
  simp [alloc.vec.Vec.index_usize, h]

theorem vec_index_of {v : alloc.vec.Vec T} {i : Usize} {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  simp [alloc.vec.Vec.index_usize, h]

theorem vec_index_mut_usize (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut_usize v i = ok (v.val[i.val], Aeneas.Std.alloc.vec.Vec.set v i) := by
  simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, h]

theorem vec_index_mut_of {v : alloc.vec.Vec T} {i : Usize} {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
      ok (x, Aeneas.Std.alloc.vec.Vec.set v i) := by
  simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, h]

theorem vec_index_mut (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
      ok (v.val[i.val], alloc.vec.Vec.set v i) := by
  simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, h]

attribute [simp] deref_val

@[simp] theorem set_val (v : alloc.vec.Vec T) (i : Usize) (x : T) :
    (alloc.vec.Vec.set v i x).val = v.val.set i.val x := by
  simp

@[simp] theorem branch_ok (a : A) :
    core.result.Result.Insts.CoreOpsTry.branch (E := E) (.Ok a) =
      ok (core.ops.control_flow.ControlFlow.Continue a) := rfl

@[simp] theorem branch_err (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (T := A) (.Err e) =
      ok (core.ops.control_flow.ControlFlow.Break (.Err e)) := rfl

@[simp] theorem residual_err (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual A
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-! ## Types and their meaning -/

abbrev LTy := LemmaCore.Ty program.ScalarKind

def absOp : program.Op → LemmaCore.Op
  | .Add => .add | .Sub => .sub | .Mul => .mul | .Div => .div | .Gt => .gt | .Lt => .lt
  | .Ge => .ge | .Le => .le | .Is => .is | .IsNot => .isNot | .Not => .not | .Pow => .pow
  | .Mod => .mod | .Abs => .abs | .ToRatio => .toRatio | .RangeOf => .rangeOf
  | .InRange => .inRange | .Lower => .lower | .Upper => .upper | .ToNumber => .toNumber
  | .Round => .round | .Floor => .floor | .Ceil => .ceil

def absFold : program.FoldKind → LemmaCore.FoldKind
  | .Sum => .sum | .Avg => .avg | .Product => .product | .Min => .min | .Max => .max
  | .Count => .count | .Any => .any | .All => .all

/-- `n` list constructors around `t`. -/
def wrap : Nat → LTy → LTy
  | 0, t => t
  | n + 1, t => .list (wrap n t)

def ids (v : alloc.vec.Vec Usize) : List Nat := v.val.map (·.val)

def absBase : program.Base → LTy
  | .Bool => .bool
  | .Scalar k => .scalar k
  | .Inst ds => .inst (ids ds)
  | .Measure f s => .measure f.val s

/-- `program.Ty` as `LemmaCore.Ty`. -/
def absTy (t : program.Ty) : LTy := wrap t.lists.val (absBase t.base)

theorem wrap_measure (n : Nat) (b : program.Base) (F : Nat) (sz : Bool)
    (h : wrap n (absBase b) = .measure F sz) : n = 0 ∧ ∃ f : Usize, b = .Measure f sz ∧ f.val = F := by
  cases n with
  | zero =>
    cases b <;> simp [wrap, absBase] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, _, rfl, rfl⟩
  | succ n => simp [wrap] at h

theorem absTy_measure {t : program.Ty} {F : Nat} {sz : Bool} (h : absTy t = .measure F sz) :
    t.lists.val = 0 ∧ ∃ f : Usize, t.base = .Measure f sz ∧ f.val = F :=
  wrap_measure _ _ F sz h

/-- The types a synthesized type describes: a term of synthesized type `s` has every
type `ty` with `Sem s ty`. -/
def Sem (s : check.Syn) (ty : LTy) : Prop :=
  match s.flex with
  | .Any => ∃ u, ty = wrap s.lists.val u
  | .Exact b => ty = wrap s.lists.val (absBase b)
  | .AtLeast ds => ∃ es, ty = wrap s.lists.val (.inst es) ∧ ∀ d ∈ ids ds, d ∈ es

theorem wrap_list (n : Nat) (t : LTy) : wrap n (.list t) = wrap (n + 1) t := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wrap] at ih ⊢; rw [ih]

theorem absBase_ne_list (b : program.Base) (t : LTy) : absBase b ≠ .list t := by
  cases b <;> simp [absBase]

theorem wrap_inj : ∀ (n m : Nat) (a b : program.Base), wrap n (absBase a) = wrap m (absBase b) →
    n = m ∧ absBase a = absBase b := by
  intro n
  induction n with
  | zero =>
    intro m a b h
    cases m with
    | zero => exact ⟨rfl, h⟩
    | succ m => exact absurd h (absBase_ne_list a _)
  | succ n ih =>
    intro m a b h
    cases m with
    | zero => exact absurd h.symm (absBase_ne_list b _)
    | succ m =>
      simp only [wrap, LemmaCore.Ty.list.injEq] at h
      obtain ⟨h1, h2⟩ := ih m a b h
      exact ⟨by omega, h2⟩

theorem ids_inj (a b : alloc.vec.Vec Usize) (h : ids a = ids b) : a.val = b.val := by
  unfold ids at h
  exact List.map_injective_iff.2 (fun x y hxy => by scalar_tac) h

theorem usize_eq_iff (a b : Usize) : a = b ↔ a.val = b.val := by
  constructor
  · intro h; rw [h]
  · intro h; scalar_tac

theorem usize_lt_iff (a b : Usize) : a < b ↔ a.val < b.val := Iff.rfl
theorem usize_le_iff (a b : Usize) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

/-! ### The helpers on types -/

theorem is_any_eq (f : check.Flex) :
    check.is_any f = ok (match f with | .Any => true | _ => false) := by
  cases f <;> rfl

theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  have hq := @UScalar.add_equiv .Usize x y
  split at hq
  next z heq =>
    obtain ⟨_, hv, _⟩ := hq
    simp at heq
    exact ⟨z, heq, hv⟩
  next heq =>
    exfalso
    simp [UScalar.inBounds] at hq
    scalar_tac
  next => exact hq.elim

theorem usize_sub_ok (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  have hq := @UScalar.sub_equiv .Usize x y
  split at hq
  next z heq =>
    obtain ⟨_, hv, _⟩ := hq
    simp at heq
    exact ⟨z, heq, by omega⟩
  next heq =>
    exfalso
    omega
  next => exact hq.elim

theorem succ_ok (i : Usize) (n : Nat) (h : i.val < n) (hn : n ≤ Usize.max) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨z, hz, hv⟩ := usize_add_ok i 1#usize (by simp; omega)
  exact ⟨z, hz, by simpa using hv⟩

theorem same_eq (k l : program.ScalarKind) :
    ∃ b, program.ScalarKind.same k l = ok b ∧ (b = true ↔ k = l) := by
  cases k <;> cases l <;> simp [program.ScalarKind.same, program.ScalarKind.code]

theorem mem_take_succ {α : Type} (l : List α) (i : Nat) (hi : i < l.length) (x : α) :
    x ∈ l.take (i + 1) ↔ x ∈ l.take i ∨ x = l[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton]

theorem contains_eq (s : Slice Usize) (x : Usize) :
    check.contains s x = ok (decide (x ∈ s.val)) := by
  unfold check.contains check.contains_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.contains_loop.body x p.1 p.2) s id
    (fun i found => found = decide (x ∈ s.val.take i))
    (by
      intro i st hi hinv
      refine ⟨if s.val[i] = x then true else st, ?_, ?_⟩
      · by_cases hx : s.val[i] = x <;> simp [check.contains_loop.body, next_lt s i hi, hx]
      · rw [List.take_succ_eq_append_getElem hi]
        by_cases hx : s.val[i] = x
        · simp [hx]
        · simp only [hx, ite_false, hinv, List.mem_append, List.mem_singleton]
          simp [Ne.symm hx])
    (by intro i st hi; simp [check.contains_loop.body, next_ge s i hi])
    0 false (by simp) (Nat.zero_le _)
  rw [hl, hi]
  simp

theorem subset_eq (a b : Slice Usize) :
    check.subset a b = ok (decide (∀ x ∈ a.val, x ∈ b.val)) := by
  unfold check.subset check.subset_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨st, hl, hi⟩ := slice_inv (fun p => check.subset_loop.body b p.1 p.2) a id
    (fun i all => all = decide (∀ x ∈ a.val.take i, x ∈ b.val))
    (by
      intro i st hi hinv
      refine ⟨if a.val[i] ∈ b.val then st else false, ?_, ?_⟩
      · by_cases hx : a.val[i] ∈ b.val <;>
          simp [check.subset_loop.body, next_lt a i hi, hx, contains_eq]
      · rw [hinv]
        by_cases hx : a.val[i] ∈ b.val
        · simp only [hx, ite_true, decide_eq_decide]
          constructor
          · intro h x hm
            rcases (mem_take_succ a.val i hi x).1 hm with h' | rfl
            · exact h x h'
            · exact hx
          · intro h x hm
            exact h x ((mem_take_succ a.val i hi x).2 (Or.inl hm))
        · simp only [hx, ite_false, false_eq_decide_iff, not_forall]
          exact ⟨a.val[i], (mem_take_succ a.val i hi _).2 (Or.inr rfl), hx⟩)
    (by intro i st hi; simp [check.subset_loop.body, next_ge a i hi])
    0 true (by simp) (Nat.zero_le _)
  rw [hl, hi]
  simp

theorem take_succ_eq {α : Type} (l l' : List α) (i : Nat) (hi : i < l.length) (hi' : i < l'.length)
    (h : l.take i = l'.take i) (he : l[i] = l'[i]) : l.take (i + 1) = l'.take (i + 1) := by
  rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hi', h, he]

theorem subset_spec (a b : Slice Usize) :
    ∃ r, check.subset a b = ok r ∧ (r = true → ∀ x ∈ a.val, x ∈ b.val) :=
  ⟨_, subset_eq a b, fun h => by simpa using h⟩

theorem same_ids_eq (a b : Slice Usize) :
    ∃ r, check.same_ids a b = ok r ∧ (r = true → a.val = b.val) := by
  unfold check.same_ids check.same_ids_loop
  obtain ⟨st, hl, hi⟩ := index_inv (fun p => check.same_ids_loop.body a b p.1 p.2) a.val.length id
    (fun i same => same = true → a.val.length = b.val.length ∧ a.val.take i = b.val.take i)
    (by
      intro i st hi hinv
      have hi' : i < Slice.len a := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i a.val.length hi (by scalar_tac)
      by_cases hs : st = true
      · obtain ⟨hlen, htk⟩ := hinv hs
        have hib : i.val < b.val.length := by omega
        simp only [check.same_ids_loop.body, hi', ite_true, hs, slice_index a i hi,
          slice_index b i hib, bind_ok, hj]
        split
        · exact ⟨false, j, by simp, hjv, fun h => by cases h⟩
        · rename_i h
          have he : a.val[i.val] = b.val[i.val] := (usize_eq_iff _ _).2 (by simp at h; exact h)
          exact ⟨true, j, by simp, hjv, fun _ => ⟨hlen, take_succ_eq _ _ _ hi hib htk he⟩⟩
      · have hf : st = false := by simpa using hs
        refine ⟨false, j, ?_, hjv, fun h => by cases h⟩
        simp [check.same_ids_loop.body, hi', hf, hj])
    (by
      intro i st hi
      have : ¬ (i < Slice.len a) := by simp; omega
      simp [check.same_ids_loop.body, this])
    0#usize (decide (Slice.len a = Slice.len b)) (by simp [usize_eq_iff]) (by simp)
  refine ⟨st, hl, fun h => ?_⟩
  obtain ⟨hlen, htk⟩ := hi h
  rwa [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (Nat.le_of_eq hlen.symm)] at htk

theorem clone_usize_lawful : LawfulClone core.clone.CloneUsize := fun _ => rfl

@[simp] theorem clone_usize_vec (v : alloc.vec.Vec Usize) :
    alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := clone_vec_eq clone_usize_lawful v

@[simp] theorem clone_base (b : program.Base) : program.Base.Insts.CoreCloneClone.clone b = ok b := by
  cases b <;> simp [program.Base.Insts.CoreCloneClone.clone, program.ScalarKind.Insts.CoreCloneClone.clone, lift]

@[simp] theorem clone_ty (t : program.Ty) : program.Ty.Insts.CoreCloneClone.clone t = ok t := by
  simp [program.Ty.Insts.CoreCloneClone.clone, lift]

@[simp] theorem clone_flex (f : check.Flex) : check.Flex.Insts.CoreCloneClone.clone f = ok f := by
  cases f <;> simp [check.Flex.Insts.CoreCloneClone.clone]

@[simp] theorem clone_syn (s : check.Syn) : check.Syn.Insts.CoreCloneClone.clone s = ok s := by
  simp [check.Syn.Insts.CoreCloneClone.clone, lift]

theorem base_eq_spec (a b : program.Base) :
    ∃ r, check.base_eq a b = ok r ∧ (r = true → absBase a = absBase b) := by
  cases a <;> cases b <;>
    try first
    | exact ⟨false, rfl, fun h => by cases h⟩
    | exact ⟨true, rfl, fun _ => rfl⟩
  case Scalar.Scalar k l =>
    obtain ⟨r, hr, hi⟩ := same_eq k l
    exact ⟨r, hr, fun h => by rw [hi.1 h]⟩
  case Inst.Inst ds es =>
    obtain ⟨r, hr, hi⟩ := same_ids_eq (alloc.vec.Vec.deref ds) (alloc.vec.Vec.deref es)
    refine ⟨r, hr, fun h => ?_⟩
    have := hi h
    simp only [deref_val] at this
    simp [absBase, ids, this]
  case Measure.Measure f s g r =>
    by_cases hfg : f = g
    · subst hfg
      exact ⟨decide (s = r), by simp [check.base_eq], fun h => by simp at h; simp [absBase, h]⟩
    · exact ⟨false, by simp [check.base_eq, hfg], fun h => by cases h⟩

theorem ty_eq_spec (a b : program.Ty) :
    ∃ r, check.ty_eq a b = ok r ∧ (r = true → absTy a = absTy b) := by
  unfold check.ty_eq
  by_cases h : a.lists = b.lists
  · obtain ⟨r, hr, hi⟩ := base_eq_spec a.base b.base
    refine ⟨r, by simp [h, hr], fun hr' => ?_⟩
    simp [absTy, h, hi hr']
  · exact ⟨false, by simp [h], fun h' => by cases h'⟩

theorem sem_exact (lists : Usize) (b : program.Base) (ty : LTy) :
    Sem ⟨lists, .Exact b⟩ ty ↔ ty = absTy ⟨lists, b⟩ := by
  simp [Sem, absTy]

theorem syn_of_ty_eq (t : program.Ty) : check.syn_of_ty t = ok ⟨t.lists, .Exact t.base⟩ := rfl

theorem sem_syn_of_ty (t : program.Ty) (ty : LTy) : Sem ⟨t.lists, .Exact t.base⟩ ty ↔ ty = absTy t := by
  simp [Sem, absTy]

/-- The type `check.pick` picks. -/
def pickP (s : check.Syn) : program.Ty :=
  match s.flex with
  | .Any => ⟨s.lists, .Bool⟩
  | .Exact b => ⟨s.lists, b⟩
  | .AtLeast ds => ⟨s.lists, .Inst ds⟩

theorem pick_eq (s : check.Syn) : check.pick s = ok (pickP s) := by
  unfold check.pick pickP
  cases s.flex <;> rfl

theorem sem_pick (s : check.Syn) : Sem s (absTy (pickP s)) := by
  unfold Sem pickP absTy
  cases s.flex with
  | Any => exact ⟨_, rfl⟩
  | Exact b => rfl
  | AtLeast ds => exact ⟨ids ds, rfl, fun _ h => h⟩

theorem sem_nonempty (s : check.Syn) : ∃ ty, Sem s ty := ⟨_, sem_pick s⟩

theorem fits_spec (s : check.Syn) (t : program.Ty) :
    ∃ r, check.fits s t = ok r ∧ (r = true → Sem s (absTy t)) := by
  unfold check.fits
  rcases t with ⟨tl, tb⟩
  rcases s with ⟨lists, f⟩
  cases f with
  | Any =>
    refine ⟨decide (lists ≤ tl), by simp, fun h => ?_⟩
    simp only [decide_eq_true_eq] at h
    refine ⟨wrap (tl.val - lists.val) (absBase tb), ?_⟩
    unfold absTy
    have hle : lists.val ≤ tl.val := h
    obtain ⟨k, hk⟩ : ∃ k, tl.val = lists.val + k := ⟨tl.val - lists.val, by omega⟩
    simp only
    rw [hk, Nat.add_sub_cancel_left]
    clear hk hle h
    induction lists.val with
    | zero => simp [wrap]
    | succ n ih => simp only [Nat.succ_add, wrap, ih]
  | Exact b =>
    by_cases h : lists = tl
    · obtain ⟨r, hr, hi⟩ := base_eq_spec b tb
      refine ⟨r, by simp [h, hr], fun h' => ?_⟩
      simp [Sem, absTy, h, hi h']
    · exact ⟨false, by simp [h], fun h' => by cases h'⟩
  | AtLeast ds =>
    by_cases h : lists = tl
    · cases tb with
      | Bool => exact ⟨false, by simp [h], fun h' => by cases h'⟩
      | Scalar k => exact ⟨false, by simp [h], fun h' => by cases h'⟩
      | Measure f s => exact ⟨false, by simp [h], fun h' => by cases h'⟩
      | Inst es =>
        refine ⟨decide (∀ x ∈ ds.val, x ∈ es.val), by simp [h, subset_eq], fun h' => ?_⟩
        simp only [decide_eq_true_eq] at h'
        refine ⟨ids es, by simp [absTy, absBase, h], fun d hd => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
        exact List.mem_map.2 ⟨x, h' x hx, rfl⟩
    · exact ⟨false, by simp [h], fun h' => by cases h'⟩

theorem push_checked_spec (v : alloc.vec.Vec T) (x : T) (t : Usize) :
    ∃ r, check.push_checked v x t = ok r ∧ ∀ v', r = .Ok v' → v'.val = v.val ++ [x] := by
  unfold check.push_checked
  by_cases h : alloc.vec.Vec.len v = core.num.Usize.MAX
  · exact ⟨_, by simp only [h, ite_true]; rfl, fun v' hv => by simp at hv⟩
  · have hl : v.val.length < Usize.max := by
      have := v.property
      have h' : v.val.length ≠ Usize.max := by
        intro he; apply h; scalar_tac
      omega
    obtain ⟨r, hr, hv⟩ := push_eq v x hl
    exact ⟨.Ok r, by simp [h, hr], fun v' h' => by cases h'; exact hv⟩

theorem succ_spec (x t : Usize) :
    ∃ r, check.succ x t = ok r ∧ ∀ y, r = .Ok y → y.val = x.val + 1 := by
  unfold check.succ
  by_cases h : x = core.num.Usize.MAX
  · exact ⟨_, by simp only [h, ite_true]; rfl, fun y hy => by simp at hy⟩
  · have hl : x.val + 1 ≤ Usize.max := by
      have h' : x.val ≠ Usize.max := fun he => h (by scalar_tac)
      scalar_tac
    obtain ⟨z, hz, hv⟩ := usize_add_ok x 1#usize (by simpa using hl)
    exact ⟨.Ok z, by simp [h, hz], fun y hy => by cases hy; simpa using hv⟩

theorem larger_eq (a b : Usize) : ∃ r, check.larger a b = ok r ∧ a.val ≤ r.val ∧ b.val ≤ r.val := by
  unfold check.larger
  by_cases h : a < b
  · exact ⟨b, by simp [h], by scalar_tac, le_refl _⟩
  · exact ⟨a, by simp [h], le_refl _, by scalar_tac⟩

theorem union_spec (ds : alloc.vec.Vec Usize) (es : Slice Usize) (t : Usize) :
    ∃ r, check.union ds es t = ok r ∧
      ∀ v, r = .Ok v → (∀ d ∈ ds.val, d ∈ v.val) ∧ (∀ d ∈ es.val, d ∈ v.val) := by
  unfold check.union check.union_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  obtain ⟨r, hl, hr⟩ := slice_result (fun p => check.union_loop.body t p.1 p.2) es id
    (fun i v => (∀ d ∈ ds.val, d ∈ v.val) ∧ ∀ d ∈ es.val.take i, d ∈ v.val)
    (by
      intro i v hi ⟨h1, h2⟩
      by_cases hc : es.val[i] ∈ v.val
      · refine ⟨.Ok v, by simp [check.union_loop.body, next_lt es i hi, check.union_step,
          contains_eq, hc], fun v' hv => ?_⟩
        cases hv
        refine ⟨h1, fun d hd => ?_⟩
        rcases (mem_take_succ es.val i hi d).1 hd with h | rfl
        · exact h2 d h
        · exact hc
      · obtain ⟨r, hr, hv⟩ := push_checked_spec v es.val[i] t
        refine ⟨r, by simp [check.union_loop.body, next_lt es i hi, check.union_step,
          contains_eq, hc, hr], fun v' hv' => ?_⟩
        rw [hv v' hv']
        refine ⟨fun d hd => List.mem_append_left _ (h1 d hd), fun d hd => ?_⟩
        rcases (mem_take_succ es.val i hi d).1 hd with h | rfl
        · exact List.mem_append_left _ (h2 d h)
        · exact List.mem_append_right _ (List.mem_singleton_self _))
    (by
      intro i e hi
      exact ⟨e, by simp [check.union_loop.body, next_lt es i hi, check.union_step]⟩)
    (by intro i st hi; simp [check.union_loop.body, next_ge es i hi])
    ds ⟨fun _ h => h, by simp⟩
  refine ⟨r, hl, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hr v hv
  exact ⟨h1, fun d hd => h2 d (by rwa [List.take_of_length_le (Nat.le_refl _)])⟩

theorem wrap_add (n k : Nat) (x : LTy) : wrap (n + k) x = wrap n (wrap k x) := by
  induction n with
  | zero => simp [wrap]
  | succ n ih => rw [Nat.succ_add]; simp only [wrap, ih]

theorem sem_lists {s : check.Syn} {ty : LTy} (h : Sem s ty) : ∃ u, ty = wrap s.lists.val u := by
  unfold Sem at h
  split at h
  · exact h
  · exact ⟨_, h⟩
  · obtain ⟨es, h, _⟩ := h; exact ⟨_, h⟩

theorem sem_any_of_le {s : check.Syn} {n : Usize} {ty : LTy} (h : Sem s ty)
    (hle : n.val ≤ s.lists.val) : Sem ⟨n, .Any⟩ ty := by
  obtain ⟨u, rfl⟩ := sem_lists h
  obtain ⟨k, hk⟩ : ∃ k, s.lists.val = n.val + k := ⟨s.lists.val - n.val, by omega⟩
  exact ⟨wrap k u, by rw [hk, wrap_add]⟩

theorem join_spec (a b : check.Syn) (t : Usize) :
    ∃ r, check.join a b t = ok r ∧
      ∀ c, r = .Ok (some c) → ∀ ty, Sem c ty → Sem a ty ∧ Sem b ty := by
  unfold check.join
  rcases a with ⟨al, af⟩
  rcases b with ⟨bl, bf⟩
  cases af with
  | Any =>
    by_cases hle : al ≤ bl
    · refine ⟨_, by simp [is_any_eq, hle]; rfl, fun c hc ty hty => ?_⟩
      cases hc
      exact ⟨sem_any_of_le hty hle, hty⟩
    · cases bf with
      | Any =>
        refine ⟨_, by simp [is_any_eq, hle]; rfl, fun c hc ty hty => ?_⟩
        cases hc
        exact ⟨hty, sem_any_of_le hty (by scalar_tac)⟩
      | Exact x => exact ⟨_, by simp [is_any_eq, hle]; rfl, fun c hc => by cases hc⟩
      | AtLeast ds => exact ⟨_, by simp [is_any_eq, hle]; rfl, fun c hc => by cases hc⟩
  | Exact x =>
    cases bf with
    | Any =>
      by_cases hle : bl ≤ al
      · refine ⟨_, by simp [is_any_eq, hle]; rfl, fun c hc ty hty => ?_⟩
        cases hc
        exact ⟨hty, sem_any_of_le hty hle⟩
      · exact ⟨_, by simp [is_any_eq, hle]; rfl, fun c hc => by cases hc⟩
    | Exact y =>
      by_cases he : al = bl
      · subst he
        obtain ⟨r, hr, hi⟩ := base_eq_spec x y
        cases r with
        | true =>
          refine ⟨_, by simp [is_any_eq, hr]; rfl, fun c hc ty hty => ?_⟩
          cases hc
          refine ⟨hty, ?_⟩
          simp only [Sem] at hty ⊢
          rw [hty, hi rfl]
        | false => exact ⟨_, by simp [is_any_eq, hr]; rfl, fun c hc => by cases hc⟩
      · exact ⟨_, by simp [is_any_eq, he]; rfl, fun c hc => by cases hc⟩
    | AtLeast ds =>
      by_cases he : al = bl
      · subst he
        cases x with
        | Bool => exact ⟨_, by simp [is_any_eq]; rfl, fun c hc => by cases hc⟩
        | Scalar k => exact ⟨_, by simp [is_any_eq]; rfl, fun c hc => by cases hc⟩
        | Measure f s => exact ⟨_, by simp [is_any_eq]; rfl, fun c hc => by cases hc⟩
        | Inst es =>
          obtain ⟨sb, hsb, hs'⟩ := subset_spec (alloc.vec.Vec.deref ds) (alloc.vec.Vec.deref es)
          cases sb with
          | false => exact ⟨_, by simp [is_any_eq, hsb]; rfl, fun c hc => by cases hc⟩
          | true =>
            have hs : ∀ d ∈ ds.val, d ∈ es.val := by simpa using hs' rfl
            refine ⟨_, by simp [is_any_eq, hsb]; rfl, fun c hc ty hty => ?_⟩
            cases hc
            refine ⟨hty, ?_⟩
            simp only [Sem, absBase] at hty ⊢
            refine ⟨ids es, by rw [hty], fun d hd => ?_⟩
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
            exact List.mem_map.2 ⟨x, hs x hx, rfl⟩
      · exact ⟨_, by simp [is_any_eq, he]; rfl, fun c hc => by cases hc⟩
  | AtLeast ds =>
    cases bf with
    | Any =>
      by_cases hle : bl ≤ al
      · refine ⟨_, by simp [is_any_eq, hle]; rfl, fun c hc ty hty => ?_⟩
        cases hc
        exact ⟨hty, sem_any_of_le hty hle⟩
      · exact ⟨_, by simp [is_any_eq, hle]; rfl, fun c hc => by cases hc⟩
    | Exact y =>
      by_cases he : al = bl
      · subst he
        cases y with
        | Bool => exact ⟨_, by simp [is_any_eq]; rfl, fun c hc => by cases hc⟩
        | Scalar k => exact ⟨_, by simp [is_any_eq]; rfl, fun c hc => by cases hc⟩
        | Measure f s => exact ⟨_, by simp [is_any_eq]; rfl, fun c hc => by cases hc⟩
        | Inst es =>
          obtain ⟨sb, hsb, hs'⟩ := subset_spec (alloc.vec.Vec.deref ds) (alloc.vec.Vec.deref es)
          cases sb with
          | false => exact ⟨_, by simp [is_any_eq, hsb]; rfl, fun c hc => by cases hc⟩
          | true =>
            have hs : ∀ d ∈ ds.val, d ∈ es.val := by simpa using hs' rfl
            refine ⟨_, by simp [is_any_eq, hsb]; rfl, fun c hc ty hty => ?_⟩
            cases hc
            simp only [Sem, absBase] at hty ⊢
            refine ⟨⟨ids es, by rw [hty], fun d hd => ?_⟩, by rw [hty]⟩
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
            exact List.mem_map.2 ⟨x, hs x hx, rfl⟩
      · exact ⟨_, by simp [is_any_eq, he]; rfl, fun c hc => by cases hc⟩
    | AtLeast es =>
      by_cases he : al = bl
      · subst he
        obtain ⟨r, hr, hv⟩ := union_spec ds (alloc.vec.Vec.deref es) t
        cases r with
        | Ok v =>
          obtain ⟨h1, h2⟩ := hv v rfl
          refine ⟨_, by simp [is_any_eq, hr]; rfl, fun c hc ty hty => ?_⟩
          cases hc
          simp only [Sem] at hty ⊢
          obtain ⟨E, hE, hsub⟩ := hty
          refine ⟨⟨E, hE, fun d hd => ?_⟩, ⟨E, by rw [hE], fun d hd => ?_⟩⟩
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
            exact hsub _ (List.mem_map.2 ⟨x, h1 x hx, rfl⟩)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
            exact hsub _ (List.mem_map.2 ⟨x, h2 x (by simpa using hx), rfl⟩)
        | Err e => exact ⟨_, by simp [is_any_eq, hr]; rfl, fun c hc => by cases hc⟩
      · exact ⟨_, by simp [is_any_eq, he]; rfl, fun c hc => by cases hc⟩

theorem as_list_spec (s : check.Syn) :
    ∃ r, check.as_list s = ok r ∧
      ∀ l, r = some l → ∀ ty, Sem l ty → Sem s ty ∧ ∃ te, ty = .list te := by
  unfold check.as_list
  rcases s with ⟨n, f⟩
  by_cases h : 1#usize ≤ n
  · refine ⟨_, by simp [h]; rfl, fun l hl ty hty => ?_⟩
    cases hl
    refine ⟨hty, ?_⟩
    obtain ⟨u, rfl⟩ := sem_lists hty
    have h1 : 1 ≤ n.val := by scalar_tac
    obtain ⟨k, hk⟩ : ∃ k, n.val = k + 1 := ⟨n.val - 1, by omega⟩
    exact ⟨wrap k u, by simp only [hk, wrap]⟩
  · cases f with
    | Any =>
      refine ⟨_, by simp [h, is_any_eq]; rfl, fun l hl ty hty => ?_⟩
      cases hl
      obtain ⟨u, rfl⟩ := hty
      refine ⟨⟨wrap 1 u, by simp [wrap]; exact (by scalar_tac : n.val = 0) ▸ rfl⟩, ⟨u, by simp [wrap]⟩⟩
    | Exact b => exact ⟨_, by simp [h, is_any_eq]; rfl, fun l hl => by cases hl⟩
    | AtLeast ds => exact ⟨_, by simp [h, is_any_eq]; rfl, fun l hl => by cases hl⟩

theorem elem_spec (s : check.Syn) :
    ∃ r, check.elem s = ok r ∧ ∀ e, r = some e → ∀ ty, Sem e ty → Sem s (.list ty) := by
  unfold check.elem
  rcases s with ⟨n, f⟩
  by_cases h : 1#usize ≤ n
  · have h1 : 1 ≤ n.val := by scalar_tac
    obtain ⟨m, hm, hmv⟩ := usize_sub_ok n 1#usize (by simpa using h1)
    refine ⟨_, by simp [h, hm]; rfl, fun e he ty hty => ?_⟩
    cases he
    have hn : n.val = m.val + 1 := by simp at hmv; omega
    unfold Sem at hty ⊢
    simp only at hty ⊢
    rw [hn]
    cases f with
    | Any => obtain ⟨u, rfl⟩ := hty; exact ⟨u, rfl⟩
    | Exact b => rw [hty]; rfl
    | AtLeast ds => obtain ⟨es, rfl, hes⟩ := hty; exact ⟨es, rfl, hes⟩
  · cases f with
    | Any =>
      refine ⟨_, by simp [h, is_any_eq]; rfl, fun e he ty hty => ?_⟩
      cases he
      have h0 : n.val = 0 := by scalar_tac
      exact ⟨.list ty, by simp [h0, wrap]⟩
    | Exact b => exact ⟨_, by simp [h, is_any_eq]; rfl, fun e he => by cases he⟩
    | AtLeast ds => exact ⟨_, by simp [h, is_any_eq]; rfl, fun e he => by cases he⟩

def pickBase : check.Flex → program.Base
  | .Any => .Bool
  | .Exact b => b
  | .AtLeast ds => .Inst ds

/-- The element type a list operator over a term of synthesized type `s` binds. -/
def bTyL (s : check.Syn) : Option LTy :=
  if 1 ≤ s.lists.val then some (wrap (s.lists.val - 1) (absBase (pickBase s.flex)))
  else match s.flex with
    | .Any => some .bool
    | _ => none

theorem binder_ty_spec (s : check.Syn) :
    ∃ r, check.binder_ty s = ok r ∧
      ∀ te, r = some te → bTyL s = some (absTy te) ∧ Sem s (.list (absTy te)) := by
  unfold check.binder_ty
  rcases s with ⟨n, f⟩
  by_cases h : 1#usize ≤ n
  · have h1 : 1 ≤ n.val := by scalar_tac
    obtain ⟨m, hm, hmv⟩ := usize_sub_ok n 1#usize (by simpa using h1)
    refine ⟨_, by simp [h, hm, pick_eq]; rfl, fun te he => ?_⟩
    cases he
    have hn : n.val = m.val + 1 := by simp at hmv; omega
    refine ⟨?_, ?_⟩
    · simp only [bTyL, h1, ite_true, Option.some.injEq]
      cases f <;> simp [absTy, pickP, pickBase, hn]
    · have := sem_pick ⟨m, f⟩
      unfold Sem at this ⊢
      simp only at this ⊢
      rw [hn]
      cases f with
      | Any => obtain ⟨u, hu⟩ := this; exact ⟨u, by rw [hu]; rfl⟩
      | Exact b => rw [this]; rfl
      | AtLeast ds => obtain ⟨es, he, hes⟩ := this; exact ⟨es, by rw [he]; rfl, hes⟩
  · have h0 : n.val = 0 := by scalar_tac
    cases f with
    | Any =>
      refine ⟨_, by simp [h, is_any_eq, check.bool_ty]; rfl, fun te he => ?_⟩
      cases he
      refine ⟨by simp [bTyL, h0, absTy, wrap, absBase], ⟨.list .bool, ?_⟩⟩
      simp [absTy, wrap, absBase, h0]
    | Exact b => exact ⟨_, by simp [h, is_any_eq]; rfl, fun te he => by cases he⟩
    | AtLeast ds => exact ⟨_, by simp [h, is_any_eq]; rfl, fun te he => by cases he⟩

theorem inst_defs_spec (s : check.Syn) :
    ∃ r, check.inst_defs s = ok r ∧ ∀ ds, r = some ds → Sem s (.inst (ids ds)) := by
  unfold check.inst_defs
  rcases s with ⟨n, f⟩
  by_cases h : n = 0#usize
  · subst h
    cases f with
    | Any => exact ⟨_, by simp; rfl, fun ds hd => by cases hd⟩
    | Exact b =>
      cases b with
      | Bool => exact ⟨_, by simp; rfl, fun ds hd => by cases hd⟩
      | Scalar k => exact ⟨_, by simp; rfl, fun ds hd => by cases hd⟩
      | Measure f s => exact ⟨_, by simp; rfl, fun ds hd => by cases hd⟩
      | Inst es =>
        refine ⟨_, by simp; rfl, fun ds hd => ?_⟩
        cases hd
        simp [Sem, wrap, absBase]
    | AtLeast es =>
      refine ⟨_, by simp; rfl, fun ds hd => ?_⟩
      cases hd
      exact ⟨ids es, by simp [wrap], fun _ h => h⟩
  · exact ⟨_, by simp [h]; rfl, fun ds hd => by cases hd⟩

theorem is_scalar_spec (s : check.Syn) :
    ∃ r, check.is_scalar s = ok r ∧ (r = true → ∃ k, Sem s (.scalar k)) := by
  unfold check.is_scalar
  rcases s with ⟨n, f⟩
  by_cases h : n = 0#usize
  · subst h
    cases f with
    | Any => exact ⟨_, by simp; rfl, fun _ => ⟨.Number, ⟨.scalar .Number, by simp [wrap]⟩⟩⟩
    | Exact b =>
      cases b with
      | Bool => exact ⟨_, by simp; rfl, fun h => by cases h⟩
      | Scalar k => exact ⟨_, by simp; rfl, fun _ => ⟨k, by simp [Sem, wrap, absBase]⟩⟩
      | Measure f s => exact ⟨_, by simp; rfl, fun h => by cases h⟩
      | Inst es => exact ⟨_, by simp; rfl, fun h => by cases h⟩
    | AtLeast es => exact ⟨_, by simp; rfl, fun h => by cases h⟩
  · exact ⟨_, by simp [h]; rfl, fun h => by cases h⟩

/-- `r` is the first index of `f` among the first `n` of `l`. -/
def FirstIn (l : List Usize) (f : Usize) (n : Nat) : Option Usize → Prop
  | some j => j.val < n ∧ l[j.val]? = some f ∧ ∀ k < j.val, l[k]? ≠ some f
  | none => ∀ k < n, l[k]? ≠ some f

theorem first_index_step (l : List Usize) (f : Usize) (i : Usize) (hi : i.val < l.length)
    (found : Option Usize) (h : FirstIn l f i.val found) :
    ∃ r, check.first_index found i (decide (l[i.val] = f)) = ok r ∧ FirstIn l f (i.val + 1) r := by
  unfold check.first_index
  cases found with
  | some j =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨some j, rfl, by omega, h2, h3⟩
  | none =>
    by_cases he : l[i.val] = f
    · refine ⟨some i, by simp only [decide_eq_true he]; rfl, by omega,
        by simp [List.getElem?_eq_getElem hi, he], fun k hk => h k hk⟩
    · refine ⟨none, by simp only [decide_eq_false he]; rfl, fun k hk => ?_⟩
      by_cases hk' : k = i.val
      · subst hk'; simp [List.getElem?_eq_getElem hi, he]
      · exact h k (by omega)

theorem find_param_spec (ps : Slice program.ParamDecl) (f : Usize) :
    ∃ r, check.find_param ps f = ok r ∧ FirstIn (ps.val.map (·.name)) f ps.val.length r := by
  unfold check.find_param check.find_param_loop
  obtain ⟨st, hl, hi⟩ := index_inv (fun p => check.find_param_loop.body ps f p.1 p.2) ps.val.length id
    (fun i found => FirstIn (ps.val.map (·.name)) f i found)
    (by
      intro i st hi hinv
      have hi' : i < Slice.len ps := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i ps.val.length hi (by scalar_tac)
      obtain ⟨r, hr, hr'⟩ := first_index_step (ps.val.map (·.name)) f i (by simpa using hi) st hinv
      refine ⟨r, j, ?_, hjv, hr'⟩
      simp only [List.getElem_map] at hr
      simp [check.find_param_loop.body, hi', slice_index ps i hi, hr, hj])
    (by
      intro i st hi
      have : ¬ (i < Slice.len ps) := by simp; omega
      simp [check.find_param_loop.body, this])
    0#usize none (fun k hk => by simp at hk) (by simp)
  exact ⟨st, hl, hi⟩

theorem find_result_spec (rs : Slice program.ResultDecl) (f : Usize) :
    ∃ r, check.find_result rs f = ok r ∧ FirstIn (rs.val.map (·.name)) f rs.val.length r := by
  unfold check.find_result check.find_result_loop
  obtain ⟨st, hl, hi⟩ := index_inv (fun p => check.find_result_loop.body rs f p.1 p.2) rs.val.length id
    (fun i found => FirstIn (rs.val.map (·.name)) f i found)
    (by
      intro i st hi hinv
      have hi' : i < Slice.len rs := hi
      obtain ⟨j, hj, hjv⟩ := succ_ok i rs.val.length hi (by scalar_tac)
      obtain ⟨r, hr, hr'⟩ := first_index_step (rs.val.map (·.name)) f i (by simpa using hi) st hinv
      refine ⟨r, j, ?_, hjv, hr'⟩
      simp only [List.getElem_map] at hr
      simp [check.find_result_loop.body, hi', slice_index rs i hi, hr, hj])
    (by
      intro i st hi
      have : ¬ (i < Slice.len rs) := by simp; omega
      simp [check.find_result_loop.body, this])
    0#usize none (fun k hk => by simp at hk) (by simp)
  exact ⟨st, hl, hi⟩

/-- What `field_of` finds: the first parameter of the name, else the first result. -/
def FieldIs (d : program.Def) (f : Usize) : Option check.Field → Prop
  | some (.Param i) => FirstIn (d.params.val.map (·.name)) f d.params.val.length (some i)
  | some (.Result i) => FirstIn (d.params.val.map (·.name)) f d.params.val.length none ∧
      FirstIn (d.results.val.map (·.name)) f d.results.val.length (some i)
  | none => FirstIn (d.params.val.map (·.name)) f d.params.val.length none ∧
      FirstIn (d.results.val.map (·.name)) f d.results.val.length none

theorem field_of_spec (d : program.Def) (f : Usize) :
    ∃ r, check.field_of d f = ok r ∧ FieldIs d f r := by
  unfold check.field_of
  obtain ⟨r1, h1, i1⟩ := find_param_spec (alloc.vec.Vec.deref d.params) f
  obtain ⟨r2, h2, i2⟩ := find_result_spec (alloc.vec.Vec.deref d.results) f
  simp only [deref_val] at i1 i2
  cases r1 with
  | some i => exact ⟨some (.Param i), by simp [h1], i1⟩
  | none =>
    cases r2 with
    | some i => exact ⟨some (.Result i), by simp [h1, h2], i1, i2⟩
    | none => exact ⟨none, by simp [h1, h2], i1, i2⟩

/-- The declared type of a field. -/
def fieldTyOf (d : program.Def) : check.Field → Option program.Ty
  | .Param i => (d.params.val[i.val]?).map (·.ty)
  | .Result i => (d.results.val[i.val]?).map (·.ty)

theorem field_ty_spec (d : program.Def) (f : Usize) :
    ∃ r, check.field_ty d f = ok r ∧ ∀ ty, r = some ty →
      ∃ fld, check.field_of d f = ok (some fld) ∧ FieldIs d f (some fld) ∧ fieldTyOf d fld = some ty := by
  unfold check.field_ty
  obtain ⟨r, hr, hi⟩ := field_of_spec d f
  cases r with
  | none => exact ⟨_, by simp [hr]; rfl, fun ty h => by cases h⟩
  | some fld =>
    cases fld with
    | Param i =>
      have hl : i.val < d.params.val.length := by
        obtain ⟨h1, _⟩ := hi; simpa using h1
      refine ⟨_, by simp [hr, vec_index_usize _ _ hl]; rfl, fun ty h => ?_⟩
      cases h
      exact ⟨_, hr, hi, by simp [fieldTyOf, hl]⟩
    | Result i =>
      have hl : i.val < d.results.val.length := by
        obtain ⟨_, h1, _⟩ := hi; simpa using h1
      refine ⟨_, by simp [hr, vec_index_usize _ _ hl]; rfl, fun ty h => ?_⟩
      cases h
      exact ⟨_, hr, hi, by simp [fieldTyOf, hl]⟩

end LemmaVerified
