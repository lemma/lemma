import Proofs.CheckingMeasures

/-! The premises of terms on ranges, on primitives and on lists, and of types
(`core/src/checking.rs`, `CORE.md` 6.3). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open programs Specification

/-! ## Ranges (6.3) -/

/-- What is checked of one operand. -/
theorem lone_spec (es : Slice Usize) {f : Result Bool} {P : Usize → Prop}
    (hf : ∀ a, es.val = [a] → f ⦃ r => r = true ↔ P a ⦄) :
    (if Slice.len es = 1#usize then f else ok false)
      ⦃ r => r = true ↔ ∃ a, es.val = [a] ∧ P a ⦄ := by
  split_ifs with h
  · have hl : es.val.length = 1 := by scalar_tac
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
    refine spec_mono (hf a ha) fun r hr => ?_
    rw [hr, ha]
    simp
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨a, ha, -⟩
    have : es.val.length = 1 := by rw [ha]; rfl
    scalar_tac

theorem index_only {es : Slice Usize} {a : Usize} (h : es.val = [a]) :
    Slice.index_usize es 0#usize = ok a := by
  have hs : Slice.index_usize es 0#usize ⦃ x => x = a ⦄ := by
    step as ⟨x, hx⟩
    simpa [h] using hx
  obtain ⟨x, hx, rfl⟩ := spec_imp_exists hs
  exact hx

theorem endKind_date (x : EndType) : baseKind (endBase x) = some .Date ↔ x = .Date := by
  cases x <;> simp [endBase, baseKind]

theorem is_ordered_spec (k : Kind) : operators.is_ordered k ⦃ b => b = true ↔ Ordered k ⦄ := by
  cases k <;> simp [operators.is_ordered, Ordered]

theorem is_ordered_kind_spec (o : Option Kind) :
    checking.is_ordered_kind o ⦃ b => b = true ↔ ∃ k, Ordered k ∧ o = some k ⦄ := by
  unfold checking.is_ordered_kind
  cases o with
  | none => simp
  | some k =>
    refine spec_mono (is_ordered_spec k) fun b hb => ?_
    rw [hb]
    simp

/-- 6.3: `range`. -/
theorem all_ends_spec (p : Program) (es : Slice Usize) (T : Ty) :
    checking.all_ends p es T ⦃ r => r = true ↔ RangeTyped p es.val T ⦄ := by
  refine spec_mono (pair_spec es (P := fun a b => ∃ x, IsRange T x ∧
    HasType p a ⟨none, endBase x⟩ ∧ HasType p b ⟨none, endBase x⟩) fun a b ha => ?_) fun r hr => ?_
  · simp only [index_first ha, index_second ha, bind_ok]
    split_ifs with h1 h2
    · have hi : a.val < p.terms.val.length := by scalar_tac
      have hj : b.val < p.terms.val.length := by scalar_tac
      have hg := List.getElem?_eq_getElem hi
      have hk := List.getElem?_eq_getElem hj
      rw [index_eq hg, bind_ok, index_eq hk, bind_ok]
      refine spec_mono (and_spec (is_end_of_spec _ T) fun _ => is_end_of_spec _ T) fun r hr => ?_
      rw [hr]
      simp only [HasType, hg, hk, Option.some.injEq, exists_eq_left']
      constructor
      · rintro ⟨⟨x, hx, h1⟩, y, hy, h2⟩
        obtain rfl : x = y := by
          have := hx.2.symm.trans hy.2
          simpa using this
        exact ⟨x, hx, h1, h2⟩
      · rintro ⟨x, hx, h1, h2⟩; exact ⟨⟨x, hx, h1⟩, x, hx, h2⟩
    · have hj : p.terms.val.length ≤ b.val := by scalar_tac
      simp [HasType, List.getElem?_eq_none hj]
    · have hi : p.terms.val.length ≤ a.val := by scalar_tac
      simp [HasType, List.getElem?_eq_none hi]
  · rw [hr, RangeTyped]
    constructor
    · rintro ⟨a, b, he, x, h⟩; exact ⟨a, b, x, he, h⟩
    · rintro ⟨a, b, x, he, h⟩; exact ⟨a, b, he, x, h⟩

/-- 6.3: `lower` and `upper`. -/
theorem end_of_typed_spec (p : Program) (es : Slice Usize) (T : Ty) :
    checking.end_of_typed p es T ⦃ r => r = true ↔ EndTyped p es.val T ⦄ := by
  refine lone_spec es fun a ha => ?_
  rw [index_only ha, bind_ok]
  refine spec_mono (at_spec p.terms a fun node _ => ends_fit_spec node.ty T) fun r hr => ?_
  rw [hr, HasRange]
  constructor
  · rintro ⟨node, hn, h1, x, h⟩; exact ⟨h1, node, x, hn, h⟩
  · rintro ⟨h1, node, x, hn, h⟩; exact ⟨node, hn, h1, x, h⟩

theorem meets_ends_spec (p : Program) (m : MeasureType) (T : Ty) :
    checking.meets_ends p m T
      ⦃ r => r = true ↔ ∃ n, IsRange T (.Measure n) ∧ Meet p m n ⦄ := by
  unfold checking.meets_ends
  step as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨n, hn, -⟩
    cases (ho n).mpr hn
  | some n =>
    refine spec_mono (measures_meet_spec p m n) fun r hr => ?_
    rw [hr]
    constructor
    · exact fun h => ⟨n, (ho n).mp rfl, h⟩
    · rintro ⟨n', hn, h⟩
      cases (ho n').mpr hn
      exact h

theorem kind_has_ends_spec (o : Option Kind) (T : Ty) : checking.kind_has_ends o T
    ⦃ r => r = true ↔ ∃ k, o = some k ∧ Ordered k ∧
      ∃ x, IsRange T x ∧ baseKind (endBase x) = some k ⦄ := by
  unfold checking.kind_has_ends
  cases o with
  | none => simp
  | some k =>
    refine spec_mono (and_spec (is_ordered_spec k) fun _ => has_ends_spec T k) fun r hr => ?_
    rw [hr]
    simp

theorem kindOfType_measure {T : Ty} {m : MeasureType} (h : IsMeasure T m) :
    kindOfType T = none := by
  simp [kindOfType, h.1, h.2, baseKind]

theorem is_member_of_spec (p : Program) (T R : Ty) : checking.is_member_of p T R
    ⦃ r => r = true ↔
      (∃ k, kindOfType T = some k ∧ Ordered k ∧
        ∃ x, IsRange R x ∧ baseKind (endBase x) = some k) ∨
      ∃ m, IsMeasure T m ∧ ∃ n, IsRange R (.Measure n) ∧ Meet p m n ⦄ := by
  unfold checking.is_member_of
  step as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [kind_of_eq, bind_ok]
    refine spec_mono (kind_has_ends_spec _ R) fun r hr => ?_
    rw [hr, or_iff_left]
    rintro ⟨m, hm, -⟩
    cases (ho m).mpr hm
  | some m =>
    refine spec_mono (meets_ends_spec p m R) fun r hr => ?_
    have hm := (ho m).mp rfl
    rw [hr, kindOfType_measure hm]
    simp only [reduceCtorEq, false_and, exists_false, false_or]
    constructor
    · exact fun h => ⟨m, hm, h⟩
    · rintro ⟨n, hn, h⟩
      cases (ho n).mpr hn
      exact h

/-- 6.3: `member`. -/
theorem member_typed_spec (p : Program) (es : Slice Usize) (T : Ty) :
    checking.member_typed p es T ⦃ r => r = true ↔ MemberTyped p es.val T ⦄ := by
  refine spec_mono (pair_spec es (P := fun a b => kindOfType T = some .Boolean ∧
    ((∃ k x, HasKind p a k ∧ Ordered k ∧ HasRange p b fun y => y = x ∧
        baseKind (endBase x) = some k) ∨
     HasMeasure p a fun m => HasRange p b fun x => ∃ n, x = .Measure n ∧ Meet p m n))
    fun a b ha => ?_) fun r hr => ?_
  · simp only [index_first ha, index_second ha, bind_ok]
    split_ifs with h1 h2
    · have hi : a.val < p.terms.val.length := by scalar_tac
      have hj : b.val < p.terms.val.length := by scalar_tac
      have hg := List.getElem?_eq_getElem hi
      have hk := List.getElem?_eq_getElem hj
      refine and_spec (is_spec T _) fun _ => ?_
      rw [index_eq hg, bind_ok, index_eq hk, bind_ok]
      refine spec_mono (is_member_of_spec p _ _) fun r hr => ?_
      rw [hr]
      simp only [HasKind, HasMeasure, HasRange, hg, hk, Option.some.injEq]
      constructor
      · rintro (⟨k, h1, h2, x, h3, h4⟩ | ⟨m, h1, n, h2, h3⟩)
        · exact .inl ⟨k, x, ⟨_, rfl, h1⟩, h2, _, x, rfl, h3, rfl, h4⟩
        · exact .inr ⟨_, m, rfl, h1, _, _, rfl, h2, n, rfl, h3⟩
      · rintro (⟨k, x, ⟨_, rfl, h1⟩, h2, _, _, rfl, h3, rfl, h4⟩ |
          ⟨_, m, rfl, h1, _, _, rfl, h2, n, rfl, h3⟩)
        · exact .inl ⟨k, h1, h2, _, h3, h4⟩
        · exact .inr ⟨m, h1, n, h2, h3⟩
    · have hj : p.terms.val.length ≤ b.val := by scalar_tac
      simp [HasRange, HasMeasure, List.getElem?_eq_none hj]
    · have hi : p.terms.val.length ≤ a.val := by scalar_tac
      simp [HasKind, HasMeasure, List.getElem?_eq_none hi]
  · rw [hr, MemberTyped]
    constructor
    · rintro ⟨a, b, he, hk, h⟩; exact ⟨hk, a, b, he, h⟩
    · rintro ⟨hk, a, b, he, h⟩; exact ⟨a, b, he, hk, h⟩

/-- 6.3: a shift by a measure of a family of the kind. -/
theorem shift_typed_spec (p : Program) (es : Slice Usize) (kind : FamilyKind) (T : Ty) :
    checking.shift_typed p es kind T ⦃ r => r = true ↔ ShiftTyped p es.val kind T ⦄ := by
  refine spec_mono (pair_spec es (P := fun a b => kindOfType T = some .Date ∧ HasKind p a .Date ∧
    HasMeasure p b fun m => FamilyIs p m.family kind) fun a b ha => ?_) fun r hr => ?_
  · simp only [index_first ha, index_second ha, bind_ok]
    exact and_spec (is_spec T _) fun _ => and_spec (has_kind_spec p a _) fun _ =>
      operand_check_spec p b fun m => is_family_kind_spec p m.family kind
  · rw [hr, ShiftTyped]
    constructor
    · rintro ⟨a, b, he, hk, h⟩; exact ⟨hk, a, b, he, h⟩
    · rintro ⟨hk, a, b, he, h⟩; exact ⟨a, b, he, hk, h⟩

/-- 8.2: the calendar year, month or week of a date. -/
theorem calendar_typed_spec (p : Program) (es : Slice Usize) (T : Ty) :
    checking.calendar_typed p es T ⦃ r => r = true ↔ CalendarTyped p es.val T ⦄ := by
  refine lone_spec es fun a ha => ?_
  rw [index_only ha, bind_ok]
  refine and_spec (has_kind_spec p a _) fun _ => ?_
  refine spec_mono (has_ends_spec T .Date) fun r hr => ?_
  simp [hr, endKind_date]

/-! ## Indices (6.3) -/

theorem forall₂_index {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : l.length = m.length) :
    List.Forall₂ R l m ↔ ∀ i, ∀ hl : i < l.length, ∀ hm : i < m.length, R l[i] m[i] := by
  constructor
  · intro hf i hl hm
    exact (List.forall₂_iff_get.mp hf).2 i hl hm
  · intro hf
    exact List.forall₂_iff_get.mpr ⟨h, hf⟩

/-- A check of the operands after the first, with the parts of a key. -/
theorem key_operands_spec {p : Program} {e : Usize} {es' : List Usize} {es : Slice Usize}
    (hes : es.val = e :: es') (key : Slice KeyPart) (hlen : es'.length = key.val.length)
    {P : Ty → KeyPart → Prop} {g : Ty → KeyPart → Result Bool}
    (hg : ∀ T part, g T part ⦃ b => b = true ↔ P T part ⦄) (f : Usize → Result Bool)
    (hf : ∀ i, f i = do
      let i1 ← i + 1#usize
      let i2 ← Slice.index_usize es i1
      if i2 < alloc.vec.Vec.len p.terms then do
        let i4 ← Slice.index_usize es i1
        let node ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Node) p.terms i4
        let kp ← Slice.index_usize key i
        g node.ty kp
      else ok false)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (hbody : ∀ all i, body all i =
      if i < Slice.len key then
        if all = true then do
          let all1 ← f i
          let i1 ← i + 1#usize
          ok (cont (all1, i1))
        else ok (done all)
      else ok (done all)) :
    loop (fun x => match x with | (all, i) => body all i) (true, 0#usize)
      ⦃ r => r = true ↔ List.Forall₂ (fun a part => ∃ n, p.terms.val[a.val]? = some n ∧ P n.ty part)
        es' key.val ⦄ := by
  refine spec_mono (all_loop_spec (Slice.len key) f
    (P := fun i => ∀ hl : i < es'.length, ∀ hm : i < key.val.length,
      ∃ n, p.terms.val[es'[i].val]? = some n ∧ P n.ty key.val[i]) (fun i hi => ?_) body hbody)
    fun r hr => ?_
  · have hk : i.val < key.val.length := by simpa using hi
    have hl : i.val < es'.length := by omega
    rw [hf]
    have hcap := es.property
    rw [hes, List.length_cons] at hcap
    step as ⟨i1, hi1⟩
    have hb : i1.val < es.val.length := by rw [hes, List.length_cons]; omega
    step as ⟨a, ha⟩
    have hae : a = es'[i.val] := by
      rw [ha]
      simp [hes, hi1]
    split_ifs with hlt
    · have hlt' : a.val < p.terms.val.length := by scalar_tac
      step as ⟨a', ha'⟩
      have hae' : a' = a := by rw [ha', ha]
      subst hae'
      step as ⟨node, hn⟩
      have hn : p.terms.val[a'.val]? = some node := by
        rw [hn]; exact List.getElem?_eq_getElem _
      step as ⟨kp, hkp⟩
      refine spec_mono (hg node.ty kp) fun b hb => ?_
      rw [hb, hkp]
      constructor
      · intro h _ _
        exact ⟨node, hae ▸ hn, h⟩
      · intro h
        obtain ⟨m, hm, h⟩ := h hl hk
        rw [← hae, hn] at hm
        obtain rfl := Option.some.inj hm
        exact h
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      intro h
      obtain ⟨m, hm, -⟩ := h hl hk
      have := (List.getElem?_eq_some_iff.mp hm).1
      rw [← hae] at this
      exact hlt (by scalar_tac)
  · rw [hr, forall₂_index hlen]
    constructor
    · intro h i hl hm
      exact h i (by simpa using hm) hl hm
    · intro h i _ hl hm
      exact h i hl hm

/-- 6.3: `entry`. -/
theorem entry_typed_spec (p : Program) (es : Slice Usize) (T : Ty) :
    checking.entry_typed p es T ⦃ r => r = true ↔ EntryTyped p es.val T ⦄ := by
  unfold checking.entry_typed
  have hi := index_of_spec T
  step with hi as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨x, e, es', node, hx, -⟩
    exact absurd ((ho x).mpr hx) (by simp)
  | some x =>
    have hx : IsIndex T x := (ho x).mp rfl
    have hone : ∀ y, IsIndex T y → y = x := fun y hy =>
      (Option.some.inj ((ho y).mpr hy)).symm
    cases hes : es.val with
    | nil =>
      simp only
      step as ⟨b, hb⟩
      have hb : b = true := by simp_all
      subst hb
      simp only [ite_true, spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨y, e, es', node, -, -, he, -⟩
      simp at he
    | cons e es' =>
      simp only
      step as ⟨b, hb⟩
      have hb : b = false := by simp_all
      subst hb
      simp only [Bool.false_eq_true, ite_false]
      unfold checking.entry_of
      by_cases h1x : 1 ≤ x.length.val
      swap
      · have : ¬ 1#usize ≤ x.length := by scalar_tac
        simp only [this, ite_false, spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨y, e', es'', node, hy, h1, -⟩
        obtain rfl := hone y hy
        exact h1x h1
      have h1x' : 1#usize ≤ x.length := by scalar_tac
      rw [ite_eq_left h1x']
      step as ⟨i, hi⟩
      have hlen : i.val = es'.length := by rw [hi]; simp [hes]
      split_ifs with hl
      · have hl' : es'.length = x.key.val.length := by scalar_tac
        have h0 : 0 < es.val.length := by simp [hes]
        step as ⟨a, ha⟩
        have hae : a = e := by rw [ha]; simp [hes]
        subst hae
        have h1 : checking.operand_is_instance p a (alloc.vec.Vec.deref x.definitions) ⦃ r =>
            r = true ↔ ∃ node, p.terms.val[a.val]? = some node ∧ node.ty.list = none ∧
              BaseFits node.ty.base (.Instance x.definitions) ⦄ := by
          unfold checking.operand_is_instance
          exact at_spec p.terms a fun n _ => is_instance_of_spec n.ty x.definitions
        have h2 : checking.key_parts_typed p es (alloc.vec.Vec.deref x.key) ⦃ r =>
            r = true ↔ List.Forall₂ (fun a part => ∃ n, p.terms.val[a.val]? = some n ∧
              KeyPartType n.ty part) es' x.key.val ⦄ := by
          have := key_operands_spec (p := p) hes (alloc.vec.Vec.deref x.key) (by simpa using hl')
            is_key_part_spec (checking.key_part_typed p es (alloc.vec.Vec.deref x.key))
            (fun _ => rfl) (checking.key_parts_typed_loop.body p es (alloc.vec.Vec.deref x.key))
            fun _ _ => rfl
          rw [deref_val] at this
          exact this
        refine spec_mono (and_spec h1 fun _ => h2) fun r hr => ?_
        rw [hr]
        constructor
        · rintro ⟨⟨node, hn, hno, hf⟩, hk⟩
          exact ⟨x, a, es', node, hx, h1x, rfl, hn, hno, hf, hk⟩
        · rintro ⟨y, e', es'', node, hy, -, he, hn, hno, hf, hk⟩
          obtain rfl := hone y hy
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          exact ⟨⟨node, hn, hno, hf⟩, hk⟩
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨y, e', es'', node, hy, -, he, -, -, -, hk⟩
        obtain rfl := hone y hy
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        have := hk.length_eq
        exact hl (by scalar_tac)

/-- 6.3: `lookup`. -/
theorem lookup_typed_spec (p : Program) (es : Slice Usize) (T : Ty) :
    checking.lookup_typed p es T ⦃ r => r = true ↔ LookupTyped p es.val T ⦄ := by
  unfold checking.lookup_typed
  cases hes : es.val with
  | nil =>
    step as ⟨b, hb⟩
    have hb : b = true := by simp_all
    subst hb
    simp only [ite_true, spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨y, e, es', node, he, -⟩
    simp at he
  | cons e es' =>
    step as ⟨b, hb⟩
    have hb : b = false := by simp_all
    subst hb
    simp only [Bool.false_eq_true, ite_false]
    have h0 : 0 < es.val.length := by simp [hes]
    step as ⟨a, ha⟩
    have hae : a = e := by rw [ha]; simp [hes]
    subst hae
    split_ifs with hlt
    · have hlt' : a.val < p.terms.val.length := by scalar_tac
      unfold checking.lookup_of
      step as ⟨a', ha'⟩
      have hae' : a' = a := by rw [ha']; simp [hes]
      subst hae'
      step as ⟨node, hn⟩
      have hn : p.terms.val[a'.val]? = some node := by
        rw [hn]; exact List.getElem?_eq_getElem _
      have hi := index_of_spec node.ty
      step with hi as ⟨o, ho⟩
      cases o with
      | none =>
        simp only [spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨x, e, es'', node', he, hn', hx, -⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        rw [hn] at hn'
        obtain rfl := Option.some.inj hn'
        exact absurd ((ho x).mpr hx) (by simp)
      | some x =>
        have hx : IsIndex node.ty x := (ho x).mp rfl
        unfold checking.lookup_in
        simp only
        step as ⟨i, hi⟩
        have hlen : i.val = es'.length := by rw [hi]; simp [hes]
        have hback : ∀ {Q : Prop}, LookupTyped p (a' :: es') T → (List.Forall₂ (fun a part => ∃ n,
            p.terms.val[a.val]? = some n ∧ KeyValueType n.ty part) es' x.key.val →
              T.list = none → BaseFits (.Instance x.definitions) T.base → Q) → Q := by
          rintro Q ⟨y, e, es'', node', he, hn', hy, hl, hf, hk⟩ h
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          rw [hn] at hn'
          obtain rfl := Option.some.inj hn'
          obtain rfl : y = x := (Option.some.inj ((ho y).mpr hy)).symm
          exact h hk hl hf
        split_ifs with hl
        · have hl' : es'.length = x.key.val.length := by scalar_tac
          have h2 : checking.key_values_typed p es (alloc.vec.Vec.deref x.key) ⦃ r =>
              r = true ↔ List.Forall₂ (fun a part => ∃ n, p.terms.val[a.val]? = some n ∧
                KeyValueType n.ty part) es' x.key.val ⦄ := by
            have := key_operands_spec (p := p) hes (alloc.vec.Vec.deref x.key) (by simpa using hl')
              is_key_value_spec (checking.key_value_typed p es (alloc.vec.Vec.deref x.key))
              (fun _ => rfl) (checking.key_values_typed_loop.body p es (alloc.vec.Vec.deref x.key))
              fun _ _ => rfl
            rw [deref_val] at this
            exact this
          refine spec_mono (and_spec (is_instances_spec T x.definitions) fun _ => h2) fun r hr => ?_
          rw [hr]
          constructor
          · rintro ⟨⟨hl, hf⟩, hk⟩
            exact ⟨x, a', es', node, rfl, hn, hx, hl, hf, hk⟩
          · intro h
            exact hback h fun hk hl hf => ⟨⟨hl, hf⟩, hk⟩
        · simp only [spec_ok, Bool.false_eq_true, false_iff]
          intro h
          refine hback h fun hk _ _ => hl ?_
          have := hk.length_eq
          scalar_tac
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨x, e, es'', node', he, hn', -⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      have := (List.getElem?_eq_some_iff.mp hn').1
      exact hlt (by scalar_tac)

/-! ## Primitives (6.3) -/

/-- 6.3, primitive, `++` and `top`. -/
theorem primitive_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (T : Ty) :
    checking.primitive_typed p op es T ⦃ b => b = true ↔ PrimitiveTyped p op es.val T ⦄ := by
  unfold checking.primitive_typed
  cases op with
  | Append => exact append_typed_spec p es T
  | Top => exact top_typed_spec p es T
  | Entry => exact entry_typed_spec p es T
  | Lookup => exact lookup_typed_spec p es T
  | Range => exact all_ends_spec p es T
  | Lower => exact end_of_typed_spec p es T
  | Upper => exact end_of_typed_spec p es T
  | Member => exact member_typed_spec p es T
  | ShiftDuration => exact shift_typed_spec p es .Duration T
  | ShiftCalendar => exact shift_typed_spec p es .Calendar T
  | CalendarYear => exact calendar_typed_spec p es T
  | CalendarMonth => exact calendar_typed_spec p es T
  | CalendarWeek => exact calendar_typed_spec p es T
  | _ => exact plain_typed_spec p _ es T

/-! ## Primitives whose results are measures (6.3) -/

theorem forall_operands_spec (p : Program) (es : Slice Usize) {g : MeasureType → Result Bool}
    {P : MeasureType → Prop} (hg : ∀ m, g m ⦃ b => b = true ↔ P m ⦄) (f : Usize → Result Bool)
    (hf : ∀ i, f i = do
      let e ← Slice.index_usize es i
      let o ← checking.operand_measure p e
      match o with
      | none => ok false
      | some m => g m)
    (body : Bool → Usize → Result (ControlFlow (Bool × Usize) Bool))
    (hbody : ∀ all i, body all i =
      if i < Slice.len es then
        if all = true then do
          let all1 ← f i
          let i1 ← i + 1#usize
          ok (cont (all1, i1))
        else ok (done all)
      else ok (done all)) :
    loop (fun x => match x with | (all, i) => body all i) (true, 0#usize)
      ⦃ r => r = true ↔ ∀ e ∈ es.val, HasMeasure p e P ⦄ :=
  each_spec es (fun e => do
    let o ← checking.operand_measure p e
    match o with
    | none => ok false
    | some m => g m) (fun e _ => operand_check_spec p e hg) f hf body hbody

theorem all_keep_spec (p : Program) (es : Slice Usize) (m : MeasureType) :
    checking.all_keep p es m ⦃ b => b = true ↔ ∀ e ∈ es.val, HasMeasure p e fun a =>
      UnitsFit a m ∧ (a.owned = .None ∨ OwnedFits a.owned m.owned) ∧ Meet p a m ⦄ := by
  unfold checking.all_keep checking.all_keep_loop
  exact forall_operands_spec p es (fun a => and_spec (units_fit_spec a m) fun _ =>
      and_spec (is_owned_as_spec a.owned m.owned) fun _ => measures_meet_spec p a m)
    (checking.keeps_at p es m) (fun _ => rfl) (checking.all_keep_loop.body p es m) fun _ _ => rfl

theorem all_units_kept_spec (p : Program) (es : Slice Usize) (m : MeasureType) :
    checking.all_units_kept p es m ⦃ b => b = true ↔ ∀ e ∈ es.val, HasMeasure p e fun a =>
      UnitsFit a m ⦄ := by
  unfold checking.all_units_kept checking.all_units_kept_loop
  exact forall_operands_spec p es (fun a => units_fit_spec a m)
    (checking.units_kept p es m) (fun _ => rfl)
    (checking.all_units_kept_loop.body p es m) fun _ _ => rfl

theorem is_kept_spec (p : Program) (e : Usize) (m : MeasureType) :
    checking.is_kept p e m ⦃ b => b = true ↔ HasMeasure p e fun a => MeasureFits a m ⦄ :=
  operand_check_spec p e fun a => measure_fits_spec a m

theorem is_of_family_spec (op : Operator) (n : Usize) :
    checking.is_of_family op n ⦃ b => b = true ↔ OfFamily op n.val ⦄ := by
  have h1 : n = 1#usize ↔ n.val = 1 := by scalar_tac
  have h2 : n = 2#usize ↔ n.val = 2 := by scalar_tac
  unfold checking.is_of_family OfFamily checking.is_additive checking.is_rounding
  simp only [h1, h2]
  cases op <;> simp <;> split_ifs <;> simp_all

theorem is_additive_spec (op : Operator) :
    checking.is_additive op ⦃ b => b = true ↔ op ∈ [Operator.Add, .Subtract] ⦄ := by
  unfold checking.is_additive
  cases op <;> simp

theorem is_numeric_operand_spec (p : Program) (e : Usize) :
    checking.is_numeric_operand p e ⦃ b => b = true ↔ NumericTerm p e ⦄ :=
  or_spec (has_kind_spec p e _) fun _ => has_kind_spec p e _

theorem scales_kept_spec (p : Program) (op : Operator) (es : Slice Usize) (j : Usize)
    (hj : j.val < 2) : checking.scales_kept p op es j ⦃ r => r = true ↔ ∃ a b, es.val = [a, b] ∧
      ((j.val = 0 ∧ op ∈ [Operator.Multiply, .Divide] ∧ NumericTerm p b) ∨
        (j.val = 1 ∧ op = .Multiply ∧ NumericTerm p a)) ⦄ := by
  refine pair_spec es fun a b ha => ?_
  have hcase : j = 0#usize ∨ j = 1#usize := by scalar_tac
  cases op with
  | Multiply =>
    simp only
    rcases hcase with rfl | rfl
    · step as ⟨i, hi⟩
      obtain rfl : i = 1#usize := by scalar_tac
      rw [index_second ha, bind_ok]
      refine spec_mono (is_numeric_operand_spec p b) fun r hr => ?_
      rw [hr]
      simp
    · step as ⟨i, hi⟩
      obtain rfl : i = 0#usize := by scalar_tac
      rw [index_first ha, bind_ok]
      refine spec_mono (is_numeric_operand_spec p a) fun r hr => ?_
      rw [hr]
      simp
  | Divide =>
    rcases hcase with rfl | rfl
    · simp only [ite_true]
      rw [index_second ha, bind_ok]
      refine spec_mono (is_numeric_operand_spec p b) fun r hr => ?_
      rw [hr]
      simp
    · simp
  | _ => simp

/-- 6.3, `keep`. -/
theorem keep_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (j : Usize)
    (m : MeasureType) :
    checking.keep_typed p op es j m ⦃ b => b = true ↔ KeepTyped p op es.val j m ⦄ := by
  unfold checking.keep_typed KeepTyped
  step with is_several_spec as ⟨s, hs⟩
  by_cases h : s = true
  · simp [h, hs.mp h]
  · have hn : m.owned ≠ .Several := fun hn => h (hs.mpr hn)
    simp only [h, hn, ne_eq, not_false_eq_true, true_and, Bool.false_eq_true, ite_false]
    by_cases hc : j < Slice.len es
    · have hi : j.val < es.val.length := by scalar_tac
      have hg := List.getElem?_eq_getElem hi
      simp only [hc, ite_true]
      step as ⟨e, he⟩
      rw [← he] at hg
      simp only [hg, Option.some.injEq, exists_eq_left']
      refine and_spec (is_kept_spec p e m) fun _ => ?_
      have hk : (if j < 2#usize then checking.scales_kept p op es j else ok false) ⦃ r =>
          r = true ↔ ∃ a b, es.val = [a, b] ∧ ((j.val = 0 ∧ op ∈ [Operator.Multiply, .Divide] ∧ NumericTerm p b) ∨
            (j.val = 1 ∧ op = .Multiply ∧ NumericTerm p a)) ⦄ := by
        split_ifs with h2
        · exact scales_kept_spec p op es j (by scalar_tac)
        · have h0 : j.val ≠ 0 := by scalar_tac
          have h1 : j.val ≠ 1 := by scalar_tac
          simp [h0, h1]
      have hl : (Slice.len es).val = es.val.length := by scalar_tac
      step with is_of_family_spec as ⟨f, hf⟩
      rw [hl] at hf
      by_cases hff : f = true
      · simp only [hff, hf.mp hff, true_and, ite_true]
        have ha := or_spec (all_keep_spec p es m) fun _ => hk
        by_cases h0 : j = 0#usize
        · simp only [h0, ite_true] at ha ⊢
          simpa using ha
        · have h0' : j.val ≠ 0 := by scalar_tac
          simp only [h0, h0', false_or, ite_false]
          step with is_additive_spec as ⟨c, hc⟩
          by_cases hcc : c = true
          · simp only [hcc, hc.mp hcc, true_and, ite_true]
            simpa only [h0', false_and, false_or] using ha
          · simp only [hcc, hc.not.mp hcc, false_and, false_or, Bool.false_eq_true, ite_false]
            simpa only [h0', false_and, false_or] using hk
      · have hnf : ¬ OfFamily op es.val.length := fun hnf => hff (hf.mpr hnf)
        simp only [hff, hnf, false_and, false_or, Bool.false_eq_true, ite_false]
        exact hk
    · have hi : es.val.length ≤ j.val := by scalar_tac
      simp [hc, List.getElem?_eq_none hi]

/-- 6.3, `loose` and `fresh`. -/
theorem fresh_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (owner : Option Usize)
    (m : MeasureType) :
    checking.fresh_typed p op es owner m ⦃ b => b = true ↔ FreshTyped p op es.val owner m ⦄ := by
  have hk : (do
      let b ← checking.is_scaling op
      if b = true then
        if Slice.len es = 2#usize then do
          let i1 ← Slice.index_usize es 0#usize
          let i2 ← Slice.index_usize es 1#usize
          let b3 ← checking.scales_to_number p op i1 i2
          if b3 = true then checking.is_origin p owner m.owned else ok false
        else ok false
      else ok false) ⦃ b => b = true ↔
        Scaling op ∧ ScalesToNumber p op es.val ∧ OriginOf p owner m.owned ⦄ := by
    refine and_spec (is_scaling_spec op) fun _ => ?_
    refine spec_mono (pair_spec es (P := fun a b => (∃ k l, HasBase p a k ∧ HasBase p b l ∧
      Row op [k, l] .Number) ∧ OriginOf p owner m.owned) fun a b ha => ?_) fun r hr => ?_
    · rw [index_first ha, bind_ok, index_second ha, bind_ok]
      exact and_spec (scales_to_number_spec p op a b) fun _ => is_origin_spec p owner m.owned
    · rw [hr, scalesToNumber_iff]
      constructor
      · rintro ⟨a, b, he, h, ho⟩; exact ⟨⟨a, b, he, h⟩, ho⟩
      · rintro ⟨⟨a, b, he, h⟩, ho⟩; exact ⟨a, b, he, h, ho⟩
  unfold checking.fresh_typed FreshTyped
  simp only [isNone_iff]
  have hl : (Slice.len es).val = es.val.length := by scalar_tac
  step with is_several_spec as ⟨s, hs⟩
  by_cases h : s = true
  · simp only [h, hs.mp h, true_and, ite_true]
    by_cases ho : owner = none
    · simp only [ho, true_and, ite_true] at hk ⊢
      step with is_of_family_spec as ⟨f, hf⟩
      rw [hl] at hf
      by_cases hff : f = true
      · simp only [hff, hf.mp hff, true_and, ite_true]
        exact or_spec (all_units_kept_spec p es m) fun _ => hs.mp h ▸ hk
      · have hnf : ¬ OfFamily op es.val.length := fun hnf => hff (hf.mpr hnf)
        simp only [hff, hnf, false_and, false_or, Bool.false_eq_true, ite_false]
        exact hs.mp h ▸ hk
    · simp only [ho, false_and, false_or, ite_false]
      exact hs.mp h ▸ hk
  · have hn : m.owned ≠ .Several := fun hn => h (hs.mpr hn)
    simp only [h, hn, false_and, false_or, Bool.false_eq_true, ite_false]
    exact hk

theorem is_date_range_spec (p : Program) (e : Usize) :
    checking.is_date_range p e ⦃ b => b = true ↔ HasRange p e fun x => x = .Date ⦄ := by
  refine spec_mono (at_spec p.terms e fun node _ => has_ends_spec node.ty .Date) fun b hb => ?_
  rw [hb, HasRange]
  simp only [endKind_date]
  constructor
  · rintro ⟨node, hn, x, h⟩; exact ⟨node, x, hn, h⟩
  · rintro ⟨node, x, hn, h⟩; exact ⟨node, hn, x, h⟩

/-- 6.3: a span, as a measure of a family of the kind. -/
theorem span_typed_spec (p : Program) (es : Slice Usize) (owner : Option Usize)
    (kind : FamilyKind) (m : MeasureType) : checking.span_typed p es owner kind m
      ⦃ b => b = true ↔ SpanTyped p es.val owner kind m ⦄ := by
  refine spec_mono (lone_spec es (P := fun e => HasRange p e (fun x => x = .Date) ∧
    FamilyIs p m.family kind ∧ OriginOf p owner m.owned) fun a ha => ?_) fun r hr => ?_
  · rw [index_only ha, bind_ok]
    exact and_spec (is_date_range_spec p a) fun _ =>
      and_spec (is_family_kind_spec p m.family kind) fun _ => is_origin_spec p owner m.owned
  · rw [hr, SpanTyped]
    constructor
    · rintro ⟨e, he, h1, h2⟩; exact ⟨⟨e, he, h1⟩, h2⟩
    · rintro ⟨⟨e, he, h1⟩, h2⟩; exact ⟨e, he, h1, h2⟩

/-- 6.3: a fresh measure. -/
theorem made_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (owner : Option Usize)
    (m : MeasureType) :
    checking.made_typed p op es owner m ⦃ b => b = true ↔ MadeTyped p op es.val owner m ⦄ := by
  unfold checking.made_typed
  cases op with
  | SpanDuration => exact span_typed_spec p es owner .Duration m
  | SpanCalendar => exact span_typed_spec p es owner .Calendar m
  | _ => exact fresh_typed_spec p _ es owner m

/-- 6.3: a primitive whose result is a measure. -/
theorem sized_typed_spec (p : Program) (op : Operator) (es : Slice Usize) (sizing : Sizing)
    (T : Ty) :
    checking.sized_typed p op es sizing T ⦃ b => b = true ↔ SizedTyped p op es.val sizing T ⦄ := by
  refine measure_check_spec T fun m => ?_
  unfold checking.sizing_typed
  cases sizing with
  | Keep j => exact keep_typed_spec p op es j m
  | Fresh family owner => exact guard_spec fun _ => made_typed_spec p op es owner m

/-! ## Lists and list operators (6.3) -/

/-- 6.3: a list literal. -/
theorem list_typed_spec (p : Program) (es : Slice Usize) (T : Ty) :
    checking.list_typed p es T ⦃ b => b = true ↔ T.list ≠ none ∧ es.val.length ≤ lengthOf T ∧
      ∀ e ∈ es.val, ∃ n, p.terms.val[e.val]? = some n ∧ ItemFits n.ty T ⦄ := by
  have h : checking.items_typed p es T ⦃ b => b = true ↔
      ∀ e ∈ es.val, ∃ n, p.terms.val[e.val]? = some n ∧ ItemFits n.ty T ⦄ := by
    unfold checking.items_typed checking.items_typed_loop
    exact each_spec es _ (fun e _ => at_spec p.terms e fun n _ => is_item_of_spec n.ty T)
      (checking.item_typed p es T) (fun _ => rfl)
      (checking.items_typed_loop.body p es T) fun _ _ => rfl
  refine spec_mono (and_spec (fits_in_spec (Slice.len es) T) fun _ => h) fun b hb => ?_
  rw [hb]
  simp [and_assoc]

theorem variables_typed_spec (outer inner : Slice Variable) :
    checking.variables_typed outer inner ⦃ b => b = true ↔
      Alike (fun v w => Specification.Subtype v.declared w.declared) outer.val inner.val ⦄ := by
  unfold checking.variables_typed checking.variables_typed_loop
  exact alike_spec outer inner (fun v w => types.fits v.declared w.declared)
    (fun v w => type_fits_spec v.declared w.declared)
    (checking.variable_typed outer inner) (fun _ => rfl)
    (checking.variables_typed_loop.body outer inner) fun _ _ => rfl

theorem last_typed_spec (T : Ty) (inner : Slice Variable) :
    checking.last_typed T inner ⦃ b => b = true ↔ ∃ w, inner.val.getLast? = some w ∧
      ElementFits T w.declared ⦄ :=
  last_spec inner (fun w => types.element_fits T w.declared) fun w =>
    element_fits_spec T w.declared

theorem body_typed_spec (p : Program) (T : Ty) (outer scope : Usize) :
    checking.body_typed p T outer scope ⦃ b => b = true ↔
      outer.val < p.variables.val.length ∧ scope.val < p.variables.val.length ∧
      Alike (fun v w => Specification.Subtype v.declared w.declared) (variablesOf p outer)
        (variablesOf p scope) ∧
      ∃ w, (variablesOf p scope).getLast? = some w ∧ ElementFits T w.declared ⦄ :=
  body_check_spec p outer scope variables_typed_spec (last_typed_spec T)

theorem amount_kind_eq (a : Amount) : checking.amount_kind a = ok (amountKind a) := by
  cases a <;> rfl

theorem has_order_spec (p : Program) (e : Usize) : checking.has_order p e
    ⦃ b => b = true ↔ (∃ k, Ordered k ∧ HasKind p e k) ∨ HasMeasure p e fun _ => True ⦄ := by
  have hm : checking.operand_measure p e
      ⦃ o => o ≠ none ↔ HasMeasure p e fun _ => True ⦄ := by
    unfold checking.operand_measure HasMeasure
    simp only
    split_ifs with h
    · have hi : e.val < p.terms.val.length := by scalar_tac
      have hg := List.getElem?_eq_getElem hi
      rw [index_eq hg, bind_ok, hg]
      step with measure_of_spec as ⟨o, ho⟩
      simp [← ho, Option.ne_none_iff_exists']
    · have hi : p.terms.val.length ≤ e.val := by scalar_tac
      simp [List.getElem?_eq_none hi]
  unfold checking.has_order
  step with operand_kind_spec p e as ⟨k, hk⟩
  refine spec_mono (or_spec (is_ordered_kind_spec k)
    (Q := HasMeasure p e fun _ => True) fun _ => ?_) fun b hb => ?_
  · step with hm as ⟨o, ho⟩
    rw [← ho]
    cases o <;> simp
  · rw [hb]
    simp only [hk, hasKind_iff, and_comm]

theorem amount_typed_spec (p : Program) (amount : Amount) (body : Usize) (T : Ty) :
    checking.amount_typed p amount body T ⦃ b => b = true ↔
      kindOfType T = some (amountKind amount) ∧ HasKind p body (amountKind amount) ⦄ := by
  unfold checking.amount_typed
  rw [amount_kind_eq, bind_ok]
  exact and_spec (is_spec T _) fun _ => has_kind_spec p body _

/-- 6.3: a sum. -/
theorem sum_typed_spec (p : Program) (total : Total) (body : Usize) (T : Ty) :
    checking.sum_typed p total body T ⦃ b => b = true ↔
      match total with
      | .Amount kind => kindOfType T = some (amountKind kind) ∧ HasKind p body (amountKind kind)
      | .Loose family => ∃ m, IsMeasure T m ∧ m.family = family ∧
          ((m.owned = .Several ∧ HasMeasure p body fun a => UnitsFit a m) ∨
            (m.owned = .None ∧ HasMeasure p body fun a => MeasureFits a m))
      | .Owned family o => ∃ m, IsMeasure T m ∧ m.family = family ∧
          OriginOf p (some o) m.owned ∧ HasMeasure p body fun a => MeasureFits a m ⦄ := by
  unfold checking.sum_typed checking.total_typed
  cases total with
  | Amount kind => exact amount_typed_spec p kind body T
  | Loose family =>
    refine measure_check_spec T fun m => guard_spec (c := m.family = family) fun _ => ?_
    have hn : (do
        let b ← types.is_unowned m.owned
        if b = true then checking.is_kept p body m else ok false) ⦃ b => b = true ↔
          m.owned = .None ∧ HasMeasure p body fun a => MeasureFits a m ⦄ :=
      and_spec (is_unowned_spec m.owned) fun _ => is_kept_spec p body m
    simp only [lift, bind_ok]
    step with is_several_spec as ⟨s, hs⟩
    rw [← hs]
    cases s with
    | false => simpa using hn
    | true =>
      simp only [ite_true, true_and]
      refine or_spec ?_ fun _ => hn
      unfold checking.units_kept
      step as ⟨e, he⟩
      obtain rfl : e = body := by simpa using he
      exact operand_check_spec p e fun a => units_fit_spec a m
  | Owned family o =>
    exact measure_check_spec T fun m => guard_spec (c := m.family = family) fun _ =>
      and_spec (is_origin_of_spec p o m.owned) fun _ => is_kept_spec p body m

/-- 6.3: `index`. -/
theorem index_typed_spec {p : Program} {body : Usize} {n : Node}
    (hn : p.terms.val[body.val]? = some n) (length : Usize) (T : Ty) :
    checking.index_typed length n.ty T ⦃ r => r = true ↔ ∃ x, IsIndex T x ∧
      length.val ≤ x.length.val ∧ HasEntry p body fun y => KeyFits y x ⦄ := by
  unfold checking.index_typed
  have hback : ∀ {x P}, HasEntry p body P → IsIndex n.ty x → x.length.val ≤ 1 ∧ P x := by
    rintro x P ⟨m, y, hm, hy, h1, h2⟩ hx
    rw [hn] at hm
    obtain rfl := Option.some.inj hm
    obtain rfl : y = x := by
      have := hy.2.symm.trans hx.2
      exact Base.Index.inj this
    exact ⟨h1, h2⟩
  have hof : ∀ {T : Ty} {x y : IndexType}, IsIndex T x → IsIndex T y → x = y :=
    fun hx hy => Base.Index.inj (hx.2.symm.trans hy.2)
  refine spec_mono (and_spec (Q := ∃ x, IsIndex T x ∧ length.val ≤ x.length.val ∧
    ∀ y, IsIndex n.ty y → KeyFits y x) (is_entry_spec n.ty) ?_) fun r hr => ?_
  · rintro ⟨y, hy, -⟩
    have hi := index_of_spec T
    step with hi as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro x hx
      exact absurd ((ho x).mpr hx) (by simp)
    | some x =>
      have hx : IsIndex T x := (ho x).mp rfl
      have h1 : length ≤ x.length ↔ length.val ≤ x.length.val := by scalar_tac
      have h2 : checking.entry_fits n.ty x ⦃ r => r = true ↔ KeyFits y x ⦄ := by
        unfold checking.entry_fits
        have hi := index_of_spec n.ty
        step with hi as ⟨o', ho'⟩
        have : o' = some y := (ho' y).mpr hy
        subst this
        exact key_fits_spec y x
      simp only
      split_ifs with hl
      · refine spec_mono h2 fun r hr => ?_
        rw [hr]
        constructor
        · intro hk
          refine ⟨x, hx, h1.mp hl, fun z hz => ?_⟩
          rw [hof hz hy]
          exact hk
        · rintro ⟨z, hz, -, hk⟩
          rw [hof hx hz]
          exact hk y hy
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨z, hz, hle, -⟩
        rw [← hof hx hz] at hle
        exact hl (h1.mpr hle)
  · rw [hr]
    constructor
    · rintro ⟨⟨y, hy, h1⟩, x, hx, hle, hk⟩
      exact ⟨x, hx, hle, n, y, hn, hy, h1, hk y hy⟩
    · rintro ⟨x, hx, hle, m, y, hm, hy, h1, hk⟩
      rw [hn] at hm
      obtain rfl := Option.some.inj hm
      exact ⟨⟨y, hy, h1⟩, x, hx, hle, fun z hz => hof hy hz ▸ hk⟩

/-- 6.3: a list operator, for its list and its body. -/
theorem operator_typed_spec {p : Program} (op : ListOperator) (list : Ty) {body : Usize}
    (T : Ty) (hb : body.val < p.terms.val.length) :
    checking.operator_typed p op list body T
      ⦃ b => b = true ↔ OperatorTyped p op list body T ⦄ := by
  unfold checking.operator_typed OperatorTyped
  cases op with
  | Map =>
    have hg := List.getElem?_eq_getElem hb
    simp only
    rw [index_eq hg, bind_ok, hg]
    step with length_spec as ⟨n, hn⟩
    refine spec_mono (listed_fits_spec _ n T) fun b hb => ?_
    rw [hb, hn]
    simp
  | Filter => exact and_spec (type_fits_spec _ _) fun _ => has_kind_spec p body _
  | «Sort» descending => exact and_spec (type_fits_spec _ _) fun _ => has_order_spec p body
  | Find y => exact and_spec (has_type_spec p y T) fun _ => has_kind_spec p body _
  | Junction β => exact and_spec (is_spec T _) fun _ => has_kind_spec p body _
  | Sum total =>
    refine spec_mono (sum_typed_spec p total body T) fun b hb => ?_
    rw [hb]
    cases total <;> exact Iff.rfl
  | Product amount => exact amount_typed_spec p amount body T
  | Unique =>
    refine and_spec (is_spec T _) fun _ => ?_
    have hg := List.getElem?_eq_getElem hb
    rw [index_eq hg, bind_ok]
    refine spec_mono (is_entry_spec _) fun r hr => ?_
    rw [hr]
    constructor
    · rintro ⟨x, hx, h1⟩
      exact ⟨_, x, hg, hx, h1, trivial⟩
    · rintro ⟨n, x, hn, hx, h1, -⟩
      rw [hg] at hn
      obtain rfl := Option.some.inj hn
      exact ⟨x, hx, h1⟩
  | Index =>
    have hg := List.getElem?_eq_getElem hb
    simp only
    step with length_spec as ⟨n, hn⟩
    rw [index_usize_eq hg, bind_ok, ← hn]
    exact index_typed_spec hg n T

theorem OperatorTyped.body {p : Program} {op : ListOperator} {list : Ty} {body : Usize} {T : Ty}
    (h : OperatorTyped p op list body T) : body.val < p.terms.val.length := by
  have hk : ∀ {k}, HasKind p body k → body.val < p.terms.val.length := by
    rintro k ⟨node, hn, -⟩
    exact (List.getElem?_eq_some_iff.mp hn).1
  have hm : ∀ {P}, HasMeasure p body P → body.val < p.terms.val.length := by
    rintro P ⟨node, m, hn, -⟩
    exact (List.getElem?_eq_some_iff.mp hn).1
  cases op with
  | Map =>
    obtain ⟨node, hn, -⟩ := h
    exact (List.getElem?_eq_some_iff.mp hn).1
  | «Sort» descending =>
    obtain ⟨-, ⟨k, -, h⟩ | h⟩ := h
    · exact hk h
    · exact hm h
  | Sum total =>
    cases total with
    | Amount kind => exact hk h.2
    | Loose family =>
      obtain ⟨m, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ := h
      · exact hm h
      · exact hm h
    | Owned family o =>
      obtain ⟨m, -, -, -, h⟩ := h
      exact hm h
  | Unique =>
    obtain ⟨-, n, x, hn, -⟩ := h
    exact (List.getElem?_eq_some_iff.mp hn).1
  | Index =>
    obtain ⟨-, -, -, n, x, hn, -⟩ := h
    exact (List.getElem?_eq_some_iff.mp hn).1
  | _ => exact hk h.2

/-- 6.3: a list operator. -/
theorem each_typed_spec {p : Program} {e : Usize} {node : Node} {each : Each}
    (ht : node.term = .Each each) : checking.each_typed p node each
      ⦃ b => Scoped p e node → (b = true ↔ EachTyped p node each) ⦄ := by
  have hm : checking.each_typed p node each ⦃ b => b = true ↔
      each.list.val < p.terms.val.length ∧ each.body.val < p.terms.val.length ∧
      ∃ list, p.terms.val[each.list.val]? = some list ∧ list.ty.list ≠ none ∧
        (node.scope.val < p.variables.val.length ∧ each.scope.val < p.variables.val.length ∧
          Alike (fun v w => Specification.Subtype v.declared w.declared) (variablesOf p node.scope)
            (variablesOf p each.scope) ∧
          ∃ w, (variablesOf p each.scope).getLast? = some w ∧
            ElementFits list.ty w.declared) ∧
        OperatorTyped p each.operator list.ty each.body node.ty ⦄ := by
    unfold checking.each_typed
    simp only [isSome_iff]
    refine spec_mono (guard_spec fun h1 => guard_spec (Q := ∃ list,
        p.terms.val[each.list.val]? = some list ∧ list.ty.list ≠ none ∧
        (node.scope.val < p.variables.val.length ∧ each.scope.val < p.variables.val.length ∧
          Alike (fun v w => Specification.Subtype v.declared w.declared) (variablesOf p node.scope)
            (variablesOf p each.scope) ∧
          ∃ w, (variablesOf p each.scope).getLast? = some w ∧
            ElementFits list.ty w.declared) ∧
        OperatorTyped p each.operator list.ty each.body node.ty) fun h2 => ?_) fun b hb => ?_
    · have hg := List.getElem?_eq_getElem (show each.list.val < p.terms.val.length by scalar_tac)
      rw [index_eq hg, bind_ok, hg]
      refine spec_mono (guard_spec fun _ => and_spec (body_typed_spec p _ node.scope each.scope)
        fun _ => operator_typed_spec each.operator _ node.ty (by scalar_tac)) fun b hb => ?_
      rw [hb]
      simp
    · rw [hb]
      simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val]
  refine spec_mono hm fun b hb hs => ?_
  obtain ⟨ho, hl⟩ := Scoped.each hs ht
  rw [hb, EachTyped]
  simp only [body_iff ho hl]
  constructor
  · rintro ⟨-, -, list, h1, h2, ⟨h3, h4⟩, h5⟩; exact ⟨list, h1, h2, h3, h4, h5⟩
  · rintro ⟨list, h1, h2, h3, h4, h5⟩
    exact ⟨(List.getElem?_eq_some_iff.mp h1).1, OperatorTyped.body h5, list, h1, h2, ⟨h3, h4⟩, h5⟩

theorem operands_boolean_spec (p : Program) (es : Slice Usize) :
    checking.operands_boolean p es ⦃ b => b = true ↔ ∀ e ∈ es.val, HasKind p e .Boolean ⦄ := by
  unfold checking.operands_boolean checking.operands_boolean_loop
  exact each_spec es _ (fun e _ => has_kind_spec p e .Boolean)
    (checking.operand_boolean p es) (fun _ => rfl)
    (checking.operands_boolean_loop.body p es) fun _ _ => rfl

theorem branches_typed_spec (p : Program) (bs : Slice Branch) (T : Ty) :
    checking.branches_typed p bs T ⦃ b => b = true ↔ ∀ a ∈ bs.val,
      HasKind p a.condition .Boolean ∧ HasType p a.body T ⦄ := by
  unfold checking.branches_typed checking.branches_typed_loop
  exact each_spec bs _
    (fun a _ => and_spec (has_kind_spec p a.condition .Boolean) fun _ => has_type_spec p a.body T)
    (checking.branch_typed p bs T) (fun _ => rfl)
    (checking.branches_typed_loop.body p bs T) fun _ _ => rfl

/-- 6.3, for what a term whose names are in scope is. -/
theorem term_typed_spec {p : Program} (hp : Sized p) (e : Usize) (node : Node) :
    checking.term_typed p node ⦃ b => Scoped p e node → (b = true ↔ Typed p node) ⦄ := by
  have always {P : Prop} {x : Result Bool} (h : x ⦃ b => b = true ↔ P ⦄) :
      x ⦃ b => Scoped p e node → (b = true ↔ P) ⦄ := spec_mono h fun _ hb _ => hb
  unfold checking.term_typed Typed
  cases ht : node.term with
  | Boolean b => exact always (is_spec _ _)
  | Number r => exact always (and_spec (is_spec _ _) fun _ => is_exact_spec r)
  | Ratio r => exact always (and_spec (is_spec _ _) fun _ => is_exact_spec r)
  | Parameter x =>
    unfold checking.own_typed
    have h := own_check_spec p node.scope x fun a => type_fits_spec a.declared node.ty
    exact always h
  | Given x =>
    unfold checking.own_typed
    have h := own_check_spec p node.scope x fun a => type_fits_spec a.declared node.ty
    exact always h
  | Read l =>
    unfold checking.read_typed
    have h := read_check_spec hp node.scope l
      (f := fun d => do
        let t ← checking.field_type d l
        types.fits t node.ty)
      (P := fun f => Specification.Subtype f.2.1 node.ty) fun d g hg => by
        step with field_type_spec hg as ⟨t, ht⟩
        rw [← ht]
        exact type_fits_spec t node.ty
    exact always h
  | Binder k =>
    unfold checking.binder_typed
    have h := variable_check_spec p node.scope k fun v => type_fits_spec v.declared node.ty
    exact always h
  | Implicit g =>
    exact always (at_spec p.implicits g fun i _ => type_fits_spec i.declared node.ty)
  | Project a label ds =>
    have h1 := operand_is_instance_spec p a ds
    have h2 := fields_typed_spec hp a (alloc.vec.Vec.deref ds) label node.ty
    rw [deref_val] at h2
    exact always (and_spec h1 fun _ => h2)
  | Apply a => exact always (apply_typed_spec p a node.ty)
  | Text t =>
    have h := is_text_spec (alloc.vec.Vec.deref t)
    rw [deref_val] at h
    exact always (and_spec (is_spec _ _) fun _ => h)
  | Date d => exact always (and_spec (is_spec _ _) fun _ => Calendar.is_valid_date_spec d.date)
  | Time t => exact always (and_spec (is_spec _ _) fun _ => Calendar.is_valid_time_spec t.time)
  | Instant => exact always (is_spec _ _)
  | Primitive op es =>
    have h := primitive_typed_spec p op (alloc.vec.Vec.deref es) node.ty
    rw [deref_val] at h
    exact always h
  | Junction β es =>
    have h := operands_boolean_spec p (alloc.vec.Vec.deref es)
    rw [deref_val] at h
    exact always (and_spec (is_spec _ _) fun _ => h)
  | Choose d bs =>
    have h := branches_typed_spec p (alloc.vec.Vec.deref bs) node.ty
    rw [deref_val] at h
    exact always (and_spec (has_type_spec p d node.ty) fun _ => h)
  | Veto k m => simp
  | Probe a => exact always (and_spec (is_spec _ _) fun _ => by simp)
  | List es =>
    have h := list_typed_spec p (alloc.vec.Vec.deref es) node.ty
    rw [deref_val] at h
    exact always h
  | Each each => exact each_typed_spec ht
  | End last list =>
    exact always (at_spec p.terms list fun n _ => element_fits_spec n.ty node.ty)
  | Own =>
    refine always ?_
    simp only
    unfold checking.own_instance_typed
    step as ⟨o, ho⟩
    rw [← ho]
    cases o with
    | none => simp
    | some d =>
      refine spec_mono (has_instance_spec node.ty d) fun b hb => ?_
      rw [hb]
      simp
  | Quantity q => exact always (quantity_typed_spec p q node.ty)
  | Magnitude m => exact always (magnitude_typed_spec p m node.ty)
  | Sized op es sizing =>
    have h := sized_typed_spec p op (alloc.vec.Vec.deref es) sizing node.ty
    rw [deref_val] at h
    exact always h

/-- 6.3, for one term whose names are in scope. -/
@[step]
theorem is_typed_spec {p : Program} (hp : Sized p) {e : Usize} {node : Node}
    (he : p.terms.val[e.val]? = some node) :
    checking.is_typed p e ⦃ b => Scoped p e node →
      (b = true ↔ WellFormedType p node.scope node.ty ∧ Typed p node) ⦄ := by
  unfold checking.is_typed
  rw [index_eq he, bind_ok]
  obtain ⟨w, hw, hwithin⟩ := spec_imp_exists (type_within_spec hp node.scope)
  rw [hw, bind_ok]
  step with is_well_formed_spec hwithin node.ty as ⟨b, hb⟩
  split_ifs with h
  · refine spec_mono (term_typed_spec hp e node) fun c hc hs => ?_
    rw [hc hs]
    simp [hb.mp h]
  · have : ¬ WellFormedType p node.scope node.ty := fun hf => h (hb.mpr hf)
    simp [this]

end Lemma.Proofs
