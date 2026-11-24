import Proofs.Loops
import Proofs.Orders

/-! Lists (`core/src/lists.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs Specification

/-- A loop that makes something step by step: what is true of it after each number of steps. -/
theorem build_loop_spec {α : Type} (n : Usize) (f : α → Usize → Result α) (inv : Nat → α → Prop)
    (first : α) (h0 : inv 0 first)
    (hf : ∀ a (i : Usize), i.val < n.val → inv i.val a → f a i ⦃ r => inv (i.val + 1) r ⦄)
    (body : α → Usize → Result (ControlFlow (α × Usize) α))
    (hbody : ∀ a i, body a i =
      if i < n then do
        let a1 ← f a i
        let i1 ← i + 1#usize
        ok (cont (a1, i1))
      else ok (done a)) :
    loop (fun x => match x with | (a, i) => body a i) (first, 0#usize)
      ⦃ r => inv n.val r ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : α × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ inv q.2.val q.1)
  · rintro ⟨a, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    rw [hbody]
    split_ifs with hc
    · have hi' : i.val < n.val := by scalar_tac
      have hfi := hf a i hi' h
      step with hfi as ⟨b, hb⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi'']
      exact hb
    · simp only [spec_ok]
      have : i.val = n.val := by scalar_tac
      rw [← this]; exact h
  · exact ⟨by simp, by simpa using h0⟩

theorem take_next {T : Type} {l : List T} {i : Nat} {x : T} (h : l[i]? = some x) :
    l.take (i + 1) = l.take i ++ [x] := by
  rw [List.take_add_one, h]
  rfl

/-! ## Copies -/

theorem with_element_spec (elements : alloc.vec.Vec Element) (e : Element)
    (h : elements.val.length < Usize.max) :
    lists.with_element elements e ⦃ r => r.val = elements.val ++ [e] ⦄ := by
  unfold lists.with_element
  step as ⟨r, hr⟩
  exact hr

theorem append_element_spec (elements : alloc.vec.Vec Element) (more : Slice Element) (i : Usize)
    (h : elements.val.length < Usize.max) (hi : i.val < more.val.length) :
    lists.append_element elements more i
      ⦃ r => ∃ e, more.val[i.val]? = some e ∧ r.val = elements.val ++ [e] ⦄ := by
  unfold lists.append_element
  step as ⟨e, he⟩
  step as ⟨e', he'⟩
  refine spec_mono (with_element_spec _ _ h) fun r hr => ?_
  refine ⟨e, ?_, by rw [hr, he']⟩
  rw [he]
  exact List.getElem?_eq_getElem _

theorem append_first_spec (elements : alloc.vec.Vec Element) (more : Slice Element)
    (count : Usize) (hc : count.val ≤ more.val.length)
    (h : elements.val.length + count.val ≤ Usize.max) :
    lists.append_first elements more count
      ⦃ r => r.val = elements.val ++ more.val.take count.val ⦄ := by
  unfold lists.append_first lists.append_first_loop
  refine build_loop_spec count (fun a i => lists.append_element a more i)
    (fun i a => a.val = elements.val ++ more.val.take i) elements (by simp) ?_ _ (fun _ _ => rfl)
  intro a i hi ha
  have hl : a.val.length < Usize.max := by
    rw [ha]
    simp only [List.length_append, List.length_take]
    omega
  refine spec_mono (append_element_spec a more i hl (by omega)) ?_
  rintro r ⟨e, he, hr⟩
  rw [hr, ha, take_next he, List.append_assoc]

theorem copied_spec (elements : Slice Element) :
    lists.copied elements ⦃ r => r.val = elements.val ⦄ := by
  unfold lists.copied
  refine spec_mono (append_first_spec _ _ _ (by simp) (by simp)) fun r hr => ?_
  rw [hr]
  simp

/-- `++`. -/
theorem append_spec (a b : Slice Element) (h : a.val.length + b.val.length ≤ Usize.max) :
    lists.append a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold lists.append
  have ha := append_first_spec (alloc.vec.Vec.new Element) a (Slice.len a) (by simp)
    (by simp)
  step with ha as ⟨v, hv⟩
  have hv' : v.val = a.val := by rw [hv]; simp
  refine spec_mono (append_first_spec v b _ (by simp) (by rw [hv']; simpa using h)) fun r hr => ?_
  rw [hr, hv']
  simp

/-! ## The first elements -/

theorem smaller_count_spec (a b : Usize) :
    lists.smaller a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold lists.smaller
  split_ifs with h <;> simp only [spec_ok] <;> scalar_tac

theorem least_spec (a : rationals.Rational) (b : Usize) (ha : Natural.Wf a.numerator)
    (hb : b.val < base) :
    lists.least a b ⦃ r => r.val = min (Natural.value a.numerator) b.val ⦄ := by
  unfold lists.least naturals.limb_count
  simp only [Std.bind_ok]
  split_ifs with h
  · have hl : 1 < a.numerator.limbs.val.length := by scalar_tac
    have hge := NoZero.le ha (by intro hx; rw [hx] at hl; simp at hl)
    have : base ^ 1 ≤ base ^ (a.numerator.limbs.val.length - 1) :=
      Nat.pow_le_pow_right (by rw [base_eq]; norm_num) (by omega)
    rw [pow_one] at this
    simp only [spec_ok, Natural.value]
    omega
  · have hl : a.numerator.limbs.val.length ≤ 1 := by scalar_tac
    unfold naturals.lowest_limb
    step as ⟨l, hl'⟩
    step as ⟨c, hc⟩
    refine spec_mono (smaller_count_spec c b) fun r hr => ?_
    have hcl : c.val = l.val := by
      rw [hc]
      exact U32.cast_Usize_val_eq l
    rw [hr, hcl, hl', Natural.value]
    congr 1
    cases hlimbs : a.numerator.limbs.val with
    | nil => simp [limbAt, hlimbs]
    | cons x t =>
      have ht : t = [] := by
        rw [hlimbs] at hl
        simpa using hl
      simp [limbAt, hlimbs, ht]

/-- `top`. -/
theorem top_spec (elements : Slice Element) (count : rationals.Rational) (hc : Exact count)
    (hl : elements.val.length ≤ 1048576) :
    lists.top elements count ⦃ o =>
      out o = Specification.top (elements.val.map Specification.element) (rational count) ∧
      ((∃ r : alloc.vec.Vec Element, o = .Value (.List r) ∧
          r.val = elements.val.take (rational count).num.toNat) ∨
        o = .Veto (.Computation .CountNotWhole)) ∧
      ∀ v, o = .Value v → ∃ r : alloc.vec.Vec Element, v = .List r ∧ r.val <+: elements.val ⦄ := by
  have ho := (exact_iff count).mp hc
  have hw := ho.wf
  rw [rational_eq]
  have hveto : (¬ ∃ n : ℕ, Rational.value count = n) →
      primitives.veto Message.CountNotWhole ⦃ o =>
        out o = Specification.top (elements.val.map Specification.element) (Rational.value count) ∧
        ((∃ r : alloc.vec.Vec Element, o = .Value (.List r) ∧
            r.val = elements.val.take (Rational.value count).num.toNat) ∨
          o = .Veto (.Computation .CountNotWhole)) ∧
        ∀ v, o = .Value v →
          ∃ r : alloc.vec.Vec Element, v = .List r ∧ r.val <+: elements.val ⦄ := by
    intro hn
    unfold primitives.veto
    rw [spec_ok]
    refine ⟨?_, Or.inr rfl, by simp⟩
    rw [Specification.top, ite_eq_right hn]
    rfl
  unfold lists.top
  step with is_negative_spec hw as ⟨b, hb⟩
  split_ifs with hneg
  · refine hveto ?_
    rintro ⟨n, hn⟩
    have h1 := hb.mp hneg
    rw [hn] at h1
    have h2 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    linarith
  · have hnn : 0 ≤ Rational.value count := not_lt.mp fun h => hneg (hb.mpr h)
    step with is_integer_spec hw as ⟨b1, hb1⟩
    split_ifs with hint
    · obtain ⟨z, hz⟩ := hb1.mp hint
      have hz0 : 0 ≤ z := by
        rw [hz] at hnn
        exact_mod_cast hnn
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
      have hnum : (Rational.value count).num.toNat = n := by rw [hz]; simp
      have hden : Natural.value count.denominator = 1 := hw.integer_iff.mpr ⟨_, hz⟩
      have hsign : count.negative = false := by
        by_contra hs
        exact hneg (hb.mpr (hw.neg_of (by simpa using hs)))
      have hval : Natural.value count.numerator = n := by
        have h1 := hz
        rw [Rational.value, hden, hsign, signed_false] at h1
        simp only [Nat.cast_one, div_one, Int.cast_natCast] at h1
        exact_mod_cast h1
      have hlen : (Slice.len elements).val < base := by
        rw [base_eq]
        simp only [Slice.len_val, Slice.length]
        omega
      step with least_spec count (Slice.len elements) hw.numerator hlen as ⟨i1, hi1⟩
      have hle : i1.val ≤ elements.val.length := by
        rw [hi1]
        simp
      have hfirst := append_first_spec (alloc.vec.Vec.new Element) elements i1 hle
        (by simp; scalar_tac)
      step with hfirst as ⟨v, hv⟩
      have hv' : v.val = elements.val.take n := by
        rw [hv, hi1, hval]
        simp only [Slice.len_val, Slice.length]
        rw [← List.take_take]
        simp
      refine ⟨?_, Or.inl ⟨v, rfl, by rw [hv', hnum]⟩, ?_⟩
      · rw [Specification.top, ite_eq_left ⟨n, by rw [hz]; simp⟩, hnum]
        simp only [out, val]
        rw [hv', List.map_take]
      · rintro w hw'
        refine ⟨v, (Outcome.Value.inj hw').symm, ?_⟩
        rw [hv']
        exact List.take_prefix _ _
    · refine hveto ?_
      rintro ⟨n, hn⟩
      exact hint (hb1.mpr ⟨n, by rw [hn]; simp⟩)

/-! ## The elements of a literal, a `map` and rows -/

theorem place_element_spec (elements : alloc.vec.Vec Element) (frame : Usize)
    (terms : Slice Usize) (i : Usize) (h : elements.val.length < Usize.max)
    (hi : i.val < terms.val.length) :
    lists.place_element elements frame terms i ⦃ r =>
      ∃ e, terms.val[i.val]? = some e ∧ r.val = elements.val ++ [.Place ⟨frame, e⟩] ⦄ := by
  unfold lists.place_element
  step as ⟨e, he⟩
  refine spec_mono (with_element_spec _ _ h) fun r hr => ⟨e, ?_, hr⟩
  rw [he]
  exact List.getElem?_eq_getElem _

/-- The elements of a list literal. -/
theorem literal_elements_spec (frame : Usize) (terms : Slice Usize) :
    lists.literal frame terms
      ⦃ r => r.val = terms.val.map fun e => Element.Place ⟨frame, e⟩ ⦄ := by
  unfold lists.literal lists.literal_loop
  have hmax : terms.val.length ≤ Usize.max := terms.property
  have hloop := build_loop_spec (Slice.len terms)
    (fun a i => lists.place_element a frame terms i)
    (fun i a => a.val = (terms.val.take i).map fun e => Element.Place ⟨frame, e⟩)
    (alloc.vec.Vec.new Element) (by simp) (by
      intro a i hi ha
      have hi' : i.val < terms.val.length := by simpa using hi
      have hl : a.val.length < Usize.max := by
        rw [ha]
        simp only [List.length_map, List.length_take]
        omega
      refine spec_mono (place_element_spec a frame terms i hl hi') ?_
      rintro r ⟨e, he, hr⟩
      rw [hr, ha, take_next he]
      simp) (fun a i => lists.literal_loop.body frame terms a i) (fun _ _ => rfl)
  refine spec_mono hloop fun r hr => ?_
  rw [hr]
  simp

/-- The elements of a `map`. -/
theorem mapped_spec (first count term : Usize) (h : first.val + count.val ≤ Usize.max) :
    lists.mapped first count term ⦃ r => r.val.length = count.val ∧
      ∀ j, j < count.val → ∃ k : Usize, k.val = first.val + j ∧
        r.val[j]? = some (.Place ⟨k, term⟩) ⦄ := by
  unfold lists.mapped lists.mapped_loop
  refine build_loop_spec count (fun a j => do
      let i ← first + j
      lists.with_element a (.Place ⟨i, term⟩))
    (fun n (a : alloc.vec.Vec Element) => a.val.length = n ∧ ∀ j, j < n →
      ∃ k : Usize, k.val = first.val + j ∧ a.val[j]? = some (.Place ⟨k, term⟩))
    _ (by simp) ?_ _ (fun a j => ?_)
  · rintro a i hi ⟨hl, ha⟩
    step as ⟨k, hk⟩
    refine spec_mono (with_element_spec _ _ (by scalar_tac)) fun r hr => ?_
    rw [hr]
    refine ⟨by simp [hl], fun j hj => ?_⟩
    rcases Nat.lt_or_ge j i.val with hj' | hj'
    · obtain ⟨k', hk', he⟩ := ha j hj'
      exact ⟨k', hk', by rw [List.getElem?_append_left (by omega), he]⟩
    · have : j = i.val := by omega
      subst this
      exact ⟨k, hk, by rw [← hl]; simp⟩
  · simp only [lists.mapped_loop.body, Std.bind_assoc]

/-- The elements for rows. -/
theorem row_elements_spec (first count : Usize) (h : first.val + 2 * count.val ≤ Usize.max) :
    lists.row_elements first count ⦃ r => r.val.length = count.val ∧
      ∀ j, j < count.val → ∃ k : Usize, k.val = first.val + 2 * j + 1 ∧
        r.val[j]? = some (.Ready (.Instance k)) ⦄ := by
  unfold lists.row_elements lists.row_elements_loop
  refine build_loop_spec count (fun a j => do
      let i ← 2#usize * j
      let i1 ← first + i
      let i2 ← i1 + 1#usize
      lists.with_element a (.Ready (.Instance i2)))
    (fun n (a : alloc.vec.Vec Element) => a.val.length = n ∧ ∀ j, j < n →
      ∃ k : Usize, k.val = first.val + 2 * j + 1 ∧ a.val[j]? = some (.Ready (.Instance k)))
    _ (by simp) ?_ _ (fun a j => ?_)
  · rintro a i hi ⟨hl, ha⟩
    step as ⟨k1, hk1⟩
    step as ⟨k2, hk2⟩
    step as ⟨k, hk⟩
    refine spec_mono (with_element_spec _ _ (by scalar_tac)) fun r hr => ?_
    rw [hr]
    refine ⟨by simp [hl], fun j hj => ?_⟩
    rcases Nat.lt_or_ge j i.val with hj' | hj'
    · obtain ⟨k', hk', he⟩ := ha j hj'
      exact ⟨k', hk', by rw [List.getElem?_append_left (by omega), he]⟩
    · have : j = i.val := by omega
      subst this
      exact ⟨k, by omega, by rw [← hl]; simp⟩
  · simp only [lists.row_elements_loop.body, Std.bind_assoc]

/-! ## Values -/

/-- The values of outcomes that are all values. -/
theorem listOut_values (vs : List Val) :
    listOut (vs.map Out.value) = .value (.list (vs.map Thunk.ready)) := by
  have h1 : ∀ l : List Val, l.findSome? (fun _ => (none : Option Why)) = none := by simp
  simp [listOut, List.findSome?_map, List.filterMap_map, Function.comp_def, h1]

/-! ## `filter` -/

theorem is_true_spec (v : Value) :
    lists.is_true v ⦃ b => b = true ↔ val v = .boolean true ⦄ := by
  unfold lists.is_true
  cases v with
  | Item i => cases i <;> simp [val, item, measureVal]
  | List es => simp [val]

open Classical in
theorem keepElements_concat (es : List Thunk) (conditions : List Val) (c : Val) {e : Thunk}
    (h : es[conditions.length]? = some e) :
    keepElements es (conditions ++ [c]) =
      keepElements es conditions ++ if c = .boolean true then [e] else [] := by
  have hlen : conditions.length < es.length := (List.getElem?_eq_some_iff.mp h).1
  have hsplit : es = es.take conditions.length ++ es.drop conditions.length :=
    (List.take_append_drop _ _).symm
  have hdrop : es.drop conditions.length = e :: es.drop (conditions.length + 1) := by
    rw [List.drop_eq_getElem_cons hlen]
    congr 1
    rw [List.getElem?_eq_getElem hlen] at h
    exact Option.some.inj h
  unfold keepElements
  have hzip : (conditions ++ [c]).zip es = conditions.zip es ++ [(c, e)] := by
    conv_lhs => rw [hsplit, List.zip_append (by simp; omega), hdrop]
    simp only [List.zip_cons_cons, List.zip_nil_left]
    congr 1
    conv_rhs => rw [hsplit, ← List.append_nil conditions, List.zip_append (by simp; omega)]
    simp
  rw [hzip, List.filter_append, List.map_append]
  congr 1
  by_cases hc : c = .boolean true <;> simp [hc]

theorem keep_spec (elements : alloc.vec.Vec Element) (all : Slice Element)
    (conditions : Slice Value) (i : Usize) (h : elements.val.length < Usize.max)
    (hi : i.val < all.val.length) (hc : i.val < conditions.val.length) :
    lists.keep elements all conditions i ⦃ r =>
      ∃ c e, conditions.val[i.val]? = some c ∧ all.val[i.val]? = some e ∧
        (val c = .boolean true → r.val = elements.val ++ [e]) ∧
        (val c ≠ .boolean true → r.val = elements.val) ⦄ := by
  unfold lists.keep
  step as ⟨c, hc'⟩
  have hce : conditions.val[i.val]? = some c := by
    rw [hc']
    exact List.getElem?_eq_getElem _
  step with is_true_spec c as ⟨b, hb⟩
  split_ifs with hb'
  · refine spec_mono (append_element_spec elements all i h hi) ?_
    rintro r ⟨e, he, hr⟩
    exact ⟨c, e, hce, he, fun _ => hr, fun hn => absurd (hb.mp hb') hn⟩
  · rw [spec_ok]
    exact ⟨c, _, hce, List.getElem?_eq_getElem hi, fun hn => absurd (hb.mpr hn) hb',
      fun _ => rfl⟩

/-- `filter`. -/
theorem kept_spec (elements : Slice Element) (conditions : Slice Value)
    (h : conditions.val.length ≤ elements.val.length) :
    lists.kept elements conditions ⦃ r => r.val.Sublist elements.val ∧
      r.val.map Specification.element =
        keepElements (elements.val.map Specification.element) (conditions.val.map val) ⦄ := by
  have hmax : elements.val.length ≤ Usize.max := elements.property
  have hloop := build_loop_spec (Slice.len conditions)
    (fun a i => lists.keep a elements conditions i)
    (fun i a => a.val.Sublist (elements.val.take i) ∧ a.val.map Specification.element =
      keepElements (elements.val.map Specification.element) ((conditions.val.take i).map val))
    (alloc.vec.Vec.new Element) (by simp [keepElements]) (by
      rintro a i hi ⟨hs, ha⟩
      have hi' : i.val < conditions.val.length := by simpa using hi
      have hl : a.val.length < Usize.max := by
        have := hs.length_le
        rw [List.length_take] at this
        omega
      refine spec_mono (keep_spec a elements conditions i hl (by omega) hi') ?_
      rintro r ⟨c, e, hc, he, h1, h2⟩
      have hstep := keepElements_concat (elements.val.map Specification.element)
        ((conditions.val.take i).map val) (val c) (e := Specification.element e) (by
          rw [List.length_map, List.length_take, Nat.min_eq_left (by omega), List.getElem?_map, he]
          rfl)
      rw [take_next he, take_next hc, List.map_append, List.map_singleton, hstep, ← ha]
      by_cases hv : val c = .boolean true
      · rw [h1 hv, ite_eq_left hv]
        exact ⟨hs.append (List.Sublist.refl _), by simp⟩
      · rw [h2 hv, ite_eq_right hv]
        exact ⟨hs.trans (List.sublist_append_left _ _), by simp⟩)
    (fun a i => lists.kept_loop.body elements conditions a i) (fun _ _ => rfl)
  unfold lists.kept lists.kept_loop
  refine spec_mono hloop fun r hr => ?_
  obtain ⟨hs, hr⟩ := hr
  refine ⟨hs.trans (List.take_sublist _ _), ?_⟩
  rw [hr]
  simp

/-! ## `sort` -/

/-- The keys of a sort: all of one ordered kind. Their numbers are within the limit, and their dates
are valid. -/
def SortKeys (keys : List Value) : Prop :=
  (∀ v ∈ keys, ∃ q, v = .Item (.Number q) ∧ Exact q) ∨
    (∀ v ∈ keys, ∃ q, v = .Item (.Ratio q) ∧ Exact q) ∨
    (∀ v ∈ keys, ∃ m : Measure, v = .Item (.Measure m) ∧ Exact m.magnitude) ∨
    (∀ v ∈ keys, ∃ d, v = .Item (.Date d) ∧ Calendar.ValidDate d) ∨
    ∀ v ∈ keys, ∃ t, v = .Item (.Time t)

theorem SortKeys.comparable {keys : List Value} (hk : SortKeys keys) {a b : Value} (ha : a ∈ keys)
    (hb : b ∈ keys) : ∃ i j, a = .Item i ∧ b = .Item j ∧ Comparable i j := by
  rcases hk with hk | hk | hk | hk | hk
  · obtain ⟨p, rfl, hp⟩ := hk a ha
    obtain ⟨q, rfl, hq⟩ := hk b hb
    exact ⟨_, _, rfl, rfl, .number hp hq⟩
  · obtain ⟨p, rfl, hp⟩ := hk a ha
    obtain ⟨q, rfl, hq⟩ := hk b hb
    exact ⟨_, _, rfl, rfl, .ratio hp hq⟩
  · obtain ⟨p, rfl, hp⟩ := hk a ha
    obtain ⟨q, rfl, hq⟩ := hk b hb
    exact ⟨_, _, rfl, rfl, .measure hp hq⟩
  · obtain ⟨p, rfl, hp⟩ := hk a ha
    obtain ⟨q, rfl, hq⟩ := hk b hb
    exact ⟨_, _, rfl, rfl, .date hp hq⟩
  · obtain ⟨p, rfl⟩ := hk a ha
    obtain ⟨q, rfl⟩ := hk b hb
    exact ⟨_, _, rfl, rfl, .time⟩

theorem order_spec {keys : List Value} (hk : SortKeys keys) {a b : Value} (ha : a ∈ keys)
    (hb : b ∈ keys) : lists.order a b ⦃ o => o.map orderingOf = compareVals (val a) (val b) ⦄ := by
  obtain ⟨i, j, rfl, rfl, h⟩ := hk.comparable ha hb
  exact compare_items_spec h

/-- Keys that have an order with a key have one with each other. -/
theorem SortKeys.order_trans {keys : List Value} (hk : SortKeys keys) {a b c : Value}
    (ha : a ∈ keys) (hb : b ∈ keys) (hc : c ∈ keys) (hab : compareVals (val a) (val b) ≠ none)
    (hac : compareVals (val a) (val c) ≠ none) : compareVals (val b) (val c) ≠ none := by
  rcases hk with hk | hk | hk | hk | hk
  · obtain ⟨p, rfl, -⟩ := hk b hb
    obtain ⟨q, rfl, -⟩ := hk c hc
    simp [val, item, compareVals]
  · obtain ⟨p, rfl, -⟩ := hk b hb
    obtain ⟨q, rfl, -⟩ := hk c hc
    simp [val, item, compareVals]
  · obtain ⟨p, rfl, -⟩ := hk b hb
    obtain ⟨q, rfl, -⟩ := hk c hc
    simp [val, item, measureVal, compareVals]
  · obtain ⟨p, rfl, -⟩ := hk b hb
    obtain ⟨q, rfl, -⟩ := hk c hc
    simp [val, item, compareVals]
  · obtain ⟨p, rfl⟩ := hk a ha
    obtain ⟨q, rfl⟩ := hk b hb
    obtain ⟨r, rfl⟩ := hk c hc
    simp only [val, item, compareVals, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false,
      not_not] at hab hac ⊢
    exact hab.symm.trans hac

theorem key_order_spec (keys : Slice Value) (hk : SortKeys keys.val) {first : Value}
    (hf : keys.val[0]? = some first) (i : Usize) (hi : i.val < keys.val.length) :
    lists.has_order keys i ⦃ b => b = true ↔
      ∀ v, keys.val[i.val]? = some v → compareVals (val first) (val v) ≠ none ⦄ := by
  unfold lists.has_order
  have h0 : 0 < keys.val.length := by omega
  step as ⟨a, ha⟩
  step as ⟨v, hv⟩
  have hae : keys.val[0]? = some a := by rw [ha]; exact List.getElem?_eq_getElem _
  have hve : keys.val[i.val]? = some v := by rw [hv]; exact List.getElem?_eq_getElem _
  rw [hf] at hae
  cases hae
  step with order_spec hk (List.mem_of_getElem? hf) (List.mem_of_getElem? hve) as ⟨o, ho⟩
  rw [hve]
  simp only [Option.some.injEq, forall_eq']
  rw [← ho]
  cases o <;> simp

/-- All keys have an order with each other. -/
theorem have_order_spec (keys : Slice Value) (hk : SortKeys keys.val) :
    lists.have_order keys ⦃ b => b = true ↔
      ¬ ∃ a ∈ keys.val.map val, ∃ b ∈ keys.val.map val, compareVals a b = none ⦄ := by
  have hall : ∀ first, keys.val[0]? = some first → lists.have_order keys ⦃ b => b = true ↔
      ∀ i, i < keys.val.length →
        ∀ v, keys.val[i]? = some v → compareVals (val first) (val v) ≠ none ⦄ := by
    intro first hf
    unfold lists.have_order lists.have_order_loop
    refine spec_mono (all_loop_spec (Slice.len keys) (fun i => lists.has_order keys i)
      (P := fun i => ∀ v, keys.val[i]? = some v → compareVals (val first) (val v) ≠ none)
      (fun i hi => key_order_spec keys hk hf i (by simpa using hi))
      (fun all i => lists.have_order_loop.body keys all i) (fun _ _ => rfl)) fun b hb => ?_
    simpa using hb
  cases hl : keys.val with
  | nil =>
    unfold lists.have_order lists.have_order_loop
    refine spec_mono (all_loop_spec (Slice.len keys) (fun i => lists.has_order keys i)
      (P := fun _ => True) (fun i hi => by simp [hl] at hi)
      (fun all i => lists.have_order_loop.body keys all i) (fun _ _ => rfl)) fun b hb => ?_
    simpa using hb
  | cons first rest =>
    refine spec_mono (hall first (by simp [hl])) fun b hb => ?_
    rw [hb, ← hl]
    have hm : first ∈ keys.val := by simp [hl]
    constructor
    · rintro h ⟨a, ha, b, hb, hab⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
      obtain ⟨j, hj, hyj⟩ := List.getElem_of_mem hy
      refine hk.order_trans hm hx hy (h i hi x ?_) (h j hj y ?_) hab
      · rw [List.getElem?_eq_getElem hi, hxi]
      · rw [List.getElem?_eq_getElem hj, hyj]
    · intro h i _ v hv hn
      exact h ⟨_, List.mem_map_of_mem hm, _, List.mem_map_of_mem (List.mem_of_getElem? hv), hn⟩

/-- The first key comes before the second, and they are not equal. -/
def ComesFirst (descending : Bool) (a b : Val) : Prop :=
  compareVals a b = some (if descending then .gt else .lt)

theorem comes_first_spec (descending : Bool) {keys : List Value} (hk : SortKeys keys)
    {a b : Value} (ha : a ∈ keys) (hb : b ∈ keys) :
    lists.comes_first descending a b
      ⦃ r => r = true ↔ ComesFirst descending (val a) (val b) ⦄ := by
  unfold lists.comes_first
  step with order_spec hk ha hb as ⟨o, ho⟩
  unfold ComesFirst
  rw [← ho]
  cases o with
  | none => simp
  | some o => cases o <;> cases descending <;> simp [orderingOf]

theorem with_index_spec (indices : alloc.vec.Vec Usize) (i : Usize)
    (h : indices.val.length < Usize.max) :
    lists.with_index indices i ⦃ r => r.val = indices.val ++ [i] ⦄ := by
  unfold lists.with_index
  step as ⟨r, hr⟩
  exact hr

theorem insertElement_after (descending : Bool) (x : Val × Thunk) (l m : List (Val × Thunk))
    (h : ∀ y ∈ l, ¬ ComesFirst descending x.1 y.1) :
    insertElement descending x (l ++ m) = l ++ insertElement descending x m := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    have hy := h y List.mem_cons_self
    unfold ComesFirst at hy
    rw [List.cons_append, insertElement, ite_eq_right hy,
      ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
    rfl

theorem insertElement_within (descending : Bool) (x : Val × Thunk) (l m : List (Val × Thunk))
    (h : ∃ y ∈ l, ComesFirst descending x.1 y.1) :
    insertElement descending x (l ++ m) = insertElement descending x l ++ m := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    by_cases hy : ComesFirst descending x.1 y.1
    · have hy' := hy
      unfold ComesFirst at hy'
      rw [List.cons_append, insertElement, ite_eq_left hy', insertElement, ite_eq_left hy']
      rfl
    · have hl : ∃ y ∈ l, ComesFirst descending x.1 y.1 := by
        obtain ⟨z, hz, hb⟩ := h
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hb hy
        · exact ⟨z, hz, hb⟩
      have hy' := hy
      unfold ComesFirst at hy'
      rw [List.cons_append, insertElement, ite_eq_right hy', insertElement, ite_eq_right hy',
        ih hl]
      rfl

/-- What an index stands for: a key and an element. -/
def pairAt (elements : List Element) (keys : List Value) (i : Usize) : Val × Thunk :=
  ((keys.map val).getD i.val (.boolean false),
    (elements.map Specification.element).getD i.val (.ready (.boolean false)))

theorem pairAt_of {elements : List Element} {keys : List Value} {i : Usize} {v : Value}
    {e : Element} (hv : keys[i.val]? = some v) (he : elements[i.val]? = some e) :
    pairAt elements keys i = (val v, Specification.element e) := by
  simp [pairAt, hv, he]

/-- The insertion after a number of the sorted indices. -/
structure Inserts (descending : Bool) (p : Usize → Val × Thunk) (i : Usize) (before : List Usize)
    (s : lists.Inserting) : Prop where
  length : s.indices.val.length ≤ before.length + 1
  mem : ∀ j ∈ s.indices.val, j = i ∨ j ∈ before
  yes : s.inserted = true → s.indices.val.length = before.length + 1 ∧
    (∃ j ∈ before, ComesFirst descending (p i).1 (p j).1) ∧
    s.indices.val.map p = insertElement descending (p i) (before.map p)
  no : s.inserted = false → (∀ j ∈ before, ¬ ComesFirst descending (p i).1 (p j).1) ∧
    s.indices.val = before

theorem insert_before_spec (descending : Bool) (keys : Slice Value) (hk : SortKeys keys.val)
    (elements : List Element) (he : elements.length = keys.val.length) (i next : Usize)
    (hi : i.val < keys.val.length) (hn : next.val < keys.val.length) {before : List Usize}
    {s : lists.Inserting} (hs : Inserts descending (pairAt elements keys.val) i before s)
    (hl : before.length + 1 < Usize.max) :
    lists.insert_before s descending keys i next
      ⦃ r => Inserts descending (pairAt elements keys.val) i (before ++ [next]) r ⦄ := by
  have hlen := hs.length
  unfold lists.insert_before
  split_ifs with hin
  · step with with_index_spec s.indices next (by omega) as ⟨v, hv⟩
    obtain ⟨h1, ⟨j, hj, hb⟩, h3⟩ := hs.yes hin
    refine ⟨by simp [hv]; omega, ?_, fun _ => ⟨by simp [hv, h1], ?_, ?_⟩, by simp [hin]⟩
    · intro x hx
      rw [hv, List.mem_append] at hx
      rcases hx with hx | hx
      · rcases hs.mem x hx with h | h <;> simp [h]
      · simp_all
    · exact ⟨j, by simp [hj], hb⟩
    · rw [hv, List.map_append, List.map_append, h3, insertElement_within]
      exact ⟨_, List.mem_map_of_mem hj, hb⟩
  · obtain ⟨h1, h2⟩ := hs.no (by simpa using hin)
    step as ⟨v, hv⟩
    step as ⟨v1, hv1⟩
    have hvm : v ∈ keys.val := by rw [hv]; exact List.getElem_mem _
    have hvm1 : v1 ∈ keys.val := by rw [hv1]; exact List.getElem_mem _
    have hve : keys.val[i.val]? = some v := by rw [hv]; exact List.getElem?_eq_getElem _
    have hve1 : keys.val[next.val]? = some v1 := by rw [hv1]; exact List.getElem?_eq_getElem _
    have hp := pairAt_of hve (List.getElem?_eq_getElem (l := elements) (by omega))
    have hp1 := pairAt_of hve1 (List.getElem?_eq_getElem (l := elements) (by omega))
    step with comes_first_spec descending hk hvm hvm1 as ⟨b, hb⟩
    have hb' : b = true ↔ ComesFirst descending (pairAt elements keys.val i).1
        (pairAt elements keys.val next).1 := by rw [hp, hp1]; exact hb
    split_ifs with hbt
    · step with with_index_spec s.indices i (by omega) as ⟨v2, hv2⟩
      step with with_index_spec v2 next (by rw [hv2, h2]; simpa using hl) as ⟨v3, hv3⟩
      have hv4 : v3.val = before ++ [i, next] := by rw [hv3, hv2, h2]; simp
      have hbf := hb'.mp hbt
      refine ⟨by simp [hv4], ?_, fun _ => ⟨by simp [hv4], ⟨next, by simp, hbf⟩, ?_⟩, by simp⟩
      · intro x hx
        rw [hv4] at hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        tauto
      · have hbf' := hbf
        unfold ComesFirst at hbf'
        rw [hv4, List.map_append, List.map_append, insertElement_after]
        · simp only [List.map_cons, List.map_nil, insertElement]
          rw [ite_eq_left hbf']
        · intro y hy
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
          exact h1 j hj
    · step with with_index_spec s.indices next (by omega) as ⟨v2, hv2⟩
      refine ⟨by simp [hv2, h2], ?_, by simp [hin], fun _ => ⟨?_, by rw [hv2, h2]⟩⟩
      · intro x hx
        rw [hv2, h2] at hx
        exact Or.inr hx
      · intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · exact h1 j hj
        · rw [List.mem_singleton.mp hj]
          exact fun h => hbt (hb'.mpr h)

theorem insert_spec (descending : Bool) (keys : Slice Value) (hk : SortKeys keys.val)
    (elements : List Element) (he : elements.length = keys.val.length) (sorted : Slice Usize)
    (hs : ∀ j ∈ sorted.val, j.val < keys.val.length) (i : Usize) (hi : i.val < keys.val.length)
    (hl : sorted.val.length ≤ i.val) :
    lists.insert descending keys sorted i ⦃ r =>
      r.val.length = sorted.val.length + 1 ∧ (∀ j ∈ r.val, j = i ∨ j ∈ sorted.val) ∧
      r.val.map (pairAt elements keys.val) = insertElement descending
        (pairAt elements keys.val i) (sorted.val.map (pairAt elements keys.val)) ⦄ := by
  have hmax : keys.val.length ≤ Usize.max := keys.property
  have hloop := build_loop_spec (Slice.len sorted)
    (fun a k => do
      let i2 ← Slice.index_usize sorted k
      lists.insert_before a descending keys i i2)
    (fun k a => Inserts descending (pairAt elements keys.val) i (sorted.val.take k) a)
    ⟨alloc.vec.Vec.new Usize, false⟩ ⟨by simp, by simp, by simp, by simp⟩ (by
      intro a k hkl ha
      have hk' : k.val < sorted.val.length := by simpa using hkl
      step as ⟨next, hnext⟩
      have hm : next ∈ sorted.val := by rw [hnext]; exact List.getElem_mem _
      have hge : sorted.val[k.val]? = some next := by
        rw [hnext]; exact List.getElem?_eq_getElem _
      rw [take_next hge]
      refine insert_before_spec descending keys hk elements he i next hi (hs _ hm) ha ?_
      rw [List.length_take]
      omega)
    (fun a k => lists.insert_loop.body descending keys sorted i a k)
    (fun a k => by simp only [lists.insert_loop.body, Std.bind_assoc])
  unfold lists.insert lists.insert_loop
  step with hloop as ⟨s, hs'⟩
  have hs'' : Inserts descending (pairAt elements keys.val) i sorted.val s := by simpa using hs'
  unfold lists.insert_last
  split_ifs with hin
  · simp only [spec_ok]
    obtain ⟨h1, _, h3⟩ := hs''.yes hin
    exact ⟨h1, hs''.mem, h3⟩
  · obtain ⟨h1, h2⟩ := hs''.no (by simpa using hin)
    refine spec_mono (with_index_spec s.indices i (by rw [h2]; omega)) fun r hr => ?_
    rw [hr, h2]
    refine ⟨by simp, fun j hj => ?_, ?_⟩
    · rcases List.mem_append.mp hj with hj | hj
      · exact Or.inr hj
      · exact Or.inl (List.mem_singleton.mp hj)
    · have := insertElement_after descending (pairAt elements keys.val i)
        (sorted.val.map (pairAt elements keys.val)) [] (by
          intro y hy
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
          exact h1 j hj)
      rw [List.append_nil] at this
      rw [this]
      simp [insertElement]

/-- The order in which the elements come. -/
theorem sort_indices_spec (descending : Bool) (keys : Slice Value) (hk : SortKeys keys.val)
    (elements : List Element) (he : elements.length = keys.val.length) :
    lists.sort_indices descending keys ⦃ r =>
      r.val.length = keys.val.length ∧ (∀ j ∈ r.val, j.val < keys.val.length) ∧
      r.val.map (pairAt elements keys.val) =
        ((keys.val.map val).zip (elements.map Specification.element)).foldl
          (fun sorted x => insertElement descending x sorted) [] ⦄ := by
  have hloop := build_loop_spec (Slice.len keys)
    (fun a i => lists.insert descending keys (alloc.vec.Vec.deref a) i)
    (fun i a => a.val.length = i ∧ (∀ j ∈ a.val, j.val < keys.val.length) ∧
      a.val.map (pairAt elements keys.val) =
        (((keys.val.map val).zip (elements.map Specification.element)).take i).foldl
          (fun sorted x => insertElement descending x sorted) [])
    (alloc.vec.Vec.new Usize) (by simp) (by
      rintro a i hi ⟨hl, hm, ha⟩
      have hi' : i.val < keys.val.length := by simpa using hi
      refine spec_mono (insert_spec descending keys hk elements he (alloc.vec.Vec.deref a)
        (by simpa using hm) i hi' (by simp [hl])) ?_
      rintro r ⟨h1, h2, h3⟩
      rw [deref_val] at h1 h2 h3
      refine ⟨by rw [h1, hl], ?_, ?_⟩
      · intro j hj
        rcases h2 j hj with rfl | h
        · exact hi'
        · exact hm j h
      · have hp := pairAt_of (List.getElem?_eq_getElem hi')
          (List.getElem?_eq_getElem (l := elements) (i := i.val) (by omega))
        have hz : ((keys.val.map val).zip (elements.map Specification.element))[i.val]? =
            some (pairAt elements keys.val i) := by
          rw [hp, List.getElem?_zip_eq_some]
          have hie : i.val < elements.length := by omega
          simp [hi', hie]
        rw [take_next hz, List.foldl_append, ← ha, h3]
        rfl)
    (fun a i => lists.sort_indices_loop.body descending keys a i) (fun _ _ => rfl)
  unfold lists.sort_indices lists.sort_indices_loop
  refine spec_mono hloop fun r hr => ?_
  obtain ⟨h1, h2, h3⟩ := hr
  refine ⟨by simpa using h1, h2, ?_⟩
  rw [h3, List.take_of_length_le (by simp)]

theorem pick_spec (elements : Slice Element) (indices : Slice Usize)
    (h : ∀ j ∈ indices.val, j.val < elements.val.length) :
    lists.pick elements indices ⦃ r =>
      r.val.map some = indices.val.map fun j => elements.val[j.val]? ⦄ := by
  have hmax : indices.val.length ≤ Usize.max := indices.property
  have hloop := build_loop_spec (Slice.len indices)
    (fun a k => do
      let i1 ← Slice.index_usize indices k
      lists.append_element a elements i1)
    (fun k a => a.val.map some = (indices.val.take k).map fun j => elements.val[j.val]?)
    (alloc.vec.Vec.new Element) (by simp) (by
      intro a k hkl ha
      have hk' : k.val < indices.val.length := by simpa using hkl
      have hl : a.val.length < Usize.max := by
        have := congrArg List.length ha
        simp only [List.length_map, List.length_take] at this
        omega
      step as ⟨j, hj⟩
      have hm : j ∈ indices.val := by rw [hj]; exact List.getElem_mem _
      have hge : indices.val[k.val]? = some j := by rw [hj]; exact List.getElem?_eq_getElem _
      refine spec_mono (append_element_spec a elements j hl (h j hm)) ?_
      rintro r ⟨e, he, hr⟩
      rw [hr, take_next hge, List.map_append, List.map_append, ha]
      simp [he])
    (fun a k => lists.pick_loop.body elements indices a k)
    (fun a k => by simp only [lists.pick_loop.body, Std.bind_assoc])
  unfold lists.pick lists.pick_loop
  refine spec_mono hloop fun r hr => ?_
  rw [hr]
  simp

/-- `sort`, of keys that have an order. -/
theorem sorted_elements_spec (descending : Bool) (elements : Slice Element) (keys : Slice Value)
    (hl : keys.val.length = elements.val.length) {indices : Slice Usize}
    (hi : ∀ j ∈ indices.val, j.val < keys.val.length)
    (hn : indices.val.length = keys.val.length)
    (hs : indices.val.map (pairAt elements.val keys.val) =
      ((keys.val.map val).zip (elements.val.map Specification.element)).foldl
        (fun sorted x => insertElement descending x sorted) []) :
    lists.pick elements indices ⦃ r =>
      (∀ e ∈ r.val, e ∈ elements.val) ∧ r.val.length = elements.val.length ∧
      r.val.map Specification.element =
        sortElements descending (elements.val.map Specification.element) (keys.val.map val) ⦄ := by
  refine spec_mono (pick_spec elements indices (by simpa [← hl] using hi)) fun r hr => ?_
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have hs : some e ∈ r.val.map some := List.mem_map_of_mem he
    rw [hr] at hs
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hs
    exact List.mem_of_getElem? hj
  · have := congrArg List.length hr
    simp only [List.length_map] at this
    omega
  · rw [sortElements, ← hs, List.map_map]
    apply List.map_injective_iff.mpr (Option.some_injective Thunk)
    have hr' := congrArg (List.map (Option.map Specification.element)) hr
    rw [List.map_map, List.map_map] at hr'
    rw [List.map_map, List.map_map]
    refine Eq.trans hr' (List.map_congr_left fun j hj => ?_)
    have hj' : j.val < elements.val.length := by
      rw [← hl]
      exact hi j hj
    simp [pairAt, hj']

/-- `sort`. -/
theorem sorted_spec (descending : Bool) (elements : Slice Element) (keys : Slice Value)
    (hl : keys.val.length = elements.val.length) (hk : SortKeys keys.val) :
    lists.sorted descending elements keys ⦃ o =>
      out o = sortOut descending (elements.val.map Specification.element) (keys.val.map val) ∧
      (o = .Veto (.Computation .NoOrdering) ∨ ∃ r : alloc.vec.Vec Element, o = .Value (.List r) ∧
        (∀ e ∈ r.val, e ∈ elements.val) ∧ r.val.length = elements.val.length) ⦄ := by
  unfold lists.sorted
  step with have_order_spec keys hk as ⟨b, hb⟩
  split_ifs with h
  · step with sort_indices_spec descending keys hk elements.val hl.symm as ⟨v, hv1, hv2, hv3⟩
    step with sorted_elements_spec descending elements keys hl (indices := alloc.vec.Vec.deref v)
      (by simpa using hv2) (by simpa using hv1) (by simpa using hv3) as ⟨r, hr1, hr2, hr3⟩
    refine ⟨?_, .inr ⟨r, rfl, hr1, hr2⟩⟩
    rw [sortOut, ite_eq_right (hb.mp h), ← hr3]
    rfl
  · unfold primitives.veto
    rw [spec_ok]
    refine ⟨?_, .inl rfl⟩
    rw [sortOut, ite_eq_left (not_not.mp fun hn => h (hb.mpr hn))]
    rfl

end Lemma.Proofs
