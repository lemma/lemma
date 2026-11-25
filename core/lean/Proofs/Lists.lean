import Proofs.Loops
import Proofs.Orders

/-! Lists (`core/src/evaluation/lists.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request Specification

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

theorem append_element_spec (elements : alloc.vec.Vec Element) (more : Slice Element) (i : Usize)
    (h : elements.val.length < Usize.max) (hi : i.val < more.val.length) :
    evaluation.lists.append_element elements more i
      ⦃ r => ∃ e, more.val[i.val]? = some e ∧ r.val = elements.val ++ [e] ⦄ := by
  unfold evaluation.lists.append_element
  step as ⟨e, he⟩
  step as ⟨e', he'⟩
  refine spec_mono (pushed_spec _ _ h) fun r hr => ?_
  refine ⟨e, ?_, by rw [hr, he']⟩
  rw [he]
  exact List.getElem?_eq_getElem _

theorem append_first_spec (elements : alloc.vec.Vec Element) (more : Slice Element)
    (count : Usize) (hc : count.val ≤ more.val.length)
    (h : elements.val.length + count.val ≤ Usize.max) :
    evaluation.lists.append_first elements more count
      ⦃ r => r.val = elements.val ++ more.val.take count.val ⦄ := by
  unfold evaluation.lists.append_first evaluation.lists.append_first_loop
  refine build_loop_spec count (fun a i => evaluation.lists.append_element a more i)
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
    evaluation.lists.copied elements ⦃ r => r.val = elements.val ⦄ := by
  unfold evaluation.lists.copied
  refine spec_mono (append_first_spec _ _ _ (by simp) (by simp)) fun r hr => ?_
  rw [hr]
  simp

/-- `++`. -/
theorem append_spec (a b : Slice Element) (h : a.val.length + b.val.length ≤ Usize.max) :
    evaluation.lists.append a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold evaluation.lists.append
  have ha := append_first_spec (alloc.vec.Vec.new Element) a (Slice.len a) (by simp)
    (by simp)
  step with ha as ⟨v, hv⟩
  have hv' : v.val = a.val := by rw [hv]; simp
  refine spec_mono (append_first_spec v b _ (by simp) (by rw [hv']; simpa using h)) fun r hr => ?_
  rw [hr, hv']
  simp

/-! ## The first elements -/

theorem smaller_spec (a b : Usize) :
    vectors.smaller a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold vectors.smaller
  split_ifs with h <;> simp only [spec_ok] <;> scalar_tac

theorem least_spec (a : math.rationals.Rational) (b : Usize) (ha : Natural.Wf a.numerator)
    (hb : b.val < base) :
    evaluation.lists.least a b ⦃ r => r.val = min (Natural.value a.numerator) b.val ⦄ := by
  unfold evaluation.lists.least math.naturals.limb_count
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
    unfold math.naturals.lowest_limb
    step as ⟨l, hl'⟩
    step as ⟨c, hc⟩
    refine spec_mono (smaller_spec c b) fun r hr => ?_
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
theorem top_spec (elements : Slice Element) (count : math.rationals.Rational) (hc : Exact count)
    (hl : elements.val.length ≤ 1048576) :
    evaluation.lists.top elements count ⦃ o =>
      out o = Specification.top (elements.val.map Specification.element) (rational count) ∧
      ((∃ r : alloc.vec.Vec Element, o = .Value (.List r) ∧
          r.val = elements.val.take (rational count).num.toNat) ∨
        o = .Veto .CountNotWhole) ∧
      ∀ v, o = .Value v → ∃ r : alloc.vec.Vec Element, v = .List r ∧ r.val <+: elements.val ⦄ := by
  have ho := (exact_iff count).mp hc
  have hw := ho.wf
  rw [rational_eq]
  have hveto : (¬ ∃ n : ℕ, Rational.value count = n) →
      evaluation.outcomes.veto Message.CountNotWhole ⦃ o =>
        out o = Specification.top (elements.val.map Specification.element) (Rational.value count) ∧
        ((∃ r : alloc.vec.Vec Element, o = .Value (.List r) ∧
            r.val = elements.val.take (Rational.value count).num.toNat) ∨
          o = .Veto .CountNotWhole) ∧
        ∀ v, o = .Value v →
          ∃ r : alloc.vec.Vec Element, v = .List r ∧ r.val <+: elements.val ⦄ := by
    intro hn
    unfold evaluation.outcomes.veto
    rw [spec_ok]
    refine ⟨?_, Or.inr rfl, by simp⟩
    rw [Specification.top, ite_eq_right hn]
    rfl
  unfold evaluation.lists.top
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
    evaluation.lists.place_element elements frame terms i ⦃ r =>
      ∃ e, terms.val[i.val]? = some e ∧ r.val = elements.val ++ [.Place ⟨frame, e⟩] ⦄ := by
  unfold evaluation.lists.place_element
  step as ⟨e, he⟩
  refine spec_mono (pushed_spec _ _ h) fun r hr => ⟨e, ?_, hr⟩
  rw [he]
  exact List.getElem?_eq_getElem _

/-- The elements of a list literal. -/
theorem literal_elements_spec (frame : Usize) (terms : Slice Usize) :
    evaluation.lists.literal frame terms
      ⦃ r => r.val = terms.val.map fun e => Element.Place ⟨frame, e⟩ ⦄ := by
  unfold evaluation.lists.literal evaluation.lists.literal_loop
  have hmax : terms.val.length ≤ Usize.max := terms.property
  have hloop := build_loop_spec (Slice.len terms)
    (fun a i => evaluation.lists.place_element a frame terms i)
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
      simp) (fun a i => evaluation.lists.literal_loop.body frame terms a i) (fun _ _ => rfl)
  refine spec_mono hloop fun r hr => ?_
  rw [hr]
  simp

/-- The elements of a `map`. -/
theorem mapped_spec (first count term : Usize) (h : first.val + count.val ≤ Usize.max) :
    evaluation.lists.mapped first count term ⦃ r => r.val.length = count.val ∧
      ∀ j, j < count.val → ∃ k : Usize, k.val = first.val + j ∧
        r.val[j]? = some (.Place ⟨k, term⟩) ⦄ := by
  unfold evaluation.lists.mapped evaluation.lists.mapped_loop
  refine build_loop_spec count (fun a j => do
      let i ← first + j
      vectors.pushed a (Element.Place ⟨i, term⟩))
    (fun n (a : alloc.vec.Vec Element) => a.val.length = n ∧ ∀ j, j < n →
      ∃ k : Usize, k.val = first.val + j ∧ a.val[j]? = some (.Place ⟨k, term⟩))
    _ (by simp) ?_ _ (fun a j => ?_)
  · rintro a i hi ⟨hl, ha⟩
    step as ⟨k, hk⟩
    refine spec_mono (pushed_spec _ _ (by scalar_tac)) fun r hr => ?_
    rw [hr]
    refine ⟨by simp [hl], fun j hj => ?_⟩
    rcases Nat.lt_or_ge j i.val with hj' | hj'
    · obtain ⟨k', hk', he⟩ := ha j hj'
      exact ⟨k', hk', by rw [List.getElem?_append_left (by omega), he]⟩
    · have : j = i.val := by omega
      subst this
      exact ⟨k, hk, by rw [← hl]; simp⟩
  · simp only [evaluation.lists.mapped_loop.body, Std.bind_assoc]

/-- The elements for rows. -/
theorem row_elements_spec (first count : Usize) (h : first.val + 2 * count.val ≤ Usize.max) :
    evaluation.lists.row_elements first count ⦃ r => r.val.length = count.val ∧
      ∀ j, j < count.val → ∃ k : Usize, k.val = first.val + 2 * j + 1 ∧
        r.val[j]? = some (.Ready (.Instance k)) ⦄ := by
  unfold evaluation.lists.row_elements evaluation.lists.row_elements_loop
  refine build_loop_spec count (fun a j => do
      let i ← 2#usize * j
      let i1 ← first + i
      let i2 ← i1 + 1#usize
      vectors.pushed a (Element.Ready (.Instance i2)))
    (fun n (a : alloc.vec.Vec Element) => a.val.length = n ∧ ∀ j, j < n →
      ∃ k : Usize, k.val = first.val + 2 * j + 1 ∧ a.val[j]? = some (.Ready (.Instance k)))
    _ (by simp) ?_ _ (fun a j => ?_)
  · rintro a i hi ⟨hl, ha⟩
    step as ⟨k1, hk1⟩
    step as ⟨k2, hk2⟩
    step as ⟨k, hk⟩
    refine spec_mono (pushed_spec _ _ (by scalar_tac)) fun r hr => ?_
    rw [hr]
    refine ⟨by simp [hl], fun j hj => ?_⟩
    rcases Nat.lt_or_ge j i.val with hj' | hj'
    · obtain ⟨k', hk', he⟩ := ha j hj'
      exact ⟨k', hk', by rw [List.getElem?_append_left (by omega), he]⟩
    · have : j = i.val := by omega
      subst this
      exact ⟨k, by omega, by rw [← hl]; simp⟩
  · simp only [evaluation.lists.row_elements_loop.body, Std.bind_assoc]

/-! ## Values -/

/-- The values of outcomes that are all values. -/
theorem listOut_values (vs : List Val) :
    listOut (vs.map Out.value) = .value (.list (vs.map Thunk.ready)) := by
  have h1 : ∀ l : List Val, l.findSome? (fun _ => (none : Option Out)) = none := by simp
  have h2 : ∀ l : List Val, l.filterMap (fun x => (Out.value x).value?) = l := by
    intro l
    exact List.filterMap_some
  simp [listOut, List.findSome?_map, List.filterMap_map, Function.comp_def, h1, h2]

/-! ## `filter` -/

theorem is_true_spec (v : Value) :
    evaluation.lists.is_true v ⦃ b => b = true ↔ val v = .boolean true ⦄ := by
  unfold evaluation.lists.is_true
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
    evaluation.lists.keep elements all conditions i ⦃ r =>
      ∃ c e, conditions.val[i.val]? = some c ∧ all.val[i.val]? = some e ∧
        (val c = .boolean true → r.val = elements.val ++ [e]) ∧
        (val c ≠ .boolean true → r.val = elements.val) ⦄ := by
  unfold evaluation.lists.keep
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
    evaluation.lists.kept elements conditions ⦃ r => r.val.Sublist elements.val ∧
      r.val.map Specification.element =
        keepElements (elements.val.map Specification.element) (conditions.val.map val) ⦄ := by
  have hmax : elements.val.length ≤ Usize.max := elements.property
  have hloop := build_loop_spec (Slice.len conditions)
    (fun a i => evaluation.lists.keep a elements conditions i)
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
    (fun a i => evaluation.lists.kept_loop.body elements conditions a i) (fun _ _ => rfl)
  unfold evaluation.lists.kept evaluation.lists.kept_loop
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
    (hb : b ∈ keys) : evaluation.sorting.order a b ⦃ o => o.map orderingOf = compareVals (val a) (val b) ⦄ := by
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
    evaluation.lists.has_order keys i ⦃ b => b = true ↔
      ∀ v, keys.val[i.val]? = some v → compareVals (val first) (val v) ≠ none ⦄ := by
  unfold evaluation.lists.has_order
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
    evaluation.lists.have_order keys ⦃ b => b = true ↔
      ¬ ∃ a ∈ keys.val.map val, ∃ b ∈ keys.val.map val, compareVals a b = none ⦄ := by
  have hall : ∀ first, keys.val[0]? = some first → evaluation.lists.have_order keys ⦃ b => b = true ↔
      ∀ i, i < keys.val.length →
        ∀ v, keys.val[i]? = some v → compareVals (val first) (val v) ≠ none ⦄ := by
    intro first hf
    unfold evaluation.lists.have_order
    refine spec_mono (all_loop_spec (Slice.len keys) (fun i => evaluation.lists.has_order keys i)
      (P := fun i => ∀ v, keys.val[i]? = some v → compareVals (val first) (val v) ≠ none)
      (fun i hi => key_order_spec keys hk hf i (by simpa using hi))) fun b hb => ?_
    simpa using hb
  cases hl : keys.val with
  | nil =>
    unfold evaluation.lists.have_order
    refine spec_mono (all_loop_spec (Slice.len keys) (fun i => evaluation.lists.has_order keys i)
      (P := fun _ => True) (fun i hi => by simp [hl] at hi)) fun b hb => ?_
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
    evaluation.sorting.comes_first descending a b
      ⦃ r => r = true ↔ ComesFirst descending (val a) (val b) ⦄ := by
  unfold evaluation.sorting.comes_first
  step with order_spec hk ha hb as ⟨o, ho⟩
  unfold ComesFirst
  rw [← ho]
  cases o with
  | none => simp
  | some o => cases o <;> cases descending <;> simp [orderingOf]

/-- What an index stands for: a key and an element. -/
def pairAt (elements : List Element) (keys : List Value) (i : Usize) : Val × Thunk :=
  ((keys.map val).getD i.val (.boolean false),
    (elements.map Specification.element).getD i.val (.ready (.boolean false)))

theorem pairAt_of {elements : List Element} {keys : List Value} {i : Usize} {v : Value}
    {e : Element} (hv : keys[i.val]? = some v) (he : elements[i.val]? = some e) :
    pairAt elements keys i = (val v, Specification.element e) := by
  simp [pairAt, hv, he]

/-- The keys of a sort that have an order are in the order of rational numbers. -/
theorem SortKeys.rank {keys : List Value} (hk : SortKeys keys)
    (ho : ¬ ∃ a ∈ keys.map val, ∃ b ∈ keys.map val, compareVals a b = none) :
    ∃ rank : Val → ℚ, ∀ a ∈ keys, ∀ b ∈ keys,
      compareVals (val a) (val b) = some (compare (rank (val a)) (rank (val b))) := by
  rcases hk with hk | hk | hk | hk | hk
  · refine ⟨fun v => match v with | .number q => q | _ => 0, fun a ha b hb => ?_⟩
    obtain ⟨p, rfl, -⟩ := hk a ha
    obtain ⟨q, rfl, -⟩ := hk b hb
    rfl
  · refine ⟨fun v => match v with | .ratio q => q | _ => 0, fun a ha b hb => ?_⟩
    obtain ⟨p, rfl, -⟩ := hk a ha
    obtain ⟨q, rfl, -⟩ := hk b hb
    rfl
  · refine ⟨fun v => match v with | .measure q _ _ => q | _ => 0, fun a ha b hb => ?_⟩
    obtain ⟨p, rfl, -⟩ := hk a ha
    obtain ⟨q, rfl, -⟩ := hk b hb
    rfl
  · refine ⟨fun v => match v with | .date d => (Calendar.instant d : ℚ) | _ => 0,
      fun a ha b hb => ?_⟩
    obtain ⟨p, rfl, -⟩ := hk a ha
    obtain ⟨q, rfl, -⟩ := hk b hb
    simp only [val, item, compareVals, Option.some.injEq]
    simp only [compare, compareOfLessAndEq, Int.cast_lt, Int.cast_inj]
  · refine ⟨fun v => match v with | .time t => ((t.micros.val : Int) : ℚ) | _ => 0,
      fun a ha b hb => ?_⟩
    have hab : compareVals (val a) (val b) ≠ none := fun hn =>
      ho ⟨_, List.mem_map_of_mem ha, _, List.mem_map_of_mem hb, hn⟩
    obtain ⟨p, rfl⟩ := hk a ha
    obtain ⟨q, rfl⟩ := hk b hb
    simp only [val, item, compareVals, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false,
      not_not] at hab
    simp only [val, item, compareVals, hab, ite_true, Option.some.injEq]
    simp only [compare, compareOfLessAndEq, Int.cast_lt, Int.cast_inj]

/-- A key comes first when it has the lower number. -/
def lower (descending : Bool) (rank : Val → ℚ) (v : Val) : ℚ :=
  if descending then - rank v else rank v

theorem comesFirst_iff {keys : List Value} {rank : Val → ℚ} (hr : ∀ a ∈ keys, ∀ b ∈ keys,
      compareVals (val a) (val b) = some (compare (rank (val a)) (rank (val b))))
    (descending : Bool) {a b : Value} (ha : a ∈ keys) (hb : b ∈ keys) :
    ComesFirst descending (val a) (val b) ↔
      lower descending rank (val a) < lower descending rank (val b) := by
  unfold ComesFirst lower
  rw [hr a ha b hb]
  cases descending
  · simp [compare_lt_iff_lt]
  · simp [compare_gt_iff_gt]

/-- The order of two indices: by their keys, and then by their positions. -/
def Earlier (number : Nat → ℚ) (i j : Usize) : Prop :=
  number i.val < number j.val ∨ (number i.val = number j.val ∧ i.val < j.val)

theorem Earlier.trans {number : Nat → ℚ} {i j k : Usize} (h : Earlier number i j)
    (h' : Earlier number j k) : Earlier number i k := by
  unfold Earlier at *
  rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h1', h2'⟩
  · exact .inl (h.trans h')
  · exact .inl (h1' ▸ h)
  · exact .inl (h1 ▸ h')
  · exact .inr ⟨h1.trans h1', h2.trans h2'⟩

theorem Earlier.asymm {number : Nat → ℚ} {i j : Usize} (h : Earlier number i j)
    (h' : Earlier number j i) : False := by
  unfold Earlier at *
  rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h1', h2'⟩
  · exact absurd (h.trans h') (lt_irrefl _)
  · rw [h1'] at h; exact lt_irrefl _ h
  · rw [h1] at h'; exact lt_irrefl _ h'
  · omega

/-- Indices that are in order, of which there are two lists, are in one. -/
theorem earlier_unique {number : Nat → ℚ} {l m : List Usize} (hp : l.Perm m)
    (hl : l.Pairwise (Earlier number)) (hm : m.Pairwise (Earlier number)) : l = m :=
  hp.eq_of_pairwise (fun _ _ _ _ h h' => (Earlier.asymm h h').elim) hl hm

/-- The number of the key at an index. -/
def numberAt (descending : Bool) (rank : Val → ℚ) (keys : List Value) (i : Nat) : ℚ :=
  lower descending rank ((keys.map val).getD i (.boolean false))

theorem numberAt_of {descending : Bool} {rank : Val → ℚ} {keys : List Value} {i : Nat} {v : Value}
    (h : keys[i]? = some v) : numberAt descending rank keys i = lower descending rank (val v) := by
  simp [numberAt, h]

/-- An index inserted among sorted ones, after those with an equal key. -/
def insertIndex (number : Nat → ℚ) (i : Usize) : List Usize → List Usize
  | [] => [i]
  | j :: js => if number i.val < number j.val then i :: j :: js else j :: insertIndex number i js

theorem insertIndex_perm (number : Nat → ℚ) (i : Usize) (l : List Usize) :
    (insertIndex number i l).Perm (i :: l) := by
  induction l with
  | nil => exact .refl _
  | cons j l ih =>
    unfold insertIndex
    split_ifs
    · exact .refl _
    · exact (ih.cons j).trans (.swap i j l)

theorem insertIndex_earlier (number : Nat → ℚ) {i : Usize} {l : List Usize}
    (hl : l.Pairwise (Earlier number)) (hi : ∀ j ∈ l, j.val < i.val) :
    (insertIndex number i l).Pairwise (Earlier number) := by
  induction l with
  | nil => simp [insertIndex]
  | cons j l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hl
    unfold insertIndex
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun k hk => ?_, hl⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact .inl h
      · exact Earlier.trans (.inl h) (h1 k hk)
    · refine List.pairwise_cons.mpr ⟨fun k hk => ?_,
        ih h2 fun k hk => hi k (List.mem_cons_of_mem _ hk)⟩
      rcases List.mem_cons.mp ((insertIndex_perm number i l).mem_iff.mp hk) with rfl | hk
      · rcases lt_or_eq_of_le (not_lt.mp h) with h | h
        · exact .inl h
        · exact .inr ⟨h, hi j List.mem_cons_self⟩
      · exact h1 k hk

/-- What sorted indices stand for is what sorting gives. -/
theorem insertIndex_map {descending : Bool} {keys : List Value} {elements : List Element}
    {rank : Val → ℚ} (hr : ∀ a ∈ keys, ∀ b ∈ keys,
      compareVals (val a) (val b) = some (compare (rank (val a)) (rank (val b))))
    (he : elements.length = keys.length) {i : Usize} (hi : i.val < keys.length) {l : List Usize}
    (hl : ∀ j ∈ l, j.val < keys.length) :
    (insertIndex (numberAt descending rank keys) i l).map (pairAt elements keys) =
      insertElement descending (pairAt elements keys i) (l.map (pairAt elements keys)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hj := hl j List.mem_cons_self
    have hki := List.getElem?_eq_getElem hi
    have hkj := List.getElem?_eq_getElem hj
    have hpi := pairAt_of hki (List.getElem?_eq_getElem (l := elements) (by omega))
    have hpj := pairAt_of hkj (List.getElem?_eq_getElem (l := elements) (by omega))
    have hcf := comesFirst_iff hr descending (List.mem_of_getElem? hki) (List.mem_of_getElem? hkj)
    unfold ComesFirst at hcf
    have hiff : compareVals (pairAt elements keys i).1 (pairAt elements keys j).1 =
        some (if descending then .gt else .lt) ↔
        numberAt descending rank keys i.val < numberAt descending rank keys j.val := by
      rw [hpi, hpj, numberAt_of hki, numberAt_of hkj]
      exact hcf
    rw [List.map_cons, insertElement, insertIndex]
    by_cases h : numberAt descending rank keys i.val < numberAt descending rank keys j.val
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mp hc)), List.map_cons,
        ih fun k hk => hl k (List.mem_cons_of_mem _ hk)]

/-- The indices up to a number, in order. -/
theorem foldIndices {descending : Bool} {keys : List Value} {elements : List Element}
    {rank : Val → ℚ} (hr : ∀ a ∈ keys, ∀ b ∈ keys,
      compareVals (val a) (val b) = some (compare (rank (val a)) (rank (val b))))
    (he : elements.length = keys.length) (hmax : keys.length ≤ Usize.max) (n : Nat)
    (hn : n ≤ keys.length) : ∃ l : List Usize, (l.map (·.val)).Perm (List.range n) ∧
      l.Pairwise (Earlier (numberAt descending rank keys)) ∧
      l.map (pairAt elements keys) =
        (((keys.map val).zip (elements.map Specification.element)).take n).foldl
          (fun sorted x => insertElement descending x sorted) [] := by
  induction n with
  | zero => exact ⟨[], by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i : Usize, i.val = n := ⟨Usize.ofNatCore n (by scalar_tac), by simp⟩
    have hmem : ∀ j ∈ l, j.val < n := fun j hj =>
      List.mem_range.mp (h1.mem_iff.mp (List.mem_map_of_mem hj))
    have hil : i.val < keys.length := by omega
    refine ⟨insertIndex (numberAt descending rank keys) i l, ?_,
      insertIndex_earlier _ h2 fun j hj => hi ▸ hmem j hj, ?_⟩
    · refine ((insertIndex_perm _ i l).map (·.val)).trans ?_
      rw [List.map_cons, hi, List.range_succ]
      exact (h1.cons n).trans (List.perm_append_comm (l₁ := [n])).symm.symm
    · rw [insertIndex_map hr he hil fun j hj => by have := hmem j hj; omega, h3]
      have hp := pairAt_of (List.getElem?_eq_getElem hil)
        (List.getElem?_eq_getElem (l := elements) (i := i.val) (by omega))
      have hz : ((keys.map val).zip (elements.map Specification.element))[n]? =
          some (pairAt elements keys i) := by
        rw [hp, List.getElem?_zip_eq_some]
        have hie : i.val < elements.length := by omega
        subst hi
        simp [hil, hie]
      rw [take_next hz, List.foldl_append]
      rfl

/-! ### Merging -/

/-- Indices in order, of keys. -/
structure InOrder (number : Nat → ℚ) (count : Nat) (l : List Usize) : Prop where
  below : ∀ j ∈ l, j.val < count
  earlier : l.Pairwise (Earlier number)

/-- How far two lists of indices are merged. -/
structure Merges (number : Nat → ℚ) (left right : List Usize) (s : evaluation.sorting.Merging) : Prop where
  leftLe : s.left.val ≤ left.length
  rightLe : s.right.val ≤ right.length
  perm : s.indices.val.Perm (left.take s.left.val ++ right.take s.right.val)
  earlier : s.indices.val.Pairwise (Earlier number)
  before : ∀ x ∈ s.indices.val, ∀ y, y ∈ left.drop s.left.val ∨ y ∈ right.drop s.right.val →
    Earlier number x y

theorem Merges.length {number : Nat → ℚ} {left right : List Usize} {s : evaluation.sorting.Merging}
    (h : Merges number left right s) : s.indices.val.length = s.left.val + s.right.val := by
  rw [h.perm.length_eq, List.length_append, List.length_take, List.length_take,
    Nat.min_eq_left h.leftLe, Nat.min_eq_left h.rightLe]

theorem Merges.next {number : Nat → ℚ} {left right : List Usize} {s s' : evaluation.sorting.Merging}
    (h : Merges number left right s) {x : Usize}
    (hi : s'.indices.val = s.indices.val ++ [x]) (hl : s.left.val ≤ s'.left.val)
    (hr : s.right.val ≤ s'.right.val)
    (hll : s'.left.val ≤ left.length) (hrl : s'.right.val ≤ right.length)
    (hp : (left.take s.left.val ++ right.take s.right.val ++ [x]).Perm
      (left.take s'.left.val ++ right.take s'.right.val))
    (hx : x ∈ left.drop s.left.val ∨ x ∈ right.drop s.right.val)
    (hxb : ∀ y, y ∈ left.drop s'.left.val ∨ y ∈ right.drop s'.right.val → Earlier number x y) :
    Merges number left right s' := by
  have hsub : ∀ y, y ∈ left.drop s'.left.val ∨ y ∈ right.drop s'.right.val →
      y ∈ left.drop s.left.val ∨ y ∈ right.drop s.right.val := by
    rintro y (hy | hy)
    · exact .inl ((List.drop_sublist_drop_left left hl).subset hy)
    · exact .inr ((List.drop_sublist_drop_left right hr).subset hy)
  refine ⟨hll, hrl, ?_, ?_, ?_⟩
  · rw [hi]
    exact (h.perm.append_right [x]).trans hp
  · rw [hi, List.pairwise_append]
    refine ⟨h.earlier, by simp, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    exact h.before a ha x hx
  · intro a ha y hy
    rw [hi] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.before a ha y (hsub y hy)
    · rw [List.mem_singleton.mp ha]
      exact hxb y hy

/-- What is sorted is so many, in the order of rational numbers. -/
structure Sorts (sorting : evaluation.sorting.Sorting) (number : Nat → ℚ) (n : Nat) : Prop where
  count : evaluation.sorting.count sorting ⦃ r => r.val = n ⦄
  first : ∀ i j : Usize, i.val < n → j.val < n →
    evaluation.sorting.is_first sorting i j ⦃ r => r = true ↔ number i.val < number j.val ⦄

theorem merge_next_spec {sorting : evaluation.sorting.Sorting} {number : Nat → ℚ} {n : Nat}
    (hs : Sorts sorting number n)
    (left right : Slice Usize)
    (hl : InOrder number n left.val)
    (hr' : InOrder number n right.val)
    (hlr : ∀ a ∈ left.val, ∀ b ∈ right.val, a.val < b.val)
    (hmax : left.val.length + right.val.length ≤ Usize.max) {s : evaluation.sorting.Merging}
    (h : Merges number left.val right.val s)
    (hmore : s.left.val < left.val.length ∨ s.right.val < right.val.length) :
    evaluation.sorting.merge_next sorting left right s ⦃ s' =>
      Merges number left.val right.val s' ∧
      s'.left.val + s'.right.val = s.left.val + s.right.val + 1 ⦄ := by
  have hlen := h.length
  -- what is taken
  have hside : evaluation.sorting.takes_left sorting left right s.left s.right ⦃ b =>
      (b = true → ∃ hi : s.left.val < left.val.length,
        ∀ y ∈ right.val.drop s.right.val,
          Earlier number left.val[s.left.val] y) ∧
      (b = false → ∃ hj : s.right.val < right.val.length,
        ∀ y ∈ left.val.drop s.left.val,
          Earlier number right.val[s.right.val] y) ⦄ := by
    unfold evaluation.sorting.takes_left
    dsimp only
    split_ifs with h1 h2
    · have h1' : s.left.val = left.val.length := by scalar_tac
      simp only [spec_ok]
      refine ⟨by simp, fun _ => ⟨by omega, fun y hy => ?_⟩⟩
      rw [h1', List.drop_length] at hy
      simp at hy
    · have h1' : s.left.val < left.val.length := by
        have := h.leftLe
        scalar_tac
      have h2' : s.right.val = right.val.length := by scalar_tac
      simp only [spec_ok]
      refine ⟨fun _ => ⟨h1', fun y hy => ?_⟩, by simp⟩
      rw [h2', List.drop_length] at hy
      simp at hy
    · have h1' : s.left.val < left.val.length := by
        have := h.leftLe
        scalar_tac
      have h2' : s.right.val < right.val.length := by
        have := h.rightLe
        scalar_tac
      step as ⟨j, hj⟩
      have hjm : j ∈ right.val := hj ▸ List.getElem_mem _
      have hjl := hr'.below j hjm
      step as ⟨i, hi⟩
      have him : i ∈ left.val := hi ▸ List.getElem_mem _
      have hil := hl.below i him
      step with hs.first j i hjl hil as ⟨b, hb⟩
      have hdr : right.val.drop s.right.val = j :: right.val.drop (s.right.val + 1) := by
        rw [List.drop_eq_getElem_cons h2', hj]
      have hdl : left.val.drop s.left.val = i :: left.val.drop (s.left.val + 1) := by
        rw [List.drop_eq_getElem_cons h1', hi]
      have hrp := hr'.earlier.sublist (List.drop_sublist s.right.val right.val)
      have hlp := hl.earlier.sublist (List.drop_sublist s.left.val left.val)
      rw [hdr] at hrp
      rw [hdl] at hlp
      refine ⟨fun hbf => ⟨h1', fun y hy => ?_⟩, fun hbt => ⟨h2', fun y hy => ?_⟩⟩
      · have hnb : ¬ number j.val <
            number i.val := fun hc => by simp [hb.mpr hc] at hbf
        have hij : Earlier number i j := by
          rcases lt_or_eq_of_le (not_lt.mp hnb) with hlt | heq
          · exact .inl hlt
          · exact .inr ⟨heq, hlr i him j hjm⟩
        rw [← hi]
        rw [hdr] at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hij
        · exact hij.trans ((List.pairwise_cons.mp hrp).1 y hy)
      · have hji : Earlier number j i :=
          .inl (hb.mp (by simpa using hbt))
        rw [← hj]
        rw [hdl] at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hji
        · exact hji.trans ((List.pairwise_cons.mp hlp).1 y hy)
  unfold evaluation.sorting.merge_next
  step with hside as ⟨b, hbt, hbf⟩
  split_ifs with hb
  · obtain ⟨hi, hall⟩ := hbt hb
    step as ⟨x, hx⟩
    step with pushed_spec s.indices x (by have := h.rightLe; omega) as ⟨v, hv⟩
    step as ⟨l', hl'⟩
    have hdl : left.val.drop s.left.val = x :: left.val.drop l'.val := by
      rw [List.drop_eq_getElem_cons hi, hx, hl']
    have hlp := hl.earlier.sublist (List.drop_sublist s.left.val left.val)
    rw [hdl] at hlp
    refine ⟨h.next (s' := ⟨v, l', s.right⟩) (x := x) hv
      (by change s.left.val ≤ l'.val; omega) (le_refl _)
      (by change l'.val ≤ left.val.length; omega) h.rightLe ?_
      (.inl (by rw [hdl]; simp)) ?_, by omega⟩
    · simp only [hl', List.take_succ_eq_append_getElem hi, ← hx]
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    · rintro y (hy | hy)
      · exact (List.pairwise_cons.mp hlp).1 y hy
      · rw [hx]; exact hall y hy
  · obtain ⟨hj, hall⟩ := hbf (by simpa using hb)
    step as ⟨x, hx⟩
    step with pushed_spec s.indices x (by have := h.leftLe; omega) as ⟨v, hv⟩
    step as ⟨r', hr''⟩
    have hdr : right.val.drop s.right.val = x :: right.val.drop r'.val := by
      rw [List.drop_eq_getElem_cons hj, hx, hr'']
    have hrp := hr'.earlier.sublist (List.drop_sublist s.right.val right.val)
    rw [hdr] at hrp
    refine ⟨h.next (s' := ⟨v, s.left, r'⟩) (x := x) hv (le_refl _)
      (by change s.right.val ≤ r'.val; omega) h.leftLe
      (by change r'.val ≤ right.val.length; omega) ?_
      (.inr (by rw [hdr]; simp)) ?_, by omega⟩
    · simp only [hr'', List.take_succ_eq_append_getElem hj, ← hx]
      rw [List.append_assoc]
    · rintro y (hy | hy)
      · rw [hx]; exact hall y hy
      · exact (List.pairwise_cons.mp hrp).1 y hy

theorem merge_spec {sorting : evaluation.sorting.Sorting} {number : Nat → ℚ} {n : Nat}
    (hs : Sorts sorting number n)
    (left right : Slice Usize)
    (hl : InOrder number n left.val)
    (hr' : InOrder number n right.val)
    (hlr : ∀ a ∈ left.val, ∀ b ∈ right.val, a.val < b.val)
    (hmax : left.val.length + right.val.length ≤ Usize.max) :
    evaluation.sorting.merge sorting left right ⦃ r => r.val.Perm (left.val ++ right.val) ∧
      r.val.Pairwise (Earlier number) ⦄ := by
  unfold evaluation.sorting.merge evaluation.sorting.merge_loop
  apply loop.spec_decr_nat
    (measure := fun (s : evaluation.sorting.Merging) =>
      left.val.length + right.val.length - (s.left.val + s.right.val))
    (inv := fun s => Merges number left.val right.val s)
  · intro s h
    have h1 := h.leftLe
    have h2 := h.rightLe
    unfold evaluation.sorting.merge_loop.body
    dsimp only
    split_ifs with hc hc'
    · have hc1 : s.left.val < left.val.length := by scalar_tac
      step with merge_next_spec hs left right hl hr' hlr hmax h (.inl hc1)
        as ⟨s', hs', hn⟩
      exact ⟨hs', by omega⟩
    · have hc1 : s.right.val < right.val.length := by scalar_tac
      step with merge_next_spec hs left right hl hr' hlr hmax h (.inr hc1)
        as ⟨s', hs', hn⟩
      exact ⟨hs', by omega⟩
    · simp only [spec_ok]
      have e1 : s.left.val = left.val.length := by scalar_tac
      have e2 : s.right.val = right.val.length := by scalar_tac
      have hp := h.perm
      rw [e1, e2, List.take_length, List.take_length] at hp
      exact ⟨hp, h.earlier⟩
  · exact ⟨by simp, by simp, by simp, by simp, by simp⟩

/-- The run is in order, and has the indices from one up to another. -/
structure IsRun (number : Nat → ℚ) (low high : Nat) (run : List Usize) : Prop where
  le : low ≤ high
  perm : (run.map (·.val)).Perm (List.range' low (high - low))
  earlier : run.Pairwise (Earlier number)

theorem IsRun.mem {number : Nat → ℚ} {low high : Nat} {run : List Usize}
    (h : IsRun number low high run) {a : Usize} (ha : a ∈ run) : low ≤ a.val ∧ a.val < high := by
  have hm := h.perm.mem_iff.mp (List.mem_map_of_mem ha)
  rw [List.mem_range'_1] at hm
  have := h.le
  omega

theorem IsRun.length {number : Nat → ℚ} {low high : Nat} {run : List Usize}
    (h : IsRun number low high run) : run.length = high - low := by
  have := h.perm.length_eq
  rwa [List.length_map, List.length_range'] at this

/-- The runs are in order, and have the indices from one up to another, one after the other. -/
inductive Runs (number : Nat → ℚ) : Nat → Nat → List (alloc.vec.Vec Usize) → Prop
  | nil {low} : Runs number low low []
  | cons {low middle high run runs} : IsRun number low middle run.val →
      Runs number middle high runs → Runs number low high (run :: runs)

theorem Runs.snoc {number : Nat → ℚ} {low middle high : Nat} {runs : List (alloc.vec.Vec Usize)}
    {run : alloc.vec.Vec Usize} (h : Runs number low middle runs)
    (hr : IsRun number middle high run.val) : Runs number low high (runs ++ [run]) := by
  induction h with
  | nil => exact .cons hr .nil
  | cons h1 _ ih => exact .cons h1 (ih hr)

theorem Runs.le {number : Nat → ℚ} {low high : Nat} {runs : List (alloc.vec.Vec Usize)}
    (h : Runs number low high runs) : low ≤ high := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons h1 _ ih => exact h1.le.trans ih

theorem single_runs_spec (number : Nat → ℚ) (n : Usize) :
    evaluation.sorting.single_runs n ⦃ r => Runs number 0 n.val r.val ⦄ := by
  unfold evaluation.sorting.single_runs evaluation.sorting.single_runs_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) => n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val.length = q.2.val ∧
      Runs number 0 q.2.val q.1.val)
  · rintro ⟨runs, i⟩ ⟨hi, hl, h⟩
    simp only at hi hl h
    unfold evaluation.sorting.single_runs_loop.body
    dsimp only
    split_ifs with hc
    · have hz : (alloc.vec.Vec.new Usize).val.length < Usize.max := by simp; scalar_tac
      step with pushed_spec (alloc.vec.Vec.new Usize) i hz as ⟨run, hrun⟩
      step as ⟨runs', hruns⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, by simp [hruns, hl, hi'], ?_, by scalar_tac⟩
      rw [hruns, hi']
      refine h.snoc ⟨by omega, ?_, ?_⟩
      · rw [hrun]; simp
      · rw [hrun]; simp
    · simp only [spec_ok]
      have : i.val = n.val := by scalar_tac
      rw [← this]; exact h
  · exact ⟨by simp, by simp, by simpa using Runs.nil⟩

theorem merge_two_spec {sorting : evaluation.sorting.Sorting} {number : Nat → ℚ} {n : Nat}
    (hs : Sorts sorting number n) (hcap : n ≤ Usize.max) {low middle high : Nat}
    (left right : Slice Usize) (hl : IsRun number low middle left.val)
    (hr : IsRun number middle high right.val) (hh : high ≤ n) :
    evaluation.sorting.merge sorting left right ⦃ r => IsRun number low high r.val ⦄ := by
  have h1 := hl.le
  have h2 := hr.le
  have hlen1 := hl.length
  have hlen2 := hr.length
  refine spec_mono (merge_spec hs left right
    ⟨fun a ha => by have := hl.mem ha; omega, hl.earlier⟩
    ⟨fun a ha => by have := hr.mem ha; omega, hr.earlier⟩
    (fun a ha b hb => by have := hl.mem ha; have := hr.mem hb; omega) (by omega)) fun r hrr => ?_
  refine ⟨h1.trans h2, ?_, hrr.2⟩
  refine (hrr.1.map (·.val)).trans ?_
  rw [List.map_append]
  refine (hl.perm.append hr.perm).trans ?_
  have hsplit : high - low = (middle - low) + (high - middle) := by omega
  rw [hsplit, ← List.range'_append_1]
  have : low + (middle - low) = middle := by omega
  rw [this]

theorem empty_run {number : Nat → ℚ} {low : Nat} :
    IsRun number low low (Array.to_slice (Std.Array.empty Usize)).val := by
  have : (Std.Array.empty Usize).val = [] :=
    List.length_eq_zero_iff.mp (Std.Array.empty Usize).property
  exact ⟨Nat.le_refl _, by simp [this], by simp [this]⟩

theorem merge_run_spec {sorting : evaluation.sorting.Sorting} {number : Nat → ℚ} {n middle : Nat}
    (hs : Sorts sorting number n) (hcap : n ≤ Usize.max) (runs : Slice (alloc.vec.Vec Usize))
    (i : Usize) (hi : i.val < runs.val.length) (h : Runs number middle n (runs.val.drop i.val)) :
    evaluation.sorting.merge_run sorting runs i ⦃ r => ∃ next,
      IsRun number middle next r.val ∧ Runs number next n (runs.val.drop (i.val + 2)) ⦄ := by
  unfold evaluation.sorting.merge_run
  dsimp only
  step as ⟨left, hleft⟩
  rw [List.drop_eq_getElem_cons hi] at h
  cases h with
  | cons h1 h2 =>
    split_ifs with hone
    · have hlast : i.val + 1 = runs.val.length := by scalar_tac
      step as ⟨v, hv⟩
      simp only [lift, bind_ok]
      rw [List.drop_eq_nil_of_le (by omega)] at h2
      rw [List.drop_eq_nil_of_le (by omega)]
      cases h2
      refine spec_mono (merge_two_spec hs hcap (alloc.vec.Vec.deref v) _
        (by rw [deref_val, hv]; exact h1) empty_run (Nat.le_refl _)) fun r hr => ⟨_, hr, .nil⟩
    · have hmore : i.val + 1 < runs.val.length := by scalar_tac
      step as ⟨v, hv⟩
      step as ⟨i3, hi3⟩
      step as ⟨v1, hv1⟩
      rw [List.drop_eq_getElem_cons hmore] at h2
      cases h2 with
      | cons h3 h4 =>
        refine spec_mono (merge_two_spec hs hcap (alloc.vec.Vec.deref v) (alloc.vec.Vec.deref v1)
          (by rw [deref_val, hv]; exact h1) (by rw [deref_val, hv1]; simpa [hi3] using h3)
          h4.le) fun r hr => ⟨_, hr, h4⟩

theorem merge_runs_spec {sorting : evaluation.sorting.Sorting} {number : Nat → ℚ} {n : Nat}
    (hs : Sorts sorting number n) (hcap : n ≤ Usize.max) (runs : Slice (alloc.vec.Vec Usize))
    (h : Runs number 0 n runs.val) :
    evaluation.sorting.merge_runs sorting runs ⦃ r => Runs number 0 n r.val ∧
      2 * r.val.length ≤ runs.val.length + 1 ⦄ := by
  unfold evaluation.sorting.merge_runs evaluation.sorting.merge_runs_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) =>
      runs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ runs.val.length ∧
      (2 * q.1.val.length = q.2.val ∨
        (q.2.val = runs.val.length ∧ 2 * q.1.val.length = runs.val.length + 1)) ∧
      ∃ middle, Runs number 0 middle q.1.val ∧ Runs number middle n (runs.val.drop q.2.val))
  · rintro ⟨merged, i⟩ ⟨hi, hl, middle, hm, hrest⟩
    simp only at hi hl hm hrest
    unfold evaluation.sorting.merge_runs_loop.body
    dsimp only
    split_ifs with hc
    · have hlt : i.val < runs.val.length := by scalar_tac
      step with merge_run_spec hs hcap runs i hlt hrest as ⟨run, next, hrun, hnext⟩
      have hroom : merged.val.length < Usize.max := by scalar_tac
      step with pushed_spec merged run hroom as ⟨merged', hmerged⟩
      unfold evaluation.sorting.after_two
      step as ⟨left, hleft⟩
      split_ifs with htwo
      · simp only [bind_ok, spec_ok]
        have hle : runs.val.length ≤ i.val + 2 := by scalar_tac
        have hlm : merged'.val.length = merged.val.length + 1 := by simp [hmerged]
        refine ⟨by simp, ?_, ⟨next, ?_, ?_⟩, ?_⟩
        · have hrl : (Slice.len runs).val = runs.val.length := by simp
          omega
        · rw [hmerged]; exact hm.snoc hrun
        · rw [List.drop_eq_nil_of_le hle] at hnext
          rw [List.drop_eq_nil_of_le (by simp)]
          exact hnext
        · have hrl : (Slice.len runs).val = runs.val.length := by simp
          omega
      · step as ⟨i', hi'⟩
        have hlm : merged'.val.length = merged.val.length + 1 := by simp [hmerged]
        refine ⟨by scalar_tac, ?_, ⟨next, ?_, ?_⟩, by scalar_tac⟩
        · left
          omega
        · rw [hmerged]; exact hm.snoc hrun
        · rw [hi']; exact hnext
    · simp only [spec_ok]
      have : i.val = runs.val.length := by scalar_tac
      rw [List.drop_eq_nil_of_le (by omega)] at hrest
      cases hrest
      exact ⟨hm, by omega⟩
  · exact ⟨by simp, by simp, 0, by simpa using Runs.nil, by simpa using h⟩

/-- The indices of what is sorted, in order. -/
theorem sort_spec {sorting : evaluation.sorting.Sorting} {number : Nat → ℚ} {n : Nat}
    (hs : Sorts sorting number n) (hcap : n ≤ Usize.max) :
    evaluation.sorting.sort_indices sorting ⦃ r => (r.val.map (·.val)).Perm (List.range n) ∧
      r.val.Pairwise (Earlier number) ⦄ := by
  unfold evaluation.sorting.sort_indices
  have hcount := hs.count
  step with hcount as ⟨c, hc⟩
  step with single_runs_spec number c as ⟨runs, hruns⟩
  rw [hc] at hruns
  have hloop : evaluation.sorting.sort_indices_loop sorting runs ⦃ r =>
      Runs number 0 n r.val ∧ r.val.length ≤ 1 ⦄ := by
    unfold evaluation.sorting.sort_indices_loop
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Usize)) => q.val.length)
      (inv := fun q => Runs number 0 n q.val)
    · intro q hq
      unfold evaluation.sorting.sort_indices_loop.body
      dsimp only
      split_ifs with hc
      · step with merge_runs_spec hs hcap (alloc.vec.Vec.deref q) (by rw [deref_val]; exact hq)
          as ⟨q', hq', hlen⟩
        rw [deref_val] at hlen
        exact ⟨hq', by scalar_tac⟩
      · simp only [spec_ok]
        exact ⟨hq, by scalar_tac⟩
    · exact hruns
  step with hloop as ⟨r, hr, hlen⟩
  split_ifs with hone
  · step as ⟨v, hv⟩
    simp only [lift, bind_ok]
    obtain ⟨x, hx⟩ : ∃ x, r.val = [x] := List.length_eq_one_iff.mp (by scalar_tac)
    have hvx : v = x := by rw [hv]; simp [hx]
    rw [hx] at hr
    cases hr with
    | cons h1 h2 =>
      cases h2
      refine spec_mono (merge_two_spec hs hcap (alloc.vec.Vec.deref v) _
        (by rw [deref_val, hvx]; exact h1) empty_run (Nat.le_refl _)) fun r hr => ?_
      exact ⟨by simpa [List.range_eq_range'] using hr.perm, hr.earlier⟩
  · simp only [spec_ok]
    have hnil : r.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    rw [hnil] at hr
    cases hr
    simp

/-- The order in which the elements come. -/
theorem sort_indices_spec (descending : Bool) (keys : Slice Value) (hk : SortKeys keys.val)
    (ho : ¬ ∃ a ∈ keys.val.map val, ∃ b ∈ keys.val.map val, compareVals a b = none)
    (elements : List Element) (he : elements.length = keys.val.length) :
    evaluation.sorting.sort_indices (.Values descending keys) ⦃ r =>
      r.val.length = keys.val.length ∧ (∀ j ∈ r.val, j.val < keys.val.length) ∧
      r.val.map (pairAt elements keys.val) =
        ((keys.val.map val).zip (elements.map Specification.element)).foldl
          (fun sorted x => insertElement descending x sorted) [] ⦄ := by
  obtain ⟨rank, hr⟩ := hk.rank ho
  have hsorts : Sorts (.Values descending keys) (numberAt descending rank keys.val)
      keys.val.length := by
    refine ⟨by simp [evaluation.sorting.count], fun i j hi hj => ?_⟩
    unfold evaluation.sorting.is_first
    simp only
    step as ⟨vi, hvi⟩
    step as ⟨vj, hvj⟩
    have hki : keys.val[i.val]? = some vi := by rw [hvi]; exact List.getElem?_eq_getElem _
    have hkj : keys.val[j.val]? = some vj := by rw [hvj]; exact List.getElem?_eq_getElem _
    refine spec_mono (comes_first_spec descending hk (List.mem_of_getElem? hki)
      (List.mem_of_getElem? hkj)) fun b hb => ?_
    rw [hb, comesFirst_iff hr descending (List.mem_of_getElem? hki) (List.mem_of_getElem? hkj),
      ← numberAt_of hki, ← numberAt_of hkj]
  have hsorted := sort_spec hsorts keys.property
  refine spec_mono hsorted fun r hrr => ?_
  obtain ⟨h1, h2⟩ := hrr
  have hlen := h1.length_eq
  rw [List.length_map, List.length_range] at hlen
  refine ⟨hlen, fun j hj => List.mem_range.mp (h1.mem_iff.mp (List.mem_map_of_mem hj)), ?_⟩
  obtain ⟨l, hl1, hl2, hl3⟩ := foldIndices (descending := descending) hr he keys.property
    keys.val.length (Nat.le_refl _)
  have hperm : r.val.Perm l := by
    have hmap : (r.val.map (·.val)).Perm (l.map (·.val)) := h1.trans hl1.symm
    exact (List.map_perm_map_iff fun a b h => UScalar.eq_of_val_eq h).mp hmap
  rw [earlier_unique hperm h2 hl2, hl3, List.take_of_length_le (by simp [he])]

theorem pick_spec (elements : Slice Element) (indices : Slice Usize)
    (h : ∀ j ∈ indices.val, j.val < elements.val.length) :
    evaluation.lists.pick elements indices ⦃ r =>
      r.val.map some = indices.val.map fun j => elements.val[j.val]? ⦄ := by
  have hmax : indices.val.length ≤ Usize.max := indices.property
  have hloop := build_loop_spec (Slice.len indices)
    (fun a k => do
      let i1 ← Slice.index_usize indices k
      evaluation.lists.append_element a elements i1)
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
    (fun a k => evaluation.lists.pick_loop.body elements indices a k)
    (fun a k => by simp only [evaluation.lists.pick_loop.body, Std.bind_assoc])
  unfold evaluation.lists.pick evaluation.lists.pick_loop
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
    evaluation.lists.pick elements indices ⦃ r =>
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
    evaluation.lists.sorted descending elements keys ⦃ o =>
      out o = sortOut descending (elements.val.map Specification.element) (keys.val.map val) ∧
      (o = .Veto .NoOrdering ∨ ∃ r : alloc.vec.Vec Element, o = .Value (.List r) ∧
        (∀ e ∈ r.val, e ∈ elements.val) ∧ r.val.length = elements.val.length) ⦄ := by
  unfold evaluation.lists.sorted
  step with have_order_spec keys hk as ⟨b, hb⟩
  split_ifs with h
  · step with sort_indices_spec descending keys hk (hb.mp h) elements.val hl.symm as ⟨v, hv1, hv2, hv3⟩
    step with sorted_elements_spec descending elements keys hl (indices := alloc.vec.Vec.deref v)
      (by simpa using hv2) (by simpa using hv1) (by simpa using hv3) as ⟨r, hr1, hr2, hr3⟩
    refine ⟨?_, .inr ⟨r, rfl, hr1, hr2⟩⟩
    rw [sortOut, ite_eq_right (hb.mp h), ← hr3]
    rfl
  · unfold evaluation.outcomes.veto
    rw [spec_ok]
    refine ⟨?_, .inl rfl⟩
    rw [sortOut, ite_eq_left (not_not.mp fun hn => h (hb.mpr hn))]
    rfl

end Lemma.Proofs
