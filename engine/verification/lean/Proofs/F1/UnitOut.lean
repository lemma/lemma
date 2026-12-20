module
public import Proofs.F1.Units
public import Proofs.Steps.ListsCells

/-! `unit_product`, `sizes_of` and `unit_out` of `engine/src/core/eval/units.rs`
(`Ir.unitProduct`, `Ir.unitOut`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.F1

open Lemma.Ir

theorem mapM_numOf_iff : ∀ {xs : List Value} {qs : List ℚ},
    xs.mapM numOf = some qs ↔ List.Forall₂ (fun x q => numOf x = some q) xs qs
  | [], qs => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq]
    constructor
    · rintro rfl; exact .nil
    · intro h; exact (List.forall₂_nil_left_iff.mp h).symm
  | x :: xs, qs => by
    cases hx : numOf x with
    | none =>
      simp only [List.mapM_cons, hx]
      constructor
      · intro h; simp at h
      · intro h
        obtain ⟨a, b, hab, _, _⟩ := List.forall₂_cons_left_iff.mp h
        simp [hx] at hab
    | some q =>
      simp only [List.mapM_cons, hx]
      cases hr : xs.mapM numOf with
      | none =>
        constructor
        · intro h; simp at h
        · intro h
          obtain ⟨a, b, hab, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp h
          have := (mapM_numOf_iff (xs := xs) (qs := b)).mpr hrest
          simp [hr] at this
      | some qs' =>
        have ih := (mapM_numOf_iff (xs := xs) (qs := qs')).mp hr
        constructor
        · intro h
          have : q :: qs' = qs := by simpa using h
          subst this
          exact .cons hx ih
        · intro h
          obtain ⟨a, b, hab, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp h
          have e1 : a = q := by rw [hx] at hab; exact (Option.some.inj hab).symm
          subst e1
          have e2 : b = qs' := by
            have := (mapM_numOf_iff (xs := xs) (qs := b)).mpr hrest
            rw [hr] at this
            exact (Option.some.inj this).symm
          subst e2
          simp

/-- The sizes of units that values are: as many as the units, each greater than zero. -/
noncomputable def qsOf (xs : List Value) (count : Nat) : Option (List ℚ) :=
  (xs.mapM numOf).bind fun qs => if qs.length = count ∧ ∀ q ∈ qs, 0 < q then some qs else none

theorem forall₂_and_iff {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {m : List β},
    List.Forall₂ (fun a b => R a b ∧ S a b) l m ↔ List.Forall₂ R l m ∧ List.Forall₂ S l m
  | [], m => by
    constructor
    · intro h; have := List.forall₂_nil_left_iff.mp h; subst this; exact ⟨.nil, .nil⟩
    · rintro ⟨h1, _⟩; have := List.forall₂_nil_left_iff.mp h1; subst this; exact .nil
  | a :: l, m => by
    constructor
    · intro h
      obtain ⟨b, m', hab, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp h
      have ih := forall₂_and_iff.mp hrest
      exact ⟨.cons hab.1 ih.1, .cons hab.2 ih.2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨b, m', hab, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp h1
      obtain ⟨b2, m2, hab2, hrest2, he⟩ := List.forall₂_cons_left_iff.mp h2
      have e1 : b2 = b := (List.cons.inj he).1.symm
      have e2 : m2 = m' := (List.cons.inj he).2.symm
      subst e1 e2
      exact .cons ⟨hab, hab2⟩ (forall₂_and_iff.mpr ⟨hrest, hrest2⟩)

theorem forall₂_pos {R : Value → ℚ → Prop} {xs : List Value} {qs : List ℚ}
    (h : List.Forall₂ R xs qs) (hp : ∀ q ∈ qs, 0 < q) :
    List.Forall₂ (fun (_ : Value) (q : ℚ) => 0 < q) xs qs := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (hp _ (by simp)) (ih (fun q hq => hp q (by simp [hq])))

theorem pos_of_forall₂ {xs : List Value} {qs : List ℚ}
    (h : List.Forall₂ (fun (_ : Value) (q : ℚ) => 0 < q) xs qs) : ∀ q ∈ qs, 0 < q := by
  induction h with
  | nil => simp
  | cons hq _ ih =>
    intro q hq'
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact hq
    · exact ih q hq'

theorem qsOf_eq_some {xs : List Value} {count : Nat} {qs : List ℚ} :
    qsOf xs count = some qs ↔
      List.Forall₂ (fun x q => numOf x = some q ∧ 0 < q) xs qs ∧ qs.length = count := by
  unfold qsOf
  constructor
  · intro h
    cases hm : xs.mapM numOf with
    | none => simp [hm] at h
    | some qs' =>
      simp only [hm, Option.bind_some] at h
      by_cases hc : qs'.length = count ∧ ∀ q ∈ qs', 0 < q
      · have h' : qs' = qs := by simp [hc] at h; exact h.2
        subst h'
        exact ⟨forall₂_and_iff.mpr ⟨mapM_numOf_iff.mp hm, forall₂_pos (mapM_numOf_iff.mp hm) hc.2⟩, hc.1⟩
      · simp [hc] at h
  · rintro ⟨h1, h2⟩
    have h1' := forall₂_and_iff.mp h1
    rw [mapM_numOf_iff.mpr h1'.1]
    have hp := pos_of_forall₂ h1'.2
    have hc : qs.length = count ∧ ∀ q ∈ qs, 0 < q := ⟨h2, hp⟩
    show (if qs.length = count ∧ ∀ q ∈ qs, 0 < q then some qs else none) = some qs
    split_ifs
    rfl

/-- The loop of `unit_product`. -/
theorem unit_product_loop_spec (sizes : Slice math.rationals.Rational) (exps : Slice I64)
    (qs : List ℚ) (ks : List Int)
    (hs : List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
      Rational.Valid r ∧ Rational.toQ r = q ∧ q ≠ 0) sizes.val qs)
    (he : exps.val.map (·.val) = ks) (hlen : qs.length = ks.length)
    (target : Except (Op × Cause) ℚ) (acc : math.rationals.Rational)
    (failed : Option ir.syntax.Op) (i : Usize) (hi : i.val ≤ qs.length)
    (hacc : Rational.Valid acc)
    (hinv : match failed with
      | none => unitProduct (Rational.toQ acc) ((qs.zip ks).drop i.val) = target
      | some op => target = .error (opIr op, .beyondExact)) :
    eval.units.unit_product_loop sizes exps acc failed i ⦃ r =>
      match r.2 with
      | none => Rational.Valid r.1 ∧ target = .ok (Rational.toQ r.1)
      | some op => target = .error (opIr op, .beyondExact) ⦄ := by
  have hsl := hs.length_eq
  have hel : exps.val.length = ks.length := by simpa using congrArg List.length he
  unfold eval.units.unit_product_loop
  apply loop.spec_decr_nat
    (measure := fun (q : math.rationals.Rational × Option ir.syntax.Op × Usize) =>
      qs.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ qs.length ∧ Rational.Valid q.1 ∧
      match q.2.1 with
      | none => unitProduct (Rational.toQ q.1) ((qs.zip ks).drop q.2.2.val) = target
      | some op => target = .error (opIr op, .beyondExact))
  · rintro ⟨a, f, j⟩ ⟨hj, ha, hf⟩
    simp only at hj ha hf ⊢
    unfold eval.units.unit_product_loop.body
    rcases f with _ | op
    · simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hl1 := Slice.len_val sizes
      by_cases hlt : j.val < qs.length
      · have hjl : j < Slice.len sizes := by scalar_tac
        simp only [hjl, ↓reduceIte]
        have hjs : j.val < sizes.val.length := by omega
        have hjk : j.val < ks.length := by omega
        obtain ⟨rj, hrj⟩ : ∃ x, sizes.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjs⟩
        obtain ⟨qj, hqj⟩ : ∃ x, qs[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
        obtain ⟨kj, hkj⟩ : ∃ x, exps.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hrep := forall₂_getElem?' hs hrj hqj
        have hk : ks[j.val]? = some kj.val := by
          rw [← he]; simp [hkj]
        have ixs : Slice.index_usize sizes j = ok rj := by simp [Slice.index_usize, hrj]
        have ixe : Slice.index_usize exps j = ok kj := by simp [Slice.index_usize, hkj]
        simp only [ixs, ixe, bind_ok]
        obtain ⟨r1, hr1, hr1v, hr1q⟩ := rationals_from_i64_ok kj
        rw [hr1]
        simp only [bind_ok]
        have hz : Rational.toQ rj ≠ 0 ∨ 0 ≤ kj.val := Or.inl (by rw [hrep.2.1]; exact hrep.2.2)
        obtain ⟨x, hx, hxi⟩ := rationals_power_ok hrep.1 hr1v hr1q hz
        rw [hx]
        simp only [bind_ok]
        have hz : (qs.zip ks)[j.val]? = some (qj, kj.val) := by
          simp [List.getElem?_zip_eq_some, hqj, hk]
        have hdrop : (qs.zip ks).drop j.val = (qj, kj.val) :: (qs.zip ks).drop (j.val + 1) := by
          obtain ⟨hlt', hget⟩ := List.getElem?_eq_some_iff.mp hz
          rw [List.drop_eq_getElem_cons hlt', hget]
        rw [hdrop] at hf
        simp only [unitProduct] at hf
        have hq0 : qj = Rational.toQ rj := hrep.2.1.symm
        subst hq0
        cases x with
        | TooLarge =>
          have hnf : ¬ Fits (Rational.toQ rj ^ kj.val) := hxi
          simp only [hnf, ↓reduceIte] at hf
          simp only [bind_ok]
          step as ⟨j1, hj1⟩
          have hj1v : j1.val = j.val + 1 := by scalar_tac
          refine ⟨by omega, ha, ?_, by omega⟩
          simpa [opIr] using hf.symm
        | Value p =>
          obtain ⟨hpv, hpq, hpf⟩ := hxi
          obtain ⟨e1, he1, he1i⟩ := rationals_multiply_ok ha hpv
          simp only [he1, bind_ok]
          have hf1 : Fits (Rational.toQ rj ^ kj.val) := hpf
          simp only [hf1, ↓reduceIte] at hf
          cases e1 with
          | TooLarge =>
            have hnf : ¬ Fits (Rational.toQ a * Rational.toQ p) := he1i
            rw [hpq] at hnf
            simp only [hnf, ↓reduceIte] at hf
            step as ⟨j1, hj1⟩
            have hj1v : j1.val = j.val + 1 := by scalar_tac
            refine ⟨by omega, ha, ?_, by omega⟩
            simpa [opIr] using hf.symm
          | Value nx =>
            obtain ⟨hnv, hnq, hnf⟩ := he1i
            rw [hpq] at hnf hnq
            simp only [hnf, ↓reduceIte] at hf
            step as ⟨j1, hj1⟩
            have hj1v : j1.val = j.val + 1 := by scalar_tac
            refine ⟨by omega, hnv, ?_, by omega⟩
            rw [hj1v, hnq]
            exact hf
      · have hjl : ¬ j < Slice.len sizes := by scalar_tac
        simp only [hjl, ↓reduceIte, spec_ok]
        have hd : (qs.zip ks).drop j.val = [] := List.drop_of_length_le (by simp; omega)
        rw [hd] at hf
        refine ⟨ha, ?_⟩
        rw [← hf]
        simp [unitProduct]
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact hf
  · exact ⟨hi, hacc, hinv⟩

theorem qsOf_none_of_bad {xs : List Value} {count : Nat} {j : Nat} {x : Value}
    (hx : xs[j]? = some x) (hbad : numOf x = none ∨ ∃ q, numOf x = some q ∧ ¬ 0 < q) :
    qsOf xs count = none := by
  cases h : qsOf xs count with
  | none => rfl
  | some qs =>
    exfalso
    obtain ⟨h1, _⟩ := qsOf_eq_some.mp h
    have hl := h1.length_eq
    obtain ⟨q, hq⟩ : ∃ q, qs[j]? = some q :=
      ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp hx).1; omega)⟩
    obtain ⟨hn, hp⟩ := forall₂_getElem?' h1 hx hq
    rcases hbad with hb | ⟨q', hq', hnp⟩
    · rw [hb] at hn; simp at hn
    · rw [hq'] at hn
      have : q' = q := Option.some.inj hn
      exact hnp (this ▸ hp)

theorem unit_product_spec (sizes : Slice math.rationals.Rational) (exps : Slice I64)
    (qs : List ℚ) (ks : List Int)
    (hs : List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
      Rational.Valid r ∧ Rational.toQ r = q ∧ q ≠ 0) sizes.val qs)
    (he : exps.val.map (·.val) = ks) (hlen : qs.length = ks.length)
    (acc : math.rationals.Rational) (hacc : Rational.Valid acc) :
    eval.units.unit_product acc sizes exps ⦃ p =>
      match p with
      | .Done r => Rational.Valid r ∧ unitProduct (Rational.toQ acc) (qs.zip ks) = .ok (Rational.toQ r)
      | .Fails op => unitProduct (Rational.toQ acc) (qs.zip ks) = .error (opIr op, .beyondExact) ⦄ := by
  unfold eval.units.unit_product
  step with unit_product_loop_spec sizes exps qs ks hs he hlen (unitProduct (Rational.toQ acc) (qs.zip ks))
    acc none 0#usize (by simp) hacc (by simp) as ⟨acc1, failed, hr⟩
  cases failed with
  | none =>
    simp only [spec_ok]
    exact ⟨hr.1, hr.2⟩
  | some op =>
    simp only [spec_ok]
    exact hr

/-- The loop of `sizes_of`; in every state the sizes are at most the values read (a size is pushed
only with the read of its value). -/
theorem sizes_of_loop_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : Slice Usize}
    {xs : List Value} (hvs : ValuesRep nodes heap vs xs) (count : Usize)
    (sizes : alloc.vec.Vec math.rationals.Rational) (ok1 : Bool) (i : Usize)
    (hi : i.val ≤ xs.length) (hsz : sizes.val.length ≤ i.val)
    (hok : ok1 = true → vs.val.length = count.val ∧ ∃ qs,
      List.Forall₂ (fun x q => numOf x = some q ∧ 0 < q) (xs.take i.val) qs ∧
      List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
        Rational.Valid r ∧ Rational.toQ r = q ∧ 0 < q) sizes.val qs)
    (hbad : ok1 = false → qsOf xs count.val = none) :
    eval.units.sizes_of_loop heap vs sizes ok1 i ⦃ r =>
      (r.2 = true → ∃ qs, qsOf xs count.val = some qs ∧
        List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
          Rational.Valid r ∧ Rational.toQ r = q ∧ 0 < q) r.1.val qs) ∧
      (r.2 = false → qsOf xs count.val = none) ∧ r.1.val.length ≤ xs.length ⦄ := by
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
  unfold eval.units.sizes_of_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec math.rationals.Rational × Bool × Usize) =>
      xs.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ xs.length ∧ q.1.val.length ≤ q.2.2.val ∧
      (q.2.1 = true → vs.val.length = count.val ∧ ∃ qs,
        List.Forall₂ (fun x q => numOf x = some q ∧ 0 < q) (xs.take q.2.2.val) qs ∧
        List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
          Rational.Valid r ∧ Rational.toQ r = q ∧ 0 < q) q.1.val qs) ∧
      (q.2.1 = false → qsOf xs count.val = none))
  · rintro ⟨w, o, j⟩ ⟨hj, hwj, hok', hbad'⟩
    simp only at hj hwj hok' hbad' ⊢
    unfold eval.units.sizes_of_loop.body
    have hl1 := Slice.len_val vs
    cases o with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨(fun h => absurd h (by simp)), fun _ => hbad' rfl, by omega⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hcount, qs, hq1, hq2⟩ := hok' rfl
      by_cases hlt : j.val < xs.length
      · have hjl : j < Slice.len vs := by scalar_tac
        simp only [hjl, ↓reduceIte]
        have hjv : j.val < vs.val.length := by omega
        obtain ⟨a, ha⟩ : ∃ a, vs.val[j.val]? = some a := ⟨_, List.getElem?_eq_getElem hjv⟩
        obtain ⟨x, hx⟩ : ∃ x, xs[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
        have hrep : ValueRep nodes heap a.val x :=
          forall₂_getElem?' hvs (by simp [ha]) hx
        have ixa : Slice.index_usize vs j = ok a := by simp [Slice.index_usize, ha]
        simp only [ixa, bind_ok]
        have hqlen := hq1.length_eq
        have htake : xs.take (j.val + 1) = xs.take j.val ++ [x] := by
          rw [List.take_add_one, hx]; simp
        step with num_of_spec hrep as ⟨o1, ho1⟩
        cases hn : numOf x with
        | none =>
          rw [hn] at ho1
          subst ho1
          simp only [bind_ok]
          step as ⟨j1, hj1⟩
          have hj1v : j1.val = j.val + 1 := by scalar_tac
          refine ⟨by omega, by omega, (fun h => absurd h (by simp)), fun _ => qsOf_none_of_bad hx (Or.inl hn), by omega⟩
        | some q =>
          rw [hn] at ho1
          obtain ⟨r', rfl, hrv, hrq⟩ := ho1
          obtain ⟨z, hz, hzb⟩ := rationals_is_zero_ok hrv.wf
          obtain ⟨ng, hng, hngb⟩ := rationals_is_negative_ok hrv.wf
          simp only [hz, bind_ok]
          by_cases hz' : z = true
          · simp only [hz', ↓reduceIte]
            have hq0 : ¬ 0 < q := by
              have := hzb.mp hz'; rw [hrq] at this; rw [this]; exact lt_irrefl 0
            step as ⟨j1, hj1⟩
            have hj1v : j1.val = j.val + 1 := by scalar_tac
            refine ⟨by omega, by omega, (fun h => absurd h (by simp)), fun _ => qsOf_none_of_bad hx (Or.inr ⟨q, hn, hq0⟩), by omega⟩
          · simp only [hz', Bool.false_eq_true, ↓reduceIte, hng, bind_ok]
            by_cases hng' : ng = true
            · simp only [hng', ↓reduceIte]
              have hq0 : ¬ 0 < q := by
                have := hngb.mp hng'; rw [hrq] at this; exact not_lt.mpr this.le
              step as ⟨j1, hj1⟩
              have hj1v : j1.val = j.val + 1 := by scalar_tac
              refine ⟨by omega, by omega, (fun h => absurd h (by simp)), fun _ => qsOf_none_of_bad hx (Or.inr ⟨q, hn, hq0⟩), by omega⟩
            · simp only [hng', Bool.false_eq_true, ↓reduceIte]
              have hqpos : 0 < q := by
                rcases lt_trichotomy 0 q with h | h | h
                · exact h
                · exact absurd (hzb.mpr (by rw [hrq]; exact h.symm)) hz'
                · exact absurd (hngb.mpr (by rw [hrq]; exact h)) hng'
              have hwl : w.val.length = qs.length := by
                have := hq2.length_eq; exact this
              have hql : qs.length = j.val := by
                have := hq1.length_eq
                simp only [List.length_take] at this
                omega
              have hbd : w.val.length < Usize.max := by
                have := vs.property; omega
              step as ⟨w1, hw1⟩
              step as ⟨j1, hj1⟩
              have hj1v : j1.val = j.val + 1 := by scalar_tac
              refine ⟨by omega, by simp [hw1]; omega, fun _ => ⟨hcount, qs ++ [q], ?_, ?_⟩,
                (fun h => absurd h (by simp)), by omega⟩
              · rw [hj1v, htake]
                exact Lemma.Ir.AbsStep.f2_append_one hq1 ⟨hn, hqpos⟩
              · rw [hw1]
                exact Lemma.Ir.AbsStep.f2_append_one hq2 ⟨hrv, hrq, hqpos⟩
      · have hjl : ¬ j < Slice.len vs := by scalar_tac
        simp only [hjl, ↓reduceIte, spec_ok]
        have hjn : j.val = xs.length := by omega
        refine ⟨fun _ => ⟨qs, ?_, hq2⟩, (fun h => absurd h (by simp)), by omega⟩
        rw [qsOf_eq_some]
        rw [hjn, List.take_length] at hq1
        have hql := hq1.length_eq
        exact ⟨hq1, by omega⟩
  · exact ⟨hi, hsz, hok, hbad⟩

theorem sizes_of_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : Slice Usize}
    {xs : List Value} (hvs : ValuesRep nodes heap vs xs) (count : Usize) :
    eval.units.sizes_of heap vs count ⦃ r =>
      match qsOf xs count.val, r with
      | none, none => True
      | some qs, some sizes => List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
          Rational.Valid r ∧ Rational.toQ r = q ∧ 0 < q) sizes.val qs
      | _, _ => False ⦄ := by
  have hlen := hvs.length_eq
  simp only [List.length_map] at hlen
  unfold eval.units.sizes_of
  have hl1 := Slice.len_val vs
  step with sizes_of_loop_spec hvs count (alloc.vec.Vec.new math.rationals.Rational)
    (decide (Slice.len vs = count)) 0#usize (by simp) (by simp [alloc.vec.Vec.new]) (by
      intro h
      have : Slice.len vs = count := by simpa using h
      refine ⟨by have := congrArg UScalar.val this; simpa [Slice.len_val] using this, [], by simp, by simp [alloc.vec.Vec.new]⟩) (by
      intro h
      have hne : ¬ Slice.len vs = count := by simpa using h
      cases hq : qsOf xs count.val with
      | none => rfl
      | some qs =>
        exfalso
        obtain ⟨h1, h2⟩ := qsOf_eq_some.mp hq
        have := h1.length_eq
        have hsl : vs.length = vs.val.length := rfl
        apply hne
        apply UScalar.eq_of_val_eq
        omega) as ⟨sizes, ok1, hr1, hr2, _⟩
  cases ok1 with
  | true =>
    obtain ⟨qs, hq, hrep⟩ := hr1 rfl
    simp only [↓reduceIte, spec_ok, hq]
    exact hrep
  | false =>
    have := hr2 rfl
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, this]

theorem unitOut_eq (c : Ctx) (Φ : Frame) (names : List (Nat × Nat)) (es : List Int) (d : Dimension)
    (xs : List Value) :
    unitOut c Φ names es d xs = (qsOf xs names.length).bind fun qs =>
      match unitProduct 1 (qs.zip es) with
      | .ok p => some (.val (.amt p (.dimension d)))
      | .error e => some (c.raise Φ (e.2.requirement e.1 xs)) := by
  unfold unitOut qsOf
  cases hm : xs.mapM numOf with
  | none => rfl
  | some qs =>
    simp only [Option.bind_some]
    split_ifs <;> rfl

/-- The product of the sizes of units to their exponents, as an amount. -/
theorem unit_out_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hp : ProgramRep ctx.program c.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (hW : WfProgram ctx.program)
    (hwf : WfHeap ctx.program.exprs.nodes.val heap) (hsm : CellsSmall heap)
    (hroom : heap.cells.val.length + 4 ≤ Usize.max) {frame : Usize} {Φ : Frame}
    (hfr : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    {exps : Slice I64} {dim : Slice (Usize × I64)} {vs : Slice Usize} {xs : List Value}
    {es : List Int} {d : Dimension} {names : List (Nat × Nat)}
    (hexps : exps.val.map (·.val) = es) (hdim : DimListRep dim.val d)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs)
    (hnames : names.length = es.length) :
    eval.units.unit_out ctx heap frame exps dim vs ⦃ r =>
      Lists.Grew ctx.program.exprs.nodes.val heap r.2 3 ∧
        OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (unitOut c Φ names es d xs) ⦄ := by
  have hel : exps.val.length = es.length := by simpa using congrArg List.length hexps
  unfold eval.units.unit_out
  rw [unitOut_eq]
  have hl := Slice.len_val exps
  step with sizes_of_spec hvs (Slice.len exps) as ⟨o, ho⟩
  have hcount : (Slice.len exps).val = names.length := by
    have := Slice.len_val exps
    have hsl : exps.length = exps.val.length := rfl
    simp only [hnames]; omega
  rw [hcount] at ho
  cases hq : qsOf xs names.length with
  | none =>
    rw [hq] at ho
    cases o with
    | none => simp only [spec_ok]; exact ⟨(Lists.Grew.refl hwf).mono (by omega), trivial⟩
    | some _ => exact ho.elim
  | some qs =>
    rw [hq] at ho
    cases o with
    | none => exact ho.elim
    | some sizes =>
      simp only [Option.bind_some]
      obtain ⟨hqf, hql⟩ := qsOf_eq_some.mp hq
      have hqs := hqf
      obtain ⟨r1, hr1, hr1v, hr1q⟩ := rationals_one_ok
      rw [hr1]
      simp only [bind_ok]
      have hsz : List.Forall₂ (fun (r : math.rationals.Rational) (q : ℚ) =>
          Rational.Valid r ∧ Rational.toQ r = q ∧ q ≠ 0) (alloc.vec.Vec.deref sizes).val qs := by
        rw [Lemma.Proofs.deref_val]
        exact ho.imp (fun r q h => ⟨h.1, h.2.1, ne_of_gt h.2.2⟩)
      have hqe : qs.length = es.length := by omega
      step with unit_product_spec (alloc.vec.Vec.deref sizes) exps qs es hsz hexps hqe r1 hr1v as ⟨pr, hpr⟩
      cases pr with
      | Done p1 =>
        obtain ⟨hp1v, hp1e⟩ := hpr
        rw [hr1q] at hp1e
        have hmeas : HeapSpec.MeasDraftRep (.Dimension dim) (.dimension d) := hdim
        obtain ⟨⟨i, heap1⟩, hint, hg, hrv⟩ := s1_spec_exists (Lists.amount_spec heap p1
          (.Dimension dim) _ (.dimension d) hwf (by omega) hp1v rfl hmeas)
        simp only at hg hrv
        simp only
        rw [HeapSpec.number_draft_eq, bind_ok, hint, hp1e]
        simp only [bind_ok]
        refine (spec_ok _).2 ?_
        exact ⟨hg.mono (by omega), OutcomeRep.val hrv⟩
      | Fails op =>
        rw [hr1q] at hpr
        rw [hpr]
        have hreq : Lists.RequirementRep ctx.program.exprs.nodes.val heap
            (eval.heap.Requirement.WithinExactLimit op)
            (Cause.beyondExact.requirement (opIr op) xs) := rfl
        step with s1_raise hp hT rfl hwf hW.1 (by omega) hsm hfr hreq
          (by simp [Cause.requirement, HeapSpec.ReqSmall, HeapSpec.reqValueLens])
          as ⟨o2, heap2, h1, h2, h3, h4, h5⟩
        exact ⟨⟨h1, h2, h3, fun _ => h4⟩, h5⟩

end Lemma.Link.F1
