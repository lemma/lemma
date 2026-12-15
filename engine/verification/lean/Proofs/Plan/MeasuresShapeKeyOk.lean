module
public import Proofs.Plan.MeasuresShapeParts
public import Proofs.Plan.MeasuresShapeLoops

/-! `key_ok` of `engine/src/core/plan/measures.rs` decides `Program.KeyOk` (package PM-A). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

/-- What the loops of `key_ok` check at the index `i` of a key. -/
def KeyAtOk (D : Definition) (i : Nat) : Prop :=
  ∀ x, D.key[i]? = some x → (D.member x).isSome = true ∧
    ∀ k, i + 1 ≤ k → k < D.key.length → D.key[k]? ≠ some x

theorem keyAtOk_iff (D : Definition) :
    (∀ j, 0 ≤ j → j < D.key.length → KeyAtOk D j) ↔
      D.key.Nodup ∧ ∀ k ∈ D.key, (D.member k).isSome = true := by
  constructor
  · intro h
    refine ⟨List.nodup_iff_getElem?_ne_getElem?.mpr fun i j hij hj hEq => ?_, fun k hk => ?_⟩
    · have hi : i < D.key.length := by omega
      have h1 := (h i (Nat.zero_le _) hi) D.key[i] (List.getElem?_eq_getElem hi)
      exact h1.2 j (by omega) hj (by rw [← hEq]; exact List.getElem?_eq_getElem hi)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
      exact ((h i (Nat.zero_le _) hi) D.key[i] (List.getElem?_eq_getElem hi)).1
  · rintro ⟨hn, hm⟩ j _ hj x hx
    have hxm : x ∈ D.key := List.mem_of_getElem? hx
    refine ⟨hm x hxm, fun k hk hk2 hEq => ?_⟩
    have := List.nodup_iff_getElem?_ne_getElem?.mp hn j k (by omega) hk2
    exact this (by rw [hx, hEq])

theorem key_ok_spec {nodes : List ir.program.Node} {d : ir.program.Definition} {D : Definition}
    (hD : DefRep nodes d D) :
    plan.measures.key_ok d ⦃ b => b = true ↔ Program.KeyOk D ⦄ := by
  unfold plan.measures.key_ok plan.measures.key_ok_loop0
  have hkey : List.Forall₂ NatRep d.key.val D.key := hD.2.1
  have hlen : d.key.val.length = D.key.length := hkey.length_eq
  have hmax : d.key.val.length ≤ Usize.max := d.key.property
  have h := scan_all_fin_spec (n := d.key.val.length) (fun b => (d, b))
    (fun fl i => plan.measures.key_ok_loop0.body d fl i)
    (fun i => do
      let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) d.key i
      let o ← plan.measures.find_member d i2
      let j ← i + 1#usize
      plan.measures.key_ok_loop0_loop0 d.key (core.option.Option.is_some o) i j)
    (P := KeyAtOk D) ?_ ?_ true 0#usize (by simp) hmax
  · refine spec_bind h ?_
    rintro ⟨def1, ok1⟩ ⟨b, hb1, hb2⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hb1
    subst h2
    rw [h1]
    have hA : ok1 = true ↔ D.key.Nodup ∧ ∀ k ∈ D.key, (D.member k).isSome = true := by
      rw [← keyAtOk_iff, hb2, ← hlen]
      simp
    cases hok : ok1
    · change (if false = true then _ else _) ⦃ _ ⦄
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine iff_of_false (by simp) fun hK => ?_
      have := hA.mpr ⟨hK.1, hK.2.1⟩
      simp [hok] at this
    · change (if true = true then _ else _) ⦃ _ ⦄
      simp only [↓reduceIte]
      have hAK := hA.mp hok
      step as ⟨e, he⟩
      cases e with
      | true =>
        simp only [ite_true, spec_ok]
        have hnil : D.key = [] := by
          have : d.key.val.length = 0 := by simpa using he.symm
          exact List.eq_nil_of_length_eq_zero (by omega)
        exact iff_of_true trivial ⟨hAK.1, hAK.2, fun hne => absurd hnil hne⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hne : D.key ≠ [] := by
          intro hnil
          have : d.key.val.length = 0 := by rw [hlen, hnil]; rfl
          simp [this] at he
        step with (key_parts_spec hD) as ⟨o, ho⟩
        cases o with
        | none =>
          simp only [spec_ok]
          refine iff_of_false (by simp) fun hK => ?_
          obtain ⟨ps, hps, -⟩ := hK.2.2 hne
          rw [ho] at hps
          simp at hps
        | some v =>
          obtain ⟨ps, hps, hR⟩ := ho
          step with (only_last_range_spec (alloc.vec.Vec.deref v) ps (by simpa using hR)) as ⟨c, hc⟩
          rw [hc]
          constructor
          · intro hall
            exact ⟨hAK.1, hAK.2, fun _ => ⟨ps, hps, hall⟩⟩
          · intro hK
            obtain ⟨ps', hps', hall⟩ := hK.2.2 hne
            rw [hps] at hps'
            obtain rfl := Option.some.inj hps'
            exact hall
  · intro fl i hi
    unfold plan.measures.key_ok_loop0.body
    cases fl
    · simp
    · by_cases hlt : i.val < d.key.val.length
      · have hlt' : i < alloc.vec.Vec.len d.key := by simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
      · have hlt' : ¬ i < alloc.vec.Vec.len d.key := by simpa [UScalar.lt_equiv] using hlt
        simp [hlt, hlt']
  · intro i hi
    have hlt : i.val < d.key.val.length := hi
    have hiD : i.val < D.key.length := by omega
    step as ⟨i2, hi2⟩
    obtain ⟨b, hb, hbR⟩ := meas_forall₂_getElem?' hkey i.val i2
      (by rw [List.getElem?_eq_getElem hlt, hi2])
    have hi2v : i2.val = b := hbR.1
    step with (find_member_rep hD i2) as ⟨o, ho⟩
    step as ⟨j, hj⟩
    have hin := scan_all_spec (n := d.key.val.length) hmax
      (fun fl k => plan.measures.key_ok_loop0_loop0.body d.key i fl k)
      (fun k => do
        let i2' ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) d.key i
        let i3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) d.key k
        ok (i2' != i3))
      (P := fun k => D.key[i.val]? ≠ D.key[k]?) ?_ ?_ (core.option.Option.is_some o) j (by omega)
    · refine spec_mono hin ?_
      intro r hr
      have hs : (core.option.Option.is_some o = true) ↔ (D.member b).isSome = true := by
        cases o with
        | none =>
          rw [hi2v] at ho
          simp [core.option.Option.is_some, ho]
        | some k =>
          obtain ⟨mr, md, -, h2, -⟩ := ho
          rw [hi2v] at h2
          simp [core.option.Option.is_some, h2]
      rw [hr, KeyAtOk, hs]
      constructor
      · rintro ⟨hs', hall⟩ x hx
        rw [hb] at hx
        obtain rfl := Option.some.inj hx
        exact ⟨hs', fun k hk hk2 hEq => hall k (by omega) (by omega) (by rw [hb, hEq])⟩
      · intro h
        obtain ⟨hm, hrest⟩ := h b hb
        exact ⟨hm, fun k hk hk2 hEq => hrest k (by omega) (by omega) (by rw [← hEq]; exact hb)⟩
    · intro fl k hk
      unfold plan.measures.key_ok_loop0_loop0.body
      cases fl
      · simp
      · by_cases hlt' : k.val < d.key.val.length
        · have hlt'' : k < alloc.vec.Vec.len d.key := by simpa [UScalar.lt_equiv] using hlt'
          simp [hlt', hlt'']
        · have hlt'' : ¬ k < alloc.vec.Vec.len d.key := by simpa [UScalar.lt_equiv] using hlt'
          simp [hlt', hlt'']
    · intro k hk
      have hkD : k.val < D.key.length := by omega
      obtain ⟨b', hb', hbR'⟩ := meas_forall₂_getElem?' hkey k.val d.key.val[k.val]
        (List.getElem?_eq_getElem hk)
      obtain ⟨b0, hb0, hbR0⟩ := meas_forall₂_getElem?' hkey i.val d.key.val[i.val]
        (List.getElem?_eq_getElem hlt)
      rw [vindex_eq _ _ hlt, vindex_eq _ _ hk]
      simp only [Aeneas.Std.bind_ok, spec_ok]
      rw [usize_bne, hb', hb0]
      have e1 : b0 = b := by rw [hb0] at hb; exact Option.some.inj hb
      have e2 : d.key.val[i.val].val = b0 := hbR0.1
      have e3 : d.key.val[k.val].val = b' := hbR'.1
      rw [e2, e3]
      simp [e1]

end Lemma.Link.Meas
