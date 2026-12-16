module
public import Proofs.Encode.IntakeLoop

/-! The loop of `intake` over the entries of the request. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- The entry `t` is of a member and passes only through rows that the request gives. -/
def GoodEntry (P : Program) (A : Annotations) (heap : eval.heap.Heap)
    (rq : eval.request.Request) (req : Key → Option ReqVal) (t : Nat) : Prop :=
  ∀ e, rq.entries.val[t]? = some e → ∀ k x, PathRep heap e.1.val k →
    ReqValRep rq.values.val heap e.2.val x →
    (Evidence.ofPlan P A).KeyOf P k ∧ RowsMade req k

/-- Every entry that counts is good. -/
def AllGood (P : Program) (A : Annotations) (heap : eval.heap.Heap)
    (rq : eval.request.Request) (req : Key → Option ReqVal) : Prop :=
  ∀ t < rq.entries.val.length, FirstEntry rq.entries.val t → GoodEntry P A heap rq req t

theorem rustWeight_le (rv : eval.request.ReqVal) : rustWeight rv ≤ Usize.max := by
  cases rv with
  | List items => simp only [rustWeight]; have := items.property; omega
  | Rows n => simp only [rustWeight]; scalar_tac
  | _ => simp [rustWeight]

theorem entWt_le (rq : eval.request.Request) (t : Nat) : entWt rq t ≤ Usize.max := by
  unfold entWt
  split
  · split
    · exact rustWeight_le _
    · omega
  · omega

open Classical in
theorem intake_loop_spec {nodes : List ir.program.Node} (p : ir.program.Program)
    (a : ir.annotations.Annotations) (t : eval.context.Tables)
    (v : alloc.vec.Vec eval.request.ReqVal) (entries : alloc.vec.Vec (Usize × Usize))
    (v1 : alloc.vec.Vec Usize) (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) {P : Program} {A : Annotations}
    (hca : CtxAgree ⟨p, a, t, ⟨v, entries, v1⟩⟩ P A) {req : Key → Option ReqVal}
    (hr : RequestRep heap ⟨v, entries, v1⟩ req) :
    eval.intake.intake_loop p a t v entries v1 heap entries true 0#u128 0#usize ⦃ r =>
      r.1 = heap ∧
      (r.2.1 = true → AllGood P A heap ⟨v, entries, v1⟩ req ∧
        r.2.2.val = ∑ t ∈ (Finset.range entries.val.length).filter (FirstEntry entries.val),
          entWt ⟨v, entries, v1⟩ t) ∧
      (r.2.1 = false → ¬ AllGood P A heap ⟨v, entries, v1⟩ req) ⦄ := by
  unfold eval.intake.intake_loop
  apply loop.spec_decr_nat
    (measure := fun (q : eval.heap.Heap × Bool × U128 × Usize) =>
      if q.2.1 = true then entries.val.length - q.2.2.2.val + 1 else 0)
    (inv := fun q => q.1 = heap ∧ q.2.2.2.val ≤ entries.val.length ∧
      (q.2.1 = true → (∀ t < q.2.2.2.val, FirstEntry entries.val t →
          GoodEntry P A heap ⟨v, entries, v1⟩ req t) ∧
        q.2.2.1.val = ∑ t ∈ (Finset.range q.2.2.2.val).filter (FirstEntry entries.val),
          entWt ⟨v, entries, v1⟩ t ∧ q.2.2.1.val ≤ q.2.2.2.val * Usize.max) ∧
      (q.2.1 = false → ¬ AllGood P A heap ⟨v, entries, v1⟩ req))
  · rintro ⟨h1, ok1, total, i⟩ ⟨rfl, hi, hT, hF⟩
    simp only at hi hT hF ⊢
    unfold eval.intake.intake_loop.body
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨trivial, fun h => by simp at h, fun _ => hF rfl⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hTall, hsum, hbound⟩ := hT rfl
      by_cases hc : i < alloc.vec.Vec.len entries
      · have hc' : i.val < entries.val.length := by simpa [alloc.vec.Vec.len] using hc
        simp only [hc, ↓reduceIte]
        step as ⟨key, i2e, hent⟩
        have hei : entries.val[i.val]? = some (key, i2e) := by
          rw [List.getElem?_eq_getElem hc', ← hent]
        obtain ⟨j, hj, hjF⟩ := firstEntry_of_entry (rq := ⟨v, entries, v1⟩) hr.2.2 hei
        refine spec_bind (given_first_entry ⟨v, entries, v1⟩ key) ?_
        intro o ho
        obtain ⟨j', rfl⟩ : ∃ j', o = some j' := by
          cases o with
          | none => rw [hj] at ho; simp at ho
          | some j' => exact ⟨j', rfl⟩
        simp only []
        have hjj : j'.val = j := by rw [hj] at ho; simpa using ho
        have hFirst : FirstEntry entries.val i.val ↔ ¬ (j' != i) = true := by
          rw [← hjF, ← hjj]
          simp only [bne_iff_ne, ne_eq, Decidable.not_not]
          exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => by rw [h]⟩
        by_cases hsh' : (j' != i) = true
        · simp only [hsh', ↓reduceIte, Std.bind_ok]
          step as ⟨i3, hi3⟩
          have hnf : ¬ FirstEntry entries.val i.val := fun h => (hFirst.mp h) hsh'
          refine ⟨by omega, fun _ => ⟨?_, ?_, ?_⟩, fun h => by simp at h, by simp; omega⟩
          · intro t ht hf
            by_cases hti : t < i.val
            · exact hTall t hti hf
            · have : t = i.val := by omega
              subst this; exact absurd hf hnf
          · rw [hi3, sum_range_first_succ]; simp [hnf, hsum]
          · rw [hi3]; calc _ ≤ i.val * Usize.max := hbound
              _ ≤ (i.val + 1) * Usize.max := Nat.mul_le_mul_right _ (by omega)
        · have hsf : (j' != i) = false := Bool.eq_false_iff.mpr hsh'
          simp only [hsf, Bool.false_eq_true, ↓reduceIte]
          have hfi : FirstEntry entries.val i.val := hFirst.mpr (by rw [hsf]; simp)
          obtain ⟨k, x, hk, hx⟩ := hr.1 (key, i2e) (List.mem_of_getElem? hei)
          refine spec_bind (Pₘ := fun r => r.1 = h1 ∧
            (r.2.1 = true ↔ (Evidence.ofPlan P A).KeyOf P k ∧ RowsMade req k) ∧
            r.2.2.val = total.val + entWt ⟨v, entries, v1⟩ i.val) ?_ ?_
          · refine spec_bind (key_of_member_agree _ h1 hw key k hca hk) ?_
            rintro ⟨b, heap2⟩ ⟨rfl, hb⟩
            simp only []
            refine spec_bind (Pₘ := fun r => r.1 = heap2 ∧
              (r.2 = true ↔ (Evidence.ofPlan P A).KeyOf P k ∧ RowsMade req k)) ?_ ?_
            · by_cases hbt : b = true
              · simp only [hbt, ↓reduceIte]
                refine spec_bind (rows_made_agree _ heap2 hw key k hr hk) ?_
                rintro ⟨ok4, heap4⟩ ⟨rfl, hrm⟩
                show (ok (heap4, ok4) : Result (eval.heap.Heap × Bool)) ⦃ _ ⦄
                simp only [spec_ok]
                exact ⟨trivial, ⟨fun h => ⟨hb.mp hbt, hrm.mp h⟩, fun h => hrm.mpr h.2⟩⟩
              · simp only [hbt, Bool.false_eq_true, ↓reduceIte, spec_ok]
                exact ⟨trivial, ⟨fun h => by simp at h, fun h => absurd (hb.mpr h.1) hbt⟩⟩
            · rintro ⟨heap3, ok3⟩ ⟨rfl, hok3⟩
              simp only []
              obtain ⟨rv, hrv⟩ := reqValRep_get hx
              have hrvl : i2e.val < v.val.length := (List.getElem?_eq_some_iff.mp hrv).1
              step as ⟨rv', hrv'⟩
              have hrvrv : rv' = rv := by
                rw [List.getElem?_eq_getElem hrvl] at hrv
                rw [hrv']; exact Option.some.inj hrv
              subst hrvrv
              refine spec_bind (weight_spec rv') ?_
              intro i3 hi3
              simp only [lift, Std.bind_ok]
              have hcast := cast_usize_u128' i3
              have hmax : i3.val ≤ Usize.max := by scalar_tac
              have htb : total.val + (UScalar.cast UScalarTy.U128 i3).val ≤ U128.max := by
                rw [hcast]
                have : total.val ≤ entries.val.length * Usize.max := by
                  calc _ ≤ i.val * Usize.max := hbound
                    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
                have hl : entries.val.length ≤ Usize.max := by have := entries.property; omega
                have h2 : entries.val.length * Usize.max ≤ Usize.max * Usize.max :=
                  Nat.mul_le_mul_right _ hl
                have h128 : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
                have space : Usize.max * Usize.max + Usize.max ≤ U128.max := by
                  rw [h128]
                  rcases Usize.bounds_eq with h | h <;> rw [h] <;> norm_num [U32.max_eq, U64.max_eq]
                omega
              step as ⟨tt, htt⟩
              refine ⟨hok3, ?_⟩
              rw [htt, hcast, hi3]
              unfold entWt
              rw [hei]
              simp only [hrv]
          · rintro ⟨heap1, ok2, total1⟩ ⟨rfl, hok2, htot⟩
            simp only []
            step as ⟨i3, hi3⟩
            refine ⟨by omega, fun h2 => ⟨?_, ?_, ?_⟩, fun h2 => ?_, ?_⟩
            · have hgood : GoodEntry P A heap1 ⟨v, entries, v1⟩ req i.val := by
                intro e he k' x' hk' hx'
                rw [hei] at he
                obtain rfl := Option.some.inj he
                have := given_pathRep_functional hk hk'
                subst this
                exact hok2.mp h2
              intro t ht hf
              by_cases hti : t < i.val
              · exact hTall t hti hf
              · have : t = i.val := by omega
                subst this; exact hgood
            · rw [hi3, sum_range_first_succ]; simp only [hfi, ↓reduceIte]; rw [htot, hsum]
            · rw [hi3, htot]
              have := entWt_le ⟨v, entries, v1⟩ i.val
              calc _ ≤ i.val * Usize.max + Usize.max := by omega
                _ = (i.val + 1) * Usize.max := by ring
            · intro hall
              have := hall i.val hc' hfi
              have := hok2.mpr ⟨(this _ hei k x hk hx).1, (this _ hei k x hk hx).2⟩
              simp [h2] at this
            · by_cases hh : ok2 = true
              · simp only [hh, ↓reduceIte]; omega
              · have hf : ok2 = false := by simpa using hh
                subst hf; simp
      · simp only [hc, ↓reduceIte, spec_ok]
        have hc' : entries.val.length ≤ i.val := by simpa [alloc.vec.Vec.len] using hc
        have hieq : i.val = entries.val.length := by omega
        refine ⟨trivial, fun _ => ⟨fun t ht hf => hTall t (by rw [hieq]; exact ht) hf, ?_⟩, fun h => by simp at h⟩
        rw [← hieq]; exact hsum
  · exact ⟨rfl, by simp, fun _ => ⟨fun t ht => by simp at ht, by simp, by simp⟩, fun h => by simp at h⟩

end Lemma.Link.Encode
