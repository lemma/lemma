module
public import Proofs.Steps.KeyedParts

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs
open Lemma.Ir

def Matches (heap : eval.heap.Heap) (R : Nat → Value → Prop) (S : primitives.Sc → Sc → Prop) : Prop :=
  ∀ (p : Usize) (v : Value) (s : primitives.Sc) (t : Sc), R p.val v → S s t →
    eval.orders.part_matches heap p s ⦃ b => (b = true ↔ partMatches v t) ⦄

theorem key_matches_loop_by (heap : eval.heap.Heap) (R : Nat → Value → Prop)
    (S : primitives.Sc → Sc → Prop) (test : Matches heap R S)
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ R (key.val.map (·.val)) kv)
    (ks : Slice primitives.Sc) (sl : List Sc) (hks : List.Forall₂ S ks.val sl)
    (ok1 : Bool) (i : Usize) (hi : i.val ≤ key.val.length)
    (hl : ok1 = true → key.val.length = ks.val.length) :
    eval.keyed.key_matches_loop heap key ks ok1 i ⦃ r =>
      (r = true ↔ (ok1 = true ∧ List.Forall₂ partMatches (kv.drop i.val) (sl.drop i.val))) ⦄ := by
  have hlk : kv.length = key.val.length := by simpa using hk.length_eq.symm
  have hls : sl.length = ks.val.length := hks.length_eq.symm
  unfold eval.keyed.key_matches_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => if q.1 = true then key.val.length - q.2.val + 1 else 0)
    (inv := fun q => q.2.val ≤ key.val.length ∧ (q.1 = true → key.val.length = ks.val.length) ∧
      ((q.1 = true ∧ List.Forall₂ partMatches (kv.drop q.2.val) (sl.drop q.2.val)) ↔
        (ok1 = true ∧ List.Forall₂ partMatches (kv.drop i.val) (sl.drop i.val))))
  · rintro ⟨o, j⟩ ⟨hj, hlo, hiff⟩
    simp only at hj hlo hiff ⊢
    unfold eval.keyed.key_matches_loop.body
    cases o with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      rw [← hiff]
      simp
    | true =>
      simp only [↓reduceIte]
      have hlen := hlo rfl
      split_ifs with hlt
      · have hlt' : j.val < key.val.length := by simpa [Slice.len_val] using hlt
        step as ⟨x, hx⟩
        step as ⟨s, hs⟩
        have hxr : R x.val kv[j.val] := by
          obtain ⟨_, h⟩ := kd_forall₂_getElem hk (j := j.val) (by simpa using hlt')
          simpa [hx] using h
        have hsr : S s sl[j.val] := by
          obtain ⟨_, h⟩ := kd_forall₂_getElem hks (j := j.val) (by omega)
          simpa [hs] using h
        step with test x kv[j.val] s sl[j.val] hxr hsr as ⟨b, hb⟩
        step as ⟨j', hj'⟩
        have hd1 : kv.drop j.val = kv[j.val] :: kv.drop (j.val + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have hd2 : sl.drop j.val = sl[j.val] :: sl.drop (j.val + 1) :=
          List.drop_eq_getElem_cons (by omega)
        refine ⟨by omega, fun _ => hlen, ?_, ?_⟩
        · rw [← hiff, hj', hd1, hd2, List.forall₂_cons]
          simp only [hb, true_and]
        · cases b <;> simp
          omega
      · have hlt' : ¬ j.val < key.val.length := by simpa [Slice.len_val] using hlt
        simp only [spec_ok]
        have h1 : kv.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
        have h2 : sl.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
        rw [← hiff, h1, h2]
        simp
  · exact ⟨hi, hl, Iff.rfl⟩

theorem key_matches_by (heap : eval.heap.Heap) (R : Nat → Value → Prop)
    (S : primitives.Sc → Sc → Prop) (test : Matches heap R S)
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ R (key.val.map (·.val)) kv)
    (ks : Slice primitives.Sc) (sl : List Sc) (hks : List.Forall₂ S ks.val sl) :
    eval.keyed.key_matches heap key ks ⦃ r => (r = true ↔ List.Forall₂ partMatches kv sl) ⦄ := by
  unfold eval.keyed.key_matches
  have hlk : kv.length = key.val.length := by simpa using hk.length_eq.symm
  have hls : sl.length = ks.val.length := hks.length_eq.symm
  refine spec_mono (key_matches_loop_by heap R S test key kv hk ks sl hks _ 0#usize (by simp) ?_) ?_
  · intro h
    simp only [Slice.len, decide_eq_true_eq] at h
    have := congrArg Aeneas.Std.UScalar.val h
    simpa using this
  · intro r hr
    rw [hr]
    simp only [Slice.len, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      have := h.length_eq
      apply Aeneas.Std.UScalar.eq_of_val_eq
      rw [Slice.len_val, Slice.len_val]
      simp only [Slice.length]
      omega

theorem kd_key_matches_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) kv)
    (ks : Slice primitives.Sc) (sl : List Sc) (hks : List.Forall₂ ScRep ks.val sl) :
    eval.keyed.key_matches heap key ks ⦃ r => (r = true ↔ List.Forall₂ partMatches kv sl) ⦄ := by
  exact key_matches_by heap (ValueRep nodes heap) ScRep
    (fun p v s t => kd_part_matches_spec heap p v s t nodes) key kv hk ks sl hks

end Lemma.Proofs
