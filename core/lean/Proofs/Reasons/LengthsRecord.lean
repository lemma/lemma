module
public import Specification.Link.ReasonsLengths
public import Proofs.Plan.OccParts
public import Proofs.Plan.Pl2Base
public import Proofs.Plan.BoundSize

/-! `lengths_reasons::same_path` and `record`: the paths where the lengths fail, each once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

namespace Lemma.Link

open Classical

/-- A path that the lengths fail at, as the Rust holds it, stands for a path and its flag. -/
def LengthsFoundRep (f : plan.lengths_reasons.Found) (x : List Nat × Bool) : Prop :=
  IndexPathRep f.path x.1 ∧ f.secondary = x.2

theorem same_path_loop_spec (a b : Slice Usize) :
    plan.lengths_reasons.same_path_loop a b (decide (Slice.len a = Slice.len b)) 0#usize ⦃ r =>
      r = true ↔ a.val = b.val ⦄ := by
  unfold plan.lengths_reasons.same_path_loop plan.lengths_reasons.same_path_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Bool × Usize) => a.val.length - q.2.val)
    (inv := fun q => (q.1 = true → a.val.length = b.val.length ∧ q.2.val ≤ a.val.length ∧
        a.val.take q.2.val = b.val.take q.2.val) ∧ (q.1 = false → a.val ≠ b.val))
  · rintro ⟨same, k⟩ ⟨h1, h2⟩
    simp only at h1 h2 ⊢
    by_cases hs : same = true
    · simp only [hs, ↓reduceIte]
      obtain ⟨hlen, hk, htk⟩ := h1 hs
      by_cases hlt : k < Slice.len a
      · simp only [hlt, ↓reduceIte]
        have hk' : k.val < a.val.length := (slice_len_lt a k).mp hlt
        obtain ⟨x, hx⟩ : ∃ x, a.val[k.val]? = some x := ⟨a.val[k.val], by simp [hk']⟩
        obtain ⟨y, hy⟩ : ∃ y, b.val[k.val]? = some y := ⟨b.val[k.val], by simp [← hlen, hk']⟩
        rw [slice_at k hx, slice_at k hy]
        simp only [bind_ok]
        step as ⟨k1, hk1⟩
        refine ⟨fun hxy => ?_, fun hxy => ?_, by omega⟩
        · have hxy' : x = y := by simpa using hxy
          refine ⟨hlen, by omega, ?_⟩
          rw [hk1, List.take_add_one, List.take_add_one, hx, hy, hxy', htk]
        · intro heq
          apply absurd _ (by simpa using hxy)
          have := congrArg (fun l => l[k.val]?) heq
          simp only [hx, hy] at this
          exact congrArg (fun u : Usize => u.val) (Option.some.inj this)
      · simp only [hlt, ↓reduceIte, spec_ok]
        have : k.val = a.val.length := by
          have : ¬ k.val < a.val.length := fun h => hlt ((slice_len_lt a k).mpr h)
          omega
        rw [this, List.take_length] at htk
        constructor
        · intro _
          rw [htk, List.take_of_length_le (by omega)]
        · intro _; trivial
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, spec_ok]
      have hf : same = false := by simpa using hs
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; exact absurd h (h2 hf)
  · constructor
    · intro h
      have hl : Slice.len a = Slice.len b := by simpa using h
      refine ⟨?_, by simp⟩
      have : (Slice.len a).val = (Slice.len b).val := by rw [hl]
      exact this
    · intro h
      simp only [decide_eq_false_iff_not] at h
      intro hh
      apply h
      apply UScalar.eq_of_val_eq
      show a.val.length = b.val.length
      rw [hh]

theorem same_path_spec (a b : Slice Usize) :
    plan.lengths_reasons.same_path a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold plan.lengths_reasons.same_path
  exact same_path_loop_spec a b

/-- Two paths of the Rust that stand for one path are equal. -/
theorem natreps_unique {l1 l2 : List Usize} {ns : List Nat} (h1 : List.Forall₂ NatRep l1 ns)
    (h2 : List.Forall₂ NatRep l2 ns) : l1 = l2 := by
  induction h1 generalizing l2 with
  | nil => cases h2; rfl
  | cons h _ ih =>
    cases h2 with
    | cons h' hr =>
      rw [ih hr]
      congr 1
      exact UScalar.eq_of_val_eq (h.1.trans h'.1.symm)

theorem natreps_inj {l : List Usize} {ns ms : List Nat} (h1 : List.Forall₂ NatRep l ns)
    (h2 : List.Forall₂ NatRep l ms) : ns = ms := by
  induction h1 generalizing ms with
  | nil => cases h2; rfl
  | cons h _ ih =>
    cases h2 with
    | cons h' hr =>
      rw [ih hr, h.1.symm.trans h'.1]

theorem idxOf_first {α : Type} [BEq α] [LawfulBEq α] (l : List α) (a : α) (k : Nat) (x : α)
    (hk : l[k]? = some x) (hx : x = a) (hnot : a ∉ l.take k) : l.idxOf a = k := by
  have hkl : k < l.length := (List.getElem?_eq_some_iff.mp hk).1
  have hl : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  have hd : l.drop k = x :: l.drop (k + 1) := by
    rw [List.drop_eq_getElem_cons hkl]
    have := (List.getElem?_eq_some_iff.mp hk).2
    rw [this]
  conv_lhs => rw [hl, hd]
  rw [List.idxOf_append_of_notMem hnot]
  subst hx
  simp [List.idxOf_cons_self]
  omega

theorem record_loop_spec (found : alloc.vec.Vec plan.lengths_reasons.Found)
    (F : List (List Nat × Bool)) (hF : List.Forall₂ LengthsFoundRep found.val F)
    (path : Slice Usize) (ns : List Nat) (hns : List.Forall₂ NatRep path.val ns) :
    plan.lengths_reasons.record_loop found path (alloc.vec.Vec.len found) 0#usize ⦃ r =>
      r.val = (F.map (·.1)).idxOf ns ⦄ := by
  have hlen := hF.length_eq
  have hlf : (alloc.vec.Vec.len found).val = F.length := by
    rw [alloc.vec.Vec.len_val]; exact hlen
  have hml : (F.map (·.1)).length = F.length := by simp
  unfold plan.lengths_reasons.record_loop plan.lengths_reasons.record_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize) => F.length - q.2.val)
    (inv := fun q => q.2.val ≤ F.length ∧
      ((ns ∈ (F.map (·.1)).take q.2.val → q.1.val = (F.map (·.1)).idxOf ns) ∧
      (ns ∉ (F.map (·.1)).take q.2.val → q.1.val = F.length)))
  · rintro ⟨at0, k⟩ ⟨hk, hin, hout⟩
    simp only at hk hin hout ⊢
    by_cases hat : at0 = alloc.vec.Vec.len found
    · have hat' : at0.val = F.length := by rw [hat]; exact hlf
      have hnk : ns ∉ (F.map (·.1)).take k.val := by
        intro hmem
        have h1 := hin hmem
        have h2 : (F.map (·.1)).idxOf ns < (F.map (·.1)).length :=
          List.idxOf_lt_length_iff.mpr (List.mem_of_mem_take hmem)
        omega
      simp only [hat, ↓reduceIte]
      by_cases hlt : k < alloc.vec.Vec.len found
      · simp only [hlt, ↓reduceIte]
        have hk' : k.val < found.val.length := (vec_len_lt found k).mp hlt
        obtain ⟨f, hf⟩ : ∃ f, found.val[k.val]? = some f := ⟨found.val[k.val], by simp [hk']⟩
        obtain ⟨x, hx, hfx⟩ := forall₂_getElem? hF hf
        simp only [alloc.vec.Vec.index_slice_index]
        rw [vec_idx k hf]
        simp only [bind_ok]
        step with same_path_spec (alloc.vec.Vec.deref f.path) path as ⟨b, hb⟩
        have hxs : (F.map (·.1))[k.val]? = some x.1 := by simp [hx]
        have hfp : List.Forall₂ NatRep f.path.val x.1 := hfx.1
        have hbiff : b = true ↔ x.1 = ns := by
          rw [hb]
          simp only [Lemma.Proofs.deref_val]
          constructor
          · intro h
            rw [h] at hfp
            exact natreps_inj hfp hns
          · intro h
            rw [h] at hfp
            exact natreps_unique hfp hns
        have htk : (F.map (·.1)).take (k.val + 1) =
            (F.map (·.1)).take k.val ++ [x.1] := by
          rw [List.take_add_one, hxs]; rfl
        have hkF : k.val < F.length := by omega
        by_cases hbt : b = true
        · simp only [hbt, ↓reduceIte, bind_ok]
          step as ⟨k1, hk1⟩
          have hxn : x.1 = ns := hbiff.mp hbt
          refine ⟨by omega, fun _ => ?_, fun h => ?_, by omega⟩
          · exact (idxOf_first (F.map (·.1)) ns k.val x.1 hxs hxn hnk).symm
          · exfalso; apply h; rw [hk1, htk]; simp [hxn]
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte, bind_ok]
          step as ⟨k1, hk1⟩
          have hxn : x.1 ≠ ns := fun h => hbt (hbiff.mpr h)
          refine ⟨by omega, fun h => ?_, fun _ => hlf, by omega⟩
          · exfalso
            rw [hk1, htk] at h
            simp only [List.mem_append, List.mem_singleton] at h
            rcases h with h | h
            · exact hnk h
            · exact hxn h.symm
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hkl : k.val = F.length := by
          have : ¬ k.val < found.val.length := fun h => hlt ((vec_len_lt found k).mpr h)
          omega
        rw [hlf, List.idxOf_eq_length_iff.mpr (by
          intro hmem; apply hnk; rw [hkl, ← hml, List.take_length]; exact hmem), hml]
    · simp only [hat, ↓reduceIte, spec_ok]
      by_cases hmem : ns ∈ (F.map (·.1)).take k.val
      · exact hin hmem
      · exfalso
        apply hat
        apply UScalar.eq_of_val_eq
        rw [hout hmem, hlf]
  · refine ⟨by simp, ⟨fun h => ?_, fun _ => hlf⟩⟩
    simp at h

/-- The entry of a path that is found is marked secondary when `sec`. -/
def recG (ns : List Nat) (sec : Bool) (x : List Nat × Bool) : List Nat × Bool :=
  if x.1 = ns then (x.1, x.2 || sec) else x

theorem recG_fst (ns : List Nat) (sec : Bool) (x : List Nat × Bool) : (recG ns sec x).1 = x.1 := by
  unfold recG; split <;> rfl

theorem recG_of_ne (ns : List Nat) (sec : Bool) (x : List Nat × Bool) (h : x.1 ≠ ns) :
    recG ns sec x = x := by
  unfold recG; simp [h]

theorem recG_of_eq (ns : List Nat) (sec : Bool) (x : List Nat × Bool) (h : x.1 = ns) :
    recG ns sec x = (x.1, x.2 || sec) := by
  unfold recG; simp [h]

theorem map_recG_of_ne (ns : List Nat) (sec : Bool) (l : List (List Nat × Bool))
    (h : ∀ x ∈ l, x.1 ≠ ns) : l.map (recG ns sec) = l := by
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro x hx
  exact recG_of_ne ns sec x (h x hx)

theorem forall₂_recG (ns : List Nat) (sec : Bool) :
    ∀ (fs : List plan.lengths_reasons.Found) (F : List (List Nat × Bool)),
      List.Forall₂ LengthsFoundRep fs F → (F.map (·.1)).Nodup → ∀ (i : Nat), (F.map (·.1))[i]? = some ns →
      ∀ f, fs[i]? = some f →
      List.Forall₂ LengthsFoundRep (fs.set i (if sec then { f with secondary := true } else f))
        (F.map (recG ns sec)) := by
  intro fs F hF
  induction hF with
  | nil => intro _ i hi; simp at hi
  | @cons f0 x0 tl F' hr hrest ih =>
    intro hnd i hi f hf
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases i with
    | zero =>
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hi hf
      subst hf
      have hx0 : x0.1 = ns := hi
      have htl : F'.map (recG ns sec) = F' := by
        apply map_recG_of_ne
        intro x hx hxn
        apply hnd.1
        rw [hx0, ← hxn]
        exact List.mem_map_of_mem hx
      simp only [List.set_cons_zero, List.map_cons, htl]
      refine List.Forall₂.cons ?_ hrest
      obtain ⟨hp, hs⟩ := hr
      rw [recG_of_eq ns sec x0 hx0]
      refine ⟨?_, ?_⟩
      · by_cases hsec : sec = true <;> simpa [hsec] using hp
      · by_cases hsec : sec = true
        · simp [hsec]
        · simp only [hsec, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
          simpa using hs
    | succ n =>
      simp only [List.map_cons, List.getElem?_cons_succ] at hi hf
      have hx0 : x0.1 ≠ ns := by
        intro h
        apply hnd.1
        rw [h]
        exact List.mem_of_getElem? hi
      simp only [List.set_cons_succ, List.map_cons, recG_of_ne ns sec x0 hx0]
      exact List.Forall₂.cons hr (ih hnd.2 n hi f hf)

theorem recG_props (ns : List Nat) (sec : Bool) (F : List (List Nat × Bool))
    (hnd : (F.map (·.1)).Nodup) (hmem : ns ∈ F.map (·.1)) :
    ((F.map (recG ns sec)).map (·.1)).Nodup ∧ (F.map (recG ns sec)).length ≤ F.length + 1 ∧
    (∀ ns', (∃ b, (ns', b) ∈ F.map (recG ns sec)) ↔ ((∃ b, (ns', b) ∈ F) ∨ ns' = ns)) ∧
    (∀ ns', (ns', true) ∈ F.map (recG ns sec) ↔ ((ns', true) ∈ F ∨ (ns' = ns ∧ sec = true))) := by
  have hfst : (F.map (recG ns sec)).map (·.1) = F.map (·.1) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    exact recG_fst ns sec x
  obtain ⟨x0, hx0, hx0n⟩ := List.mem_map.mp hmem
  have hpair : ∀ x : List Nat × Bool, recG ns sec x = (x.1, (recG ns sec x).2) := by
    intro x
    have := recG_fst ns sec x
    ext <;> simp_all
  refine ⟨by rw [hfst]; exact hnd, by simp, ?_, ?_⟩
  · intro ns'
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨x, hx, hxg⟩ := List.mem_map.mp hb
      have h1 : x.1 = ns' := by rw [← recG_fst ns sec x, hxg]
      exact Or.inl ⟨x.2, by rw [← h1]; exact hx⟩
    · rintro (⟨b, hb⟩ | h)
      · refine ⟨(recG ns sec (ns', b)).2, ?_⟩
        have := List.mem_map_of_mem (f := recG ns sec) hb
        rw [hpair (ns', b)] at this
        exact this
      · rw [h]
        refine ⟨(recG ns sec x0).2, ?_⟩
        have := List.mem_map_of_mem (f := recG ns sec) hx0
        rw [hpair x0, hx0n] at this
        exact this
  · intro ns'
    constructor
    · intro hb
      obtain ⟨x, hx, hxg⟩ := List.mem_map.mp hb
      by_cases hxn : x.1 = ns
      · rw [recG_of_eq ns sec x hxn] at hxg
        simp only [Prod.mk.injEq, Bool.or_eq_true] at hxg
        obtain ⟨h1, h2 | h2⟩ := hxg
        · left
          rw [← h1]
          have : x = (x.1, true) := by ext <;> simp [h2]
          rw [← this]; exact hx
        · right; exact ⟨by rw [← h1, hxn], h2⟩
      · rw [recG_of_ne ns sec x hxn] at hxg
        left; rw [← hxg]; exact hx
    · rintro (h | ⟨h1, h2⟩)
      · have := List.mem_map_of_mem (f := recG ns sec) h
        have e : recG ns sec (ns', true) = (ns', true) := by
          unfold recG; split <;> simp
        rw [e] at this
        exact this
      · have := List.mem_map_of_mem (f := recG ns sec) hx0
        have e : recG ns sec x0 = (ns', true) := by
          rw [recG_of_eq ns sec x0 hx0n, h2, h1, hx0n]
          simp
        rw [e] at this
        exact this

theorem record_spec (found : alloc.vec.Vec plan.lengths_reasons.Found)
    (F : List (List Nat × Bool)) (hF : List.Forall₂ LengthsFoundRep found.val F)
    (hnd : (F.map (·.1)).Nodup) (path : Slice Usize) (ns : List Nat)
    (hns : List.Forall₂ NatRep path.val ns) (sec : Bool)
    (hcap : found.val.length < Usize.max) :
    plan.lengths_reasons.record found path sec ⦃ r =>
      ∃ F' : List (List Nat × Bool), List.Forall₂ LengthsFoundRep r.val F' ∧ (F'.map (·.1)).Nodup ∧
        F'.length ≤ F.length + 1 ∧
        (∀ ns', (∃ b, (ns', b) ∈ F') ↔ ((∃ b, (ns', b) ∈ F) ∨ ns' = ns)) ∧
        (∀ ns', (ns', true) ∈ F' ↔ ((ns', true) ∈ F ∨ (ns' = ns ∧ sec = true))) ⦄ := by
  have hlen := hF.length_eq
  have hlf : (alloc.vec.Vec.len found).val = F.length := by
    rw [alloc.vec.Vec.len_val]; exact hlen
  have hml : (F.map (·.1)).length = F.length := by simp
  unfold plan.lengths_reasons.record
  step with record_loop_spec found F hF path ns hns as ⟨at1, hat1⟩
  by_cases hnew : at1 = alloc.vec.Vec.len found
  · have hnot : ns ∉ F.map (·.1) := by
      intro hmem
      have h1 : (F.map (·.1)).idxOf ns < (F.map (·.1)).length := List.idxOf_lt_length_iff.mpr hmem
      have h2 : at1.val = F.length := by rw [hnew]; exact hlf
      omega
    simp only [hnew, ↓reduceIte]
    step with to_vec_usize_spec path as ⟨v, hv⟩
    step with alloc.vec.Vec.push_spec found ({ path := v, secondary := sec } :
      plan.lengths_reasons.Found) hcap as ⟨found1, hf1⟩
    refine ⟨F ++ [(ns, sec)], ?_, ?_, by simp, ?_, ?_⟩
    · rw [hf1]
      refine List.rel_append hF (List.Forall₂.cons ⟨?_, rfl⟩ List.Forall₂.nil)
      show List.Forall₂ NatRep v.val ns
      rw [hv]; exact hns
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      intro h; subst h; exact hnot hx
    · intro ns'
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨b, h | ⟨h, -⟩⟩
        · exact Or.inl ⟨b, h⟩
        · exact Or.inr h
      · rintro (⟨b, h⟩ | h)
        · exact ⟨b, Or.inl h⟩
        · exact ⟨sec, Or.inr ⟨h, rfl⟩⟩
    · intro ns'
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (h | ⟨h, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h, h2.symm⟩
      · rintro (h | ⟨h, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h, h2.symm⟩
  · have hidx : at1.val = (F.map (·.1)).idxOf ns := hat1
    have hmemM : ns ∈ F.map (·.1) := by
      by_contra h
      have : (F.map (·.1)).idxOf ns = (F.map (·.1)).length := List.idxOf_eq_length_iff.mpr h
      apply hnew; apply UScalar.eq_of_val_eq; rw [hidx, this, hml, hlf]
    have hlt : at1.val < found.val.length := by
      have h1 : (F.map (·.1)).idxOf ns < (F.map (·.1)).length := List.idxOf_lt_length_iff.mpr hmemM
      omega
    have hMi : (F.map (·.1))[at1.val]? = some ns := by
      rw [hidx, List.getElem?_eq_getElem (by omega)]
      simp [List.getElem_idxOf]
    obtain ⟨f, hf⟩ : ∃ f, found.val[at1.val]? = some f := ⟨found.val[at1.val], by simp [hlt]⟩
    have hrel := forall₂_recG ns sec found.val F hF hnd at1.val hMi f hf
    obtain ⟨hp1, hp2, hp3, hp4⟩ := recG_props ns sec F hnd hmemM
    refine spec_mono (?_ : _ ⦃ r => List.Forall₂ LengthsFoundRep r.val (F.map (recG ns sec)) ⦄)
      (fun r (hr : List.Forall₂ LengthsFoundRep r.val (F.map (recG ns sec))) =>
        ⟨F.map (recG ns sec), hr, hp1, hp2, hp3, hp4⟩)
    simp only [hnew, ↓reduceIte]
    by_cases hsec : sec = true
    · simp only [hsec, ↓reduceIte]
      rw [vec_idx_mut at1 hf]
      simp only [bind_ok]
      refine (spec_ok _).mpr ?_
      simp only [hsec, ↓reduceIte] at hrel
      simpa using hrel
    · simp only [hsec, Bool.false_eq_true, ↓reduceIte]
      refine (spec_ok _).mpr ?_
      simp only [hsec, Bool.false_eq_true, ↓reduceIte] at hrel
      have hg : found.val[at1.val] = f := (List.getElem?_eq_some_iff.mp hf).2
      rw [← hg, List.set_getElem_self hlt] at hrel
      exact hrel

end Lemma.Link
