module
public import Proofs.Plan.TypesUnion

/-! The loop of `union_sets`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The body of the merge without the repeated tests. -/
def Tt_ubody (a b : Slice Usize) (out : alloc.vec.Vec Usize) (i j : Usize) :
    Result (ControlFlow (alloc.vec.Vec Usize × Usize × Usize) (alloc.vec.Vec Usize)) :=
  if i < a.len then
    if j ≥ b.len then do
      let x ← a.index_usize i
      let out1 ← out.push x
      let i1 ← i + 1#usize
      ok (cont (out1, i1, j))
    else do
      let x ← a.index_usize i
      let y ← b.index_usize j
      if x < y then do
        let out1 ← out.push x
        let i1 ← i + 1#usize
        ok (cont (out1, i1, j))
      else if y < x then do
        let out1 ← out.push y
        let j1 ← j + 1#usize
        ok (cont (out1, i, j1))
      else do
        let out1 ← out.push x
        let i1 ← i + 1#usize
        let j1 ← j + 1#usize
        ok (cont (out1, i1, j1))
  else if j < b.len then do
    let y ← b.index_usize j
    let out1 ← out.push y
    let j1 ← j + 1#usize
    ok (cont (out1, i, j1))
  else ok (done out)

theorem Tt_ubody_eq (a b : Slice Usize) (out : alloc.vec.Vec Usize) (i j : Usize) :
    plan.types.merge_sets_loop.body a b out i j = Tt_ubody a b out i j := by
  unfold plan.types.merge_sets_loop.body Tt_ubody
  dsimp only
  split_ifs <;> first | (exfalso; scalar_tac) | rfl

theorem Tt_cap {A B O : List Nat} {i' j' x : Nat}
    (hcap : ∀ O : List Nat, O.Pairwise (· < ·) → (∀ x ∈ O, x ∈ A ∨ x ∈ B) → O.length ≤ Usize.max)
    (hnew : Tt_UInv A B (O ++ [x]) i' j') : O.length < Usize.max := by
  have h1 := hnew.1
  have h2 : ∀ y ∈ O ++ [x], y ∈ A ∨ y ∈ B := by
    intro y hy
    rcases (hnew.2.1 y).mp hy with ⟨k, _, hk⟩ | ⟨l, _, hl⟩
    · exact Or.inl (List.mem_of_getElem? hk)
    · exact Or.inr (List.mem_of_getElem? hl)
  have := hcap _ h1 h2
  simp at this
  omega

theorem Tt_fin {la lb : Nat} {A B : List Nat} (out out1 : alloc.vec.Vec Usize) (x : Usize)
    (i i1 j j1 : Usize) (ho : out1.val = out.val ++ [x]) (hla : i1.val ≤ la) (hlb : j1.val ≤ lb)
    (hnew : Tt_UInv A B (out.val.map (·.val) ++ [x.val]) i1.val j1.val)
    (hdec : (la - i1.val) + (lb - j1.val) < (la - i.val) + (lb - j.val))
    :
    i1.val ≤ la ∧ j1.val ≤ lb ∧ Tt_UInv A B (out1.val.map (·.val)) i1.val j1.val ∧
      (la - i1.val) + (lb - j1.val) < (la - i.val) + (lb - j.val) := by
  refine ⟨hla, hlb, ?_, hdec⟩
  rw [ho]
  simpa using hnew

theorem Tt_union_loop (a b : Slice Usize) (hAs : (a.val.map (·.val)).Pairwise (· < ·))
    (hBs : (b.val.map (·.val)).Pairwise (· < ·))
    (hcap : ∀ O : List Nat, O.Pairwise (· < ·) →
      (∀ x ∈ O, x ∈ a.val.map (·.val) ∨ x ∈ b.val.map (·.val)) → O.length ≤ Usize.max) :
    plan.types.union_sets a b ⦃ r =>
      Tt_UInv (a.val.map (·.val)) (b.val.map (·.val)) (r.val.map (·.val)) a.val.length
        b.val.length ⦄ := by
  unfold plan.types.union_sets plan.types.merge_sets plan.types.merge_sets_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize × Usize) =>
      (a.val.length - q.2.1.val) + (b.val.length - q.2.2.val))
    (inv := fun q => q.2.1.val ≤ a.val.length ∧ q.2.2.val ≤ b.val.length ∧
      Tt_UInv (a.val.map (·.val)) (b.val.map (·.val)) (q.1.val.map (·.val)) q.2.1.val q.2.2.val)
  · rintro ⟨out, i, j⟩ ⟨hi, hj, hinv⟩
    simp only at hi hj hinv ⊢
    rw [Tt_ubody_eq]
    unfold Tt_ubody
    have hla := Slice.len_val a
    have hlb := Slice.len_val b
    have hAget : ∀ k, (a.val.map (·.val))[k]? = (a.val[k]?).map (fun x : Usize => x.val) :=
      fun k => List.getElem?_map ..
    have hBget : ∀ k, (b.val.map (·.val))[k]? = (b.val[k]?).map (fun x : Usize => x.val) :=
      fun k => List.getElem?_map ..
    have hAlen : (a.val.map (·.val)).length = a.val.length := by simp
    have hBlen : (b.val.map (·.val)).length = b.val.length := by simp
    split_ifs with h1 h2 h3
    · -- the rest of a, nothing of b
      have hi' : i.val < a.val.length := by scalar_tac
      step as ⟨x, hx⟩
      have hxA : (a.val.map (·.val))[i.val]? = some x.val := by
        rw [hAget, List.getElem?_eq_getElem hi', hx]; rfl
      have hnew := Tt_case_a hinv hAs hxA (fun l y hl hy => absurd (Tt_lt_len hy) (by
        rw [hBlen]; scalar_tac))
      have hl : out.val.length < Usize.max := by simpa using Tt_cap hcap hnew
      step as ⟨out1, ho1⟩
      step as ⟨i1, hi1⟩
      exact Tt_fin (la := a.val.length) (lb := b.val.length) out out1 x i i1 j j ho1 (by scalar_tac) hj
          (by rw [hi1]; exact hnew) (by scalar_tac)
    · have hi' : i.val < a.val.length := by scalar_tac
      have hj' : j.val < b.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have hxA : (a.val.map (·.val))[i.val]? = some x.val := by
        rw [hAget, List.getElem?_eq_getElem hi', hx]; rfl
      have hyB : (b.val.map (·.val))[j.val]? = some y.val := by
        rw [hBget, List.getElem?_eq_getElem hj', hy]; rfl
      split_ifs with hxy hyx
      · have hnew := Tt_case_a hinv hAs hxA (fun l z hl hz => by
          have := Tt_sorted_le hBs j.val l y.val z hl hyB hz
          have : x.val < y.val := hxy
          omega)
        have hl : out.val.length < Usize.max := by simpa using Tt_cap hcap hnew
        step as ⟨out1, ho1⟩
        step as ⟨i1, hi1⟩
        exact Tt_fin (la := a.val.length) (lb := b.val.length) out out1 x i i1 j j ho1 (by scalar_tac) hj
          (by rw [hi1]; exact hnew) (by scalar_tac)
      · have hnew := Tt_case_b hinv hBs hyB (fun k z hk hz => by
          have := Tt_sorted_le hAs i.val k x.val z hk hxA hz
          have : y.val < x.val := hyx
          omega)
        have hl : out.val.length < Usize.max := by simpa using Tt_cap hcap hnew
        step as ⟨out1, ho1⟩
        step as ⟨j1, hj1⟩
        exact Tt_fin (la := a.val.length) (lb := b.val.length) out out1 y i i j j1 ho1 hi (by scalar_tac)
          (by rw [hj1]; exact hnew) (by scalar_tac)
      · have hxy' : x.val = y.val := by
          have : ¬ x.val < y.val := hxy
          have : ¬ y.val < x.val := hyx
          omega
        have hyB' : (b.val.map (·.val))[j.val]? = some x.val := by rw [hyB, hxy']
        have hnew := Tt_case_ab hinv hAs hBs hxA hyB'
        have hl : out.val.length < Usize.max := by simpa using Tt_cap hcap hnew
        step as ⟨out1, ho1⟩
        step as ⟨i1, hi1⟩
        step as ⟨j1, hj1⟩
        exact Tt_fin (la := a.val.length) (lb := b.val.length) out out1 x i i1 j j1 ho1 (by scalar_tac) (by scalar_tac)
          (by rw [hi1, hj1]; exact hnew) (by scalar_tac)
    · have hj' : j.val < b.val.length := by scalar_tac
      step as ⟨y, hy⟩
      have hyB : (b.val.map (·.val))[j.val]? = some y.val := by
        rw [hBget, List.getElem?_eq_getElem hj', hy]; rfl
      have hnew := Tt_case_b hinv hBs hyB (fun k z hk hz => absurd (Tt_lt_len hz) (by
        rw [hAlen]; scalar_tac))
      have hl : out.val.length < Usize.max := by simpa using Tt_cap hcap hnew
      step as ⟨out1, ho1⟩
      step as ⟨j1, hj1⟩
      exact Tt_fin (la := a.val.length) (lb := b.val.length) out out1 y i i j j1 ho1 hi (by scalar_tac)
          (by rw [hj1]; exact hnew) (by scalar_tac)
    · simp only [spec_ok]
      have e1 : i.val = a.val.length := by scalar_tac
      have e2 : j.val = b.val.length := by scalar_tac
      rw [e1, e2] at hinv
      exact hinv
  · refine ⟨by simp, by simp, ?_⟩
    simp [Tt_UInv, alloc.vec.Vec.new]

theorem TypesUnionSets_proof : TypesUnionSets := by
  intro a b A B ha hb hcard
  have hda : ((alloc.vec.Vec.deref a).val.map (·.val)) = ids a := by
    simp [ids, alloc.vec.Vec.deref]
  have hdb : ((alloc.vec.Vec.deref b).val.map (·.val)) = ids b := by
    simp [ids, alloc.vec.Vec.deref]
  have hloop := Tt_union_loop (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b) (by rw [hda]; exact ha.1)
    (by rw [hdb]; exact hb.1) (by
      rw [hda, hdb]
      intro O hO hmem
      have hnd : O.Nodup := hO.imp (fun h => ne_of_lt h)
      have hsub : O.toFinset ⊆ A ∪ B := by
        intro x hx
        rw [List.mem_toFinset] at hx
        rw [Finset.mem_union, ha.2.2, hb.2.2]
        simpa using hmem x hx
      have := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd] at this
      omega)
  obtain ⟨v, hv, hinv⟩ := Lemma.Proofs.spec_imp_exists hloop
  refine ⟨v, hv, ?_⟩
  rw [hda, hdb] at hinv
  have hlen : (alloc.vec.Vec.deref a).val.length = (ids a).length := by simp [ids, alloc.vec.Vec.deref]
  have hlen' : (alloc.vec.Vec.deref b).val.length = (ids b).length := by simp [ids, alloc.vec.Vec.deref]
  obtain ⟨h1, h2, h3⟩ := hinv
  have hmem : ∀ x, x ∈ ids v ↔ x ∈ ids a ∨ x ∈ ids b := by
    intro x
    change x ∈ v.val.map (·.val) ↔ _
    rw [h2 x]
    constructor
    · rintro (⟨k, _, hk⟩ | ⟨l, _, hl⟩)
      · exact Or.inl (List.mem_of_getElem? hk)
      · exact Or.inr (List.mem_of_getElem? hl)
    · rintro (hx | hx)
      · obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
        exact Or.inl ⟨k, by have := Tt_lt_len hk; omega, hk⟩
      · obtain ⟨l, hl⟩ := List.getElem?_of_mem hx
        exact Or.inr ⟨l, by have := Tt_lt_len hl; omega, hl⟩
  refine ⟨h1, ?_, ?_⟩
  · intro x hx
    rcases (hmem x).mp hx with h | h
    · exact ha.2.1 x h
    · exact hb.2.1 x h
  · ext x
    simp only [Finset.mem_union, List.mem_toFinset, hmem, ha.2.2, hb.2.2]

end Lemma.Link
