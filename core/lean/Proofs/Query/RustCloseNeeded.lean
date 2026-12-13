module
public import Proofs.Query.CloseScans
public import Proofs.Query.RustCloseEnsure
public import Proofs.Room.U13Vectors

/-! Part C10a of goal 5, run 3: **the second loop of `Machine::globals`**: the first roots that the
roots of the class nodes needed are spelled from. From the roots `N0` of the places followed, the
list `needed` grows by the `from` of every edge whose `to` is in it (not the empty root `0`), each
once, until it is closed: the result is the least list closed under the edges that holds `N0`
(`NeedClosed`, `NeedFrom`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

/-- `N` is closed under the edges: the `from` of an edge into a root of `N` is in `N`, unless it is
the empty root `0`. -/
def NeedClosed (v : List (Usize × Usize × Usize)) (N : List Usize) : Prop :=
  ∀ k ∈ N, ∀ e ∈ v, e.2.2 = k → e.1 ≠ 0#usize → e.1 ∈ N

/-- Every root of `N` is one of `N0` or the `from` (not `0`) of an edge into a root of `N`. -/
def NeedFrom (v : List (Usize × Usize × Usize)) (N0 N : List Usize) : Prop :=
  ∀ x ∈ N, x ∈ N0 ∨ ∃ e ∈ v, e.1 = x ∧ x ≠ 0#usize ∧ e.2.2 ∈ N

/-- A list of distinct roots, each of `N0` or a `from` of an edge, has at most `|N0| + |v|`
roots. -/
theorem need_length_le {v : List (Usize × Usize × Usize)} {N0 N : List Usize} (hnd : N.Nodup)
    (h : ∀ x ∈ N, x ∈ N0 ∨ ∃ e ∈ v, e.1 = x) : N.length ≤ N0.length + v.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : N.toFinset ⊆ N0.toFinset ∪ (v.map (·.1)).toFinset := by
    intro x hx
    rcases h x (List.mem_toFinset.mp hx) with h0 | ⟨e, he, rfl⟩
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr h0)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
  have h1 := List.toFinset_card_le N0
  have h2 := List.toFinset_card_le (v.map (·.1))
  simp only [List.length_map] at h2
  omega

/-- The inner loop at the root `needed[k]`: every edge into it adds its `from` (not `0`) once. -/
theorem needed_inner_spec (v : alloc.vec.Vec (Usize × Usize × Usize)) {K : Usize} {k : Usize}
    (needed : alloc.vec.Vec Usize) (hk : needed.val[k.val]? = some K) (e : Usize)
    (hnd : needed.val.Nodup) (hroom : needed.val.length + v.val.length < Usize.max)
    (he : e.val ≤ v.val.length) :
    eval.query.machine.Machine.globals_loop1_loop0 v needed k e ⦃ r =>
      NeedRow v k needed e.val v.val.length r ∧ needed.val <+: r.val ∧ r.val.Nodup ∧ r.val.length ≤ needed.val.length + (v.val.length - e.val) ∧
      (∀ x ∈ r.val, x ∈ needed.val ∨ ∃ y ∈ v.val, y.1 = x ∧ x ≠ 0#usize ∧ y.2.2 = K) ∧
      (∀ j, e.val ≤ j → ∀ y, v.val[j]? = some y → y.2.2 = K → y.1 ≠ 0#usize → y.1 ∈ r.val) ⦄ := by
  unfold eval.query.machine.Machine.globals_loop1_loop0
  apply loop.spec_decr_nat (measure := fun q : alloc.vec.Vec Usize × Usize => v.val.length - q.2.val)
    (inv := fun q => NeedRow v k needed e.val q.2.val q.1 ∧ e.val ≤ q.2.val ∧ q.2.val ≤ v.val.length ∧ needed.val <+: q.1.val ∧
      q.1.val.Nodup ∧ q.1.val.length ≤ needed.val.length + (q.2.val - e.val) ∧
      (∀ x ∈ q.1.val, x ∈ needed.val ∨ ∃ y ∈ v.val, y.1 = x ∧ x ≠ 0#usize ∧ y.2.2 = K) ∧
      (∀ j, e.val ≤ j → j < q.2.val → ∀ y, v.val[j]? = some y → y.2.2 = K → y.1 ≠ 0#usize →
        y.1 ∈ q.1.val))
  · rintro ⟨N, i⟩ ⟨row, hei, hiv, hpre, hnd1, hlen, hfrom, hcl⟩
    dsimp only at hei hiv hpre hnd1 hlen hfrom hcl ⊢
    unfold eval.query.machine.Machine.globals_loop1_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len v
    · have hlt' : i.val < v.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨y, hy⟩ : ∃ y, v.val[i.val]? = some y := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨f, r0, t⟩ := y
      have hkN : N.val[k.val]? = some K := Lemma.Link.QueryWorld.getElem?_of_prefix hpre hk
      step with Lemma.Link.QueryWorld.index_usize_spec' hy as ⟨f', r0', t', hz⟩
      rename_i h2 h3
      subst f' r0' t'
      rw [Lemma.Link.QueryWorld.index_usize_ok hkN, bind_ok]
      have hlenN : N.val.length < Usize.max := by omega
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; omega)
      replace hi1v : i1.val = i.val + 1 := by simpa using hi1v
      -- the list after this edge
      obtain ⟨N', hN', change, hcase, hin⟩ : ∃ N' : alloc.vec.Vec Usize,
          (if t = K then
            (if (f != 0#usize) = true then do
              let b ← core.slice.Slice.contains core.cmp.PartialEqUsize (alloc.vec.Vec.deref N) f
              if b = true then ok N else alloc.vec.Vec.push N f
            else ok N)
          else ok N) = ok N' ∧
          (((t ≠ K ∨ f = 0#usize ∨ f ∈ N.val) ∧ N' = N) ∨
            t = K ∧ f ≠ 0#usize ∧ f ∉ N.val ∧ N.push f = ok N') ∧
          (N'.val = N.val ∨ (t = K ∧ f ≠ 0#usize ∧ f ∉ N.val ∧ N'.val = N.val ++ [f])) ∧
          (t = K → f ≠ 0#usize → f ∈ N'.val) := by
        by_cases htK : t = K
        · by_cases hf0 : f = 0#usize
          · refine ⟨N, ?_, .inl ⟨.inr (.inl hf0),rfl⟩, Or.inl rfl, fun _ h => absurd hf0 h⟩
            have hne : (f != 0#usize) = false := by rw [hf0]; rfl
            simp only [htK, hne, ↓reduceIte, Bool.false_eq_true]
          · have hne : (f != 0#usize) = true := by simpa using hf0
            by_cases hm : f ∈ N.val
            · have hd : decide (f ∈ (alloc.vec.Vec.deref N).val) = true := by
                simpa [alloc.vec.Vec.deref] using hm
              refine ⟨N, ?_, .inl ⟨.inr (.inr hm),rfl⟩, Or.inl rfl, fun _ _ => hm⟩
              simp only [htK, hne, ↓reduceIte, Lemma.Link.RoomUnit.contains_usize, bind_ok, hd]
            · have hd : decide (f ∈ (alloc.vec.Vec.deref N).val) = false := by
                simpa [alloc.vec.Vec.deref] using hm
              obtain ⟨N2, h2, h2v⟩ := QuerySearch.vpush_ok N f hlenN
              refine ⟨N2, ?_, .inr ⟨htK,hf0,hm,h2⟩, Or.inr ⟨htK, hf0, hm, h2v⟩, fun _ _ => by rw [h2v]; simp⟩
              simp only [htK, hne, ↓reduceIte, Lemma.Link.RoomUnit.contains_usize, bind_ok, hd,
                Bool.false_eq_true, h2]
        · exact ⟨N, by simp only [htK, ↓reduceIte], .inl ⟨.inl htK,rfl⟩, Or.inl rfl, fun h => absurd h htK⟩
      rw [hN', bind_ok, hi1, bind_ok, spec_ok]
      dsimp only
      have hpre' : N.val <+: N'.val := by
        rcases hcase with e1 | ⟨-, -, -, e1⟩
        · rw [e1]
        · rw [e1]; exact List.prefix_append _ _
      refine ⟨by rw [hi1v]; exact .next row hy hkN change hpre',
        by omega, by omega, hpre.trans hpre', ?_, ?_, ?_, ?_, by omega⟩
      · rcases hcase with e1 | ⟨-, -, hm, e1⟩ <;> rw [e1]
        · exact hnd1
        · exact List.nodup_append.mpr ⟨hnd1, List.nodup_singleton _,
            fun x hx z hz => by simp at hz; subst hz; exact fun h => hm (h ▸ hx)⟩
      · rcases hcase with e1 | ⟨-, -, -, e1⟩
        · rw [e1]; omega
        · rw [e1, List.length_append, List.length_singleton]; omega
      · intro x hx
        rcases hcase with e1 | ⟨htK, hf0, -, e1⟩
        · rw [e1] at hx; exact hfrom x hx
        · rw [e1] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hfrom x hx
          · simp only [List.mem_singleton] at hx
            subst hx
            exact Or.inr ⟨(x, r0, t), List.mem_of_getElem? hy, rfl, hf0, htK⟩
      · intro j h1 h2 z hz hzK hz0
        by_cases hji : j = i.val
        · subst hji
          rw [hy] at hz
          cases hz
          exact hin hzK hz0
        · exact hpre'.subset (hcl j h1 (by omega) z hz hzK hz0)
    · have hge : v.val.length ≤ i.val := by
        have : ¬ i.val < v.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      refine ⟨by simpa only [show i.val = v.val.length by omega] using row, hpre, hnd1, by omega, hfrom, fun j h1 z hz => hcl j h1 ?_ z hz⟩
      exact (List.getElem?_eq_some_iff.mp hz).1.trans_le hge
  · exact ⟨.first, le_rfl, he, List.prefix_refl _, hnd, by simp, fun x hx => Or.inl hx,
      fun j h1 h2 => absurd h2 (by simp only at h2 ⊢; omega)⟩

/-- **The second loop of `globals`**: from `N0` (distinct roots), the least list of roots closed
under the edges (`NeedClosed`) that holds `N0`, each root of it from `N0` or an edge into it
(`NeedFrom`). -/
theorem needed_spec (v : alloc.vec.Vec (Usize × Usize × Usize)) (N0 : alloc.vec.Vec Usize)
    (hnd : N0.val.Nodup) (hroom : N0.val.length + 2 * v.val.length < Usize.max) :
    eval.query.machine.Machine.globals_loop1 v N0 0#usize ⦃ r =>
      NeedScan v N0 r.val.length r ∧ N0.val <+: r.val ∧ r.val.Nodup ∧ NeedFrom v.val N0.val r.val ∧ NeedClosed v.val r.val ∧
      r.val.length ≤ N0.val.length + v.val.length ⦄ := by
  unfold eval.query.machine.Machine.globals_loop1
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × Usize => N0.val.length + v.val.length - q.2.val)
    (inv := fun q => NeedScan v N0 q.2.val q.1 ∧ N0.val <+: q.1.val ∧ q.1.val.Nodup ∧ NeedFrom v.val N0.val q.1.val ∧
      q.2.val ≤ q.1.val.length ∧ q.1.val.length ≤ N0.val.length + v.val.length ∧
      ∀ j K, j < q.2.val → q.1.val[j]? = some K → ∀ y ∈ v.val, y.2.2 = K → y.1 ≠ 0#usize →
        y.1 ∈ q.1.val)
  · rintro ⟨N, k⟩ ⟨scan, hpre, hnd1, hfrom, hkl, hlen, hcl⟩
    dsimp only at hpre hnd1 hfrom hkl hlen hcl ⊢
    unfold eval.query.machine.Machine.globals_loop1.body
    by_cases hlt : k < alloc.vec.Vec.len N
    · have hlt' : k.val < N.val.length := by simpa [alloc.vec.Vec.len] using hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨K, hK⟩ : ∃ K, N.val[k.val]? = some K := ⟨_, List.getElem?_eq_getElem hlt'⟩
      refine spec_bind (QueryWorld.with_call (needed_inner_spec v N hK 0#usize hnd1 (by omega) (by simp))) ?_
      rintro N' ⟨inner,row,hpre', hnd', -, hfrom', hcl'⟩
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
      replace hk1v : k1.val = k.val + 1 := by simpa using hk1v
      rw [hk1, bind_ok, spec_ok]
      dsimp only
      have hKN : K ∈ N.val := List.mem_of_getElem? hK
      have hF : NeedFrom v.val N0.val N'.val := by
        intro x hx
        rcases hfrom' x hx with hx | ⟨y, hy, h1, h2, h3⟩
        · rcases hfrom x hx with h | ⟨e, he, e1, e2, e3⟩
          · exact Or.inl h
          · exact Or.inr ⟨e, he, e1, e2, hpre'.subset e3⟩
        · exact Or.inr ⟨y, hy, h1, h2, by rw [h3]; exact hpre'.subset hKN⟩
      have hL : N'.val.length ≤ N0.val.length + v.val.length :=
        need_length_le hnd' fun x hx => by
          rcases hF x hx with h | ⟨e, he, e1, -, -⟩
          · exact Or.inl h
          · exact Or.inr ⟨e, he, e1⟩
      refine ⟨⟨by rw [hk1v]; exact .next scan inner row hpre', hpre.trans hpre', hnd', hF, by rw [hk1v]; have := hpre'.length_le; omega, hL,
        fun j K' hj hjK y hy hyK hy0 => ?_⟩, by omega⟩
      rw [hk1v] at hj
      by_cases hjk : j = k.val
      · subst hjk
        rw [Lemma.Link.QueryWorld.getElem?_of_prefix hpre' hK] at hjK
        cases hjK
        obtain ⟨m, hml, hm⟩ := List.getElem_of_mem hy
        exact hcl' m (Nat.zero_le _) y (by rw [← hm]; exact List.getElem?_eq_getElem hml) hyK hy0
      · have hjN : N.val[j]? = some K' := by
          have hjl : j < N.val.length := by omega
          rw [List.getElem?_eq_getElem hjl]
          rw [Lemma.Link.QueryWorld.getElem?_of_prefix hpre' (List.getElem?_eq_getElem hjl)] at hjK
          exact hjK
        exact hpre'.subset (hcl j K' (by omega) hjN y hy hyK hy0)
    · have hge : N.val.length ≤ k.val := by
        have : ¬ k.val < N.val.length := by simpa [alloc.vec.Vec.len] using hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      refine ⟨by simpa only [show k.val = N.val.length by omega] using scan, hpre, hnd1, hfrom, fun K hK y hy hyK hy0 => ?_, hlen⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hK
      exact hcl j _ (by omega) (List.getElem?_eq_getElem hj) y hy hyK hy0
  · exact ⟨.start, List.prefix_refl _, hnd, fun x hx => Or.inl hx, by simp, by simp,
      fun j _ hj => absurd hj (by simp)⟩

end Lemma.Link.QueryClose
