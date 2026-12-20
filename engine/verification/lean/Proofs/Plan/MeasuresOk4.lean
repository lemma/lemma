module
public import Proofs.Plan.MeasuresOk3

/-! The breadth-first search of `linked` (`engine/src/core/plan/measures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open Lemma.Ir

/-- The list holds each definition once, and they are definitions that hold a table of the measure. -/
def HoldsOk (P : Program) (m : Nat) (hs : List Usize) : Prop :=
  (hs.map (·.val)).Nodup ∧ ∀ x ∈ hs, x.val ∈ P.holders m

theorem mo_linked_inner {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (m : Usize) (hs : alloc.vec.Vec Usize)
    (hhs : HoldsOk P m.val hs.val) (q : Usize) (seen : alloc.vec.Vec Usize) (sq : Usize)
    (hsq : seen.val[q.val]? = some sq) (hsqh : sq.val ∈ P.holders m.val)
    (hnd : (seen.val.map (·.val)).Nodup) (hsub : ∀ x ∈ seen.val, x ∈ hs.val) (k : Usize)
    (hk : k.val ≤ hs.val.length)
    (hdone : ∀ k' < k.val, ∀ y, hs.val[k']? = some y → P.Shares m.val sq.val y.val → y ∈ seen.val) :
    plan.measures.linked_loop0_loop0 rp m hs seen q k ⦃ seen' =>
      seen.val <+: seen'.val ∧ (seen'.val.map (·.val)).Nodup ∧ (∀ x ∈ seen'.val, x ∈ hs.val) ∧
        (∀ x ∈ seen'.val, x ∈ seen.val ∨ P.Shares m.val sq.val x.val) ∧
        ∀ k' < hs.val.length, ∀ y, hs.val[k']? = some y → P.Shares m.val sq.val y.val →
          y ∈ seen'.val ⦄ := by
  have hmax : hs.val.length ≤ Usize.max := hs.property
  unfold plan.measures.linked_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (qq : alloc.vec.Vec Usize × Usize) => hs.val.length - qq.2.val)
    (inv := fun qq => qq.2.val ≤ hs.val.length ∧ seen.val <+: qq.1.val ∧
      (qq.1.val.map (·.val)).Nodup ∧ (∀ x ∈ qq.1.val, x ∈ hs.val) ∧
      (∀ x ∈ qq.1.val, x ∈ seen.val ∨ P.Shares m.val sq.val x.val) ∧
      ∀ k' < qq.2.val, ∀ y, hs.val[k']? = some y → P.Shares m.val sq.val y.val → y ∈ qq.1.val)
  · rintro ⟨s1, j⟩ ⟨hj, hpre, hnd1, hsub1, hsh1, hdn1⟩
    simp only at hj hpre hnd1 hsub1 hsh1 hdn1
    dsimp only
    unfold plan.measures.linked_loop0_loop0.body
    by_cases hlt : j.val < hs.val.length
    · have hl2 : j < alloc.vec.Vec.len hs := by scalar_tac
      simp only [hl2, ↓reduceIte]
      have hel : hs.val[j.val]? = some hs.val[j.val] := List.getElem?_eq_getElem hlt
      rw [Lemma.Link.vec_at j hel]
      simp only [bind_ok]
      have hyh : hs.val[j.val] ∈ hs.val := List.getElem_mem hlt
      generalize hyd : hs.val[j.val] = y at hyh hel ⊢
      have hyholds := hhs.2 y hyh
      have hlenhs : ∀ s2 : List Usize, (s2.map (·.val)).Nodup → (∀ x ∈ s2, x ∈ hs.val) → y ∉ s2 →
          s2.length < hs.val.length := by
        intro s2 hn2 hs2 hy2
        have hnd3 : ((y :: s2).map (·.val)).Nodup := by
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hn2⟩
          intro hm
          obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hm
          exact hy2 (by have : z = y := UScalar.eq_of_val_eq hzy; exact this ▸ hz)
        have hsp := List.subperm_of_subset hnd3 (by
          intro a ha
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_map.mpr ⟨_, hyh, rfl⟩
          · exact List.mem_map.mpr ⟨z, hs2 z hz, rfl⟩ : (y :: s2).map (·.val) ⊆ hs.val.map (·.val))
        have := hsp.length_le
        simp at this
        omega
      step with Lemma.Link.Tt_contains_slice (alloc.vec.Vec.deref s1) y as ⟨b, hb⟩
      have hb' : b = true ↔ y ∈ s1.val := by simpa [alloc.vec.Vec.deref] using hb
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte, bind_ok]
        have hys : y ∈ s1.val := hb'.mp hbt
        step as ⟨j', hj'⟩
        refine ⟨by omega, hpre, hnd1, hsub1, hsh1, ?_, by omega⟩
        intro k' hk' y' hy' hsh
        rcases Nat.lt_or_ge k' j.val with hl | hl
        · exact hdn1 k' hl y' hy' hsh
        · have : k' = j.val := by omega
          subst this
          rw [hel] at hy'
          have := Option.some.inj hy'
          rw [← this]; exact hys
      · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        have hyn : y ∉ s1.val := fun hh => hbt (hb'.mpr hh)
        have hsq1 : s1.val[q.val]? = some sq := by
          obtain ⟨t, ht⟩ := hpre
          have := (List.getElem?_eq_some_iff.mp hsq).1
          rw [← ht, List.getElem?_append_left this]; exact hsq
        have hiu : s1.index_usize q = ok sq := by simp [alloc.vec.Vec.index_usize, hsq1]
        rw [hiu]
        simp only [bind_ok]
        have hsqd : sq.val < P.definitions.length := mo_holders_lt hsqh
        have hyd' : y.val < P.definitions.length := mo_holders_lt hyholds
        obtain ⟨D, hD⟩ : ∃ D, P.definitions[sq.val]? = some D :=
          ⟨_, List.getElem?_eq_getElem hsqd⟩
        obtain ⟨E, hE⟩ : ∃ E, P.definitions[y.val]? = some E :=
          ⟨_, List.getElem?_eq_getElem hyd'⟩
        step with mo_shares_spec h m sq y D E hD hE as ⟨b1, hb1⟩
        by_cases hb1t : b1 = true
        · simp only [hb1t, ↓reduceIte]
          have hshy : P.Shares m.val sq.val y.val := hb1.mp hb1t
          have hlt2 : s1.val.length < Usize.max := by
            have := hlenhs s1.val hnd1 hsub1 hyn; omega
          step as ⟨s2, hs2⟩
          step as ⟨j', hj'⟩
          refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, by omega⟩
          · rw [hs2]; exact hpre.trans (List.prefix_append _ _)
          · rw [hs2]; simp only [List.map_append, List.map_cons, List.map_nil]
            refine List.Nodup.append hnd1 (List.nodup_singleton _) ?_
            intro a ha hb2
            simp only [List.mem_singleton] at hb2
            obtain ⟨z, hz, hza⟩ := List.mem_map.mp ha
            apply hyn
            have : z = y := UScalar.eq_of_val_eq (hza.trans hb2)
            exact this ▸ hz
          · rw [hs2]; intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hsub1 x hx
            · simp at hx; subst hx; exact hyh
          · rw [hs2]; intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hsh1 x hx
            · simp at hx; subst hx; exact Or.inr hshy
          · rw [hs2]; intro k' hk' y' hy' hsh
            rcases Nat.lt_or_ge k' j.val with hl | hl
            · exact List.mem_append_left _ (hdn1 k' hl y' hy' hsh)
            · have : k' = j.val := by omega
              subst this
              rw [hel] at hy'
              have := Option.some.inj hy'
              rw [← this]; simp
        · simp only [hb1t, Bool.false_eq_true, ↓reduceIte]
          have hnsh : ¬ P.Shares m.val sq.val y.val := fun hh => hb1t (hb1.mpr hh)
          step as ⟨j', hj'⟩
          refine ⟨by omega, hpre, hnd1, hsub1, hsh1, ?_, by omega⟩
          intro k' hk' y' hy' hsh
          rcases Nat.lt_or_ge k' j.val with hl | hl
          · exact hdn1 k' hl y' hy' hsh
          · have : k' = j.val := by omega
            subst this
            rw [hel] at hy'
            have := Option.some.inj hy'
            rw [← this] at hsh
            exact absurd hsh hnsh
    · have hl2 : ¬ j < alloc.vec.Vec.len hs := by scalar_tac
      simp only [hl2, ↓reduceIte, spec_ok]
      have : j.val = hs.val.length := by omega
      refine ⟨hpre, hnd1, hsub1, hsh1, ?_⟩
      intro k' hk' y hy hsh
      exact hdn1 k' (by omega) y hy hsh
  · refine ⟨hk, List.prefix_refl _, hnd, hsub, fun x hx => Or.inl hx, ?_⟩
    intro k' hk' y hy hsh
    exact hdone k' hk' y hy hsh

/-- Two definitions that hold a table of the measure and share a unit. -/
def LinkRel (P : Program) (m : Nat) (a b : Nat) : Prop :=
  a ∈ P.holders m ∧ b ∈ P.holders m ∧ P.Shares m a b

theorem mo_len_le {hs seen : List Usize} (hnd : (seen.map (·.val)).Nodup)
    (hsub : ∀ x ∈ seen, x ∈ hs) : seen.length ≤ hs.length := by
  have := List.subperm_of_subset hnd (by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨z, hsub z hz, rfl⟩ : seen.map (·.val) ⊆ hs.map (·.val))
  simpa using this.length_le

theorem mo_linked_outer {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (m : Usize) (hs : alloc.vec.Vec Usize)
    (hhs : HoldsOk P m.val hs.val) (h0 : Usize) (seen : alloc.vec.Vec Usize) (q : Usize)
    (hnd : (seen.val.map (·.val)).Nodup) (hsub : ∀ x ∈ seen.val, x ∈ hs.val)
    (hreach : ∀ x ∈ seen.val, Relation.ReflTransGen (LinkRel P m.val) h0.val x.val)
    (hq : q.val ≤ seen.val.length)
    (hproc : ∀ q' < q.val, ∀ sq, seen.val[q']? = some sq → ∀ y ∈ hs.val,
      P.Shares m.val sq.val y.val → y ∈ seen.val) :
    plan.measures.linked_loop0 rp m hs seen q ⦃ seen' =>
      seen.val <+: seen'.val ∧ (seen'.val.map (·.val)).Nodup ∧ (∀ x ∈ seen'.val, x ∈ hs.val) ∧
        (∀ x ∈ seen'.val, Relation.ReflTransGen (LinkRel P m.val) h0.val x.val) ∧
        ∀ sq ∈ seen'.val, ∀ y ∈ hs.val, P.Shares m.val sq.val y.val → y ∈ seen'.val ⦄ := by
  unfold plan.measures.linked_loop0
  apply loop.spec_decr_nat
    (measure := fun (qq : alloc.vec.Vec Usize × Usize) => hs.val.length - qq.2.val)
    (inv := fun qq => qq.2.val ≤ qq.1.val.length ∧ seen.val <+: qq.1.val ∧
      (qq.1.val.map (·.val)).Nodup ∧ (∀ x ∈ qq.1.val, x ∈ hs.val) ∧
      (∀ x ∈ qq.1.val, Relation.ReflTransGen (LinkRel P m.val) h0.val x.val) ∧
      ∀ q' < qq.2.val, ∀ sq, qq.1.val[q']? = some sq → ∀ y ∈ hs.val,
        P.Shares m.val sq.val y.val → y ∈ qq.1.val)
  · rintro ⟨s1, j⟩ ⟨hj, hpre, hnd1, hsub1, hr1, hp1⟩
    simp only at hj hpre hnd1 hsub1 hr1 hp1
    dsimp only
    unfold plan.measures.linked_loop0.body
    have hl1 : s1.val.length ≤ hs.val.length := mo_len_le hnd1 hsub1
    by_cases hlt : j.val < s1.val.length
    · have hl2 : j < alloc.vec.Vec.len s1 := by scalar_tac
      simp only [hl2, ↓reduceIte]
      obtain ⟨sq, hsq⟩ : ∃ sq, s1.val[j.val]? = some sq := ⟨_, List.getElem?_eq_getElem hlt⟩
      have hsqm : sq ∈ s1.val := List.mem_of_getElem? hsq
      have hsqh : sq.val ∈ P.holders m.val := hhs.2 sq (hsub1 sq hsqm)
      have hin := mo_linked_inner h m hs hhs j s1 sq hsq hsqh hnd1 hsub1 0#usize (by simp)
        (by intro k' hk'; simp at hk')
      step with hin as ⟨s2, hp2, hn2, hsb2, hsh2, hdn2⟩
      step as ⟨j', hj'⟩
      have hl2' : s2.val.length ≤ hs.val.length := mo_len_le hn2 hsb2
      have hsub12 : s1.val ⊆ s2.val := hp2.subset
      refine ⟨by have := hp2.length_le; omega, hpre.trans hp2, hn2, hsb2, ?_, ?_, by omega⟩
      · intro x hx
        rcases hsh2 x hx with hx | hx
        · exact hr1 x hx
        · exact (hr1 sq hsqm).tail ⟨hsqh, hhs.2 x (hsb2 x (by assumption)), hx⟩
      · intro q' hq' sq' hsq' y hy hsh
        rcases Nat.lt_or_ge q' j.val with hl | hl
        · have : s1.val[q']? = some sq' := by
            obtain ⟨t, ht⟩ := hp2
            rw [← ht] at hsq'
            have hq1 : q' < s1.val.length := by omega
            rw [List.getElem?_append_left hq1] at hsq'; exact hsq'
          exact hsub12 (hp1 q' hl sq' this y hy hsh)
        · have : q' = j.val := by omega
          subst this
          have : sq' = sq := by
            have h2 : s2.val[j.val]? = some sq := by
              obtain ⟨t, ht⟩ := hp2
              rw [← ht, List.getElem?_append_left hlt]; exact hsq
            rw [h2] at hsq'; exact (Option.some.inj hsq').symm
          subst this
          obtain ⟨k', hk', hk'y⟩ := List.getElem_of_mem hy
          exact hdn2 k' hk' y (by rw [List.getElem?_eq_getElem hk', hk'y]) hsh
    · have hl2 : ¬ j < alloc.vec.Vec.len s1 := by scalar_tac
      simp only [hl2, ↓reduceIte, spec_ok]
      have hjl : j.val = s1.val.length := by omega
      refine ⟨hpre, hnd1, hsub1, hr1, ?_⟩
      intro sq hsq y hy hsh
      obtain ⟨q', hq', hq'e⟩ := List.getElem_of_mem hsq
      exact hp1 q' (by omega) sq (by rw [List.getElem?_eq_getElem hq', hq'e]) y hy hsh
  · refine ⟨hq, List.prefix_refl _, hnd, hsub, hreach, hproc⟩

end Lemma.Link.Meas
