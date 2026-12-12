module
public import Proofs.Query.RustMustTrans2

/-! Part C10b of goal 5, run 2: **a set computed keeps the invariant of the loop of `must`**
(`LI_ok`): the top gets its set, is no more under way and is popped; the potential goes up. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

variable {β : Type} [Preorder β] {Ask Stk : List Key → Place → Prop} {m : Place → β}
  {D : Finset Place} {K : Nat} {H : Nat → Nat} {W0 : eval.query.world.World}
  {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key} {B c0 : Nat}

/-- The ids with a set after inserting that of `t`. -/
theorem kt_inserted {kt kt1 : eval.table.KeyTable} {t i : Usize} {b : Bool}
    (hins : Inserted kt (t, 0#usize, 0#usize) i (b, kt1)) (c : Nat) :
    keyGet kt1 c 0 0 = (keyGet kt c 0 0).or (if c = t.val then some i.val else none) := by
  rw [keyGet_inserted hins]
  congr 1
  by_cases h : c = t.val
  · subst h
    simp
  · simp [Ne.symm h, h]

/-- **A set computed keeps the invariant.** -/
theorem LI_ok (P : MPrem w A G Ask Stk m D K) (hH : Grows H) {W W1 : eval.query.world.World}
    {heap heap1 : eval.heap.Heap} {kt kt1 : eval.table.KeyTable}
    {sets sets1 : alloc.vec.Vec eval.query.machine.KeySet} {wt wt2 : alloc.vec.Vec Bool}
    {st st' : alloc.vec.Vec Usize} {ps ps1 : List Place} {T T1 : List Key}
    (h : LI nodes ctx w A G Stk m D H W0 heap0 ps0 T0 B c0 W heap kt sets wt st ps T)
    {t : Usize} {st0 : List Usize} (hst : st.val = st0 ++ [t]) (ht : keyGet kt t.val 0 0 = none)
    {πt : Place} (hπt : ps[t.val]? = some πt)
    (hst1 : MStep nodes ctx w false G W heap ps T W1 heap1 ps1 T1)
    (hwl1 : wl W1 heap1 ps1 T1 ≤ H (wl W heap ps T))
    (hms1 : MustsRep heap1 w A ps1 ⟨kt, sets, wt⟩)
    {s : eval.query.machine.KeySet} (hks : KSet heap1 s (mustRule w (mustSet w A) πt))
    {i1 : Usize} (hi1 : i1.val = sets.val.length) {b : Bool}
    (hins : Inserted kt (t, 0#usize, 0#usize) i1 (b, kt1)) (hwk : WfKeyTable kt1)
    (hsets : sets1.val = sets.val ++ [s]) {k : Nat}
    (hl : t.val < (wt.val ++ List.replicate k false).length)
    (hlm : (wt.val ++ List.replicate k false).length ≤ max wt.val.length (t.val + 1))
    (hwt2 : wt2.val = ((wt.val ++ List.replicate k false).set t.val true).set t.val false)
    (hst' : st'.val = st0) :
    LI nodes ctx w A G Stk m D H W0 heap0 ps0 T0 B c0 W1 heap1 kt1 sets1 wt2 st' ps1 T1 ∧
      pot D ps kt wt.val st.val < pot D ps1 kt1 wt2.val st'.val := by
  have hM := h.step.state
  have hnd := hM.rep.table.2.1
  have htmem : t ∈ st.val := by rw [hst]; simp
  obtain ⟨σt, πt', hπt', hSt, hdt⟩ := h.stk t htmem
  rw [hπt] at hπt'
  cases hπt'
  have htl : t.val < ps.length := (List.getElem?_eq_some_iff.mp hπt).1
  have hD : πt ∈ D := P.inD T σt πt hM.run hSt hdt
  have hk1 : ∀ c, keyGet kt1 c 0 0 ≠ none ↔ keyGet kt c 0 0 ≠ none ∨ c = t.val := by
    intro c
    rw [kt_inserted hins c]
    by_cases hc : c = t.val
    · subst hc
      simp
    · cases keyGet kt c 0 0 <;> simp [hc]
  have hw2 : ∀ c, wt2.val[c]? = some true ↔ c ≠ t.val ∧ wt.val[c]? = some true := by
    intro c
    rw [hwt2, set_false_true (by rw [List.length_set]; exact hl)]
    constructor
    · rintro ⟨hc, hw⟩
      refine ⟨hc, ?_⟩
      rw [wait_true rfl hl c] at hw
      exact hw.resolve_left hc
    · rintro ⟨hc, hw⟩
      exact ⟨hc, (wait_true rfl hl c).mpr (Or.inr hw)⟩
  have hpre := hst1.pre
  have htpre := hst1.tpre
  -- potential
  have hC : (D.filter (CP ps1 kt1)).card = (D.filter (CP ps kt)).card + 1 := by
    rw [filter_CP_ext hpre (fun c hc => by
      rcases (hk1 c).mp hc with hc | rfl
      · exact kt_lt h.rep c hc
      · exact htl)]
    exact card_CP_insert hnd hπt hD ht hk1
  have hW : (D.filter (WtP ps wt.val)).card ≤ (D.filter (WtP ps1 wt2.val)).card + 1 := by
    rw [filter_WtP_ext hpre (fun c hc => h.wt_lt c ((hw2 c).mp hc).2)]
    exact card_WtP_drop hπt (fun c hc hw => (hw2 c).mpr ⟨hc, hw⟩)
  have htn := topNew_le kt wt.val st.val
  have hpot : pot D ps kt wt.val st.val < pot D ps1 kt1 wt2.val st'.val := by
    unfold pot
    omega
  have hbelow : ∀ c, wt2.val[c]? = some true → ∃ (i : Nat) (c' : Usize), st'.val[i]? = some c' ∧
      c'.val = c ∧ Below m ps1 st'.val i c := by
    intro c hc
    obtain ⟨hct, hwc⟩ := (hw2 c).mp hc
    obtain ⟨-, i, c', hi, hc', hb⟩ := h.wtg c hwc
    have hil : i < st0.length := by
      by_contra hil
      rw [hst, List.getElem?_append_right (by omega)] at hi
      have hi0 : i - st0.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        simp at this
        omega
      rw [hi0] at hi
      cases hi
      exact hct hc'.symm
    refine ⟨i, c', ?_, hc', below_ext hpre (h.wt_lt c hwc)
      (fun c'' hm => ?_) (fun j c'' _ hj => ?_) hb⟩
    · rw [hst', ← List.getElem?_append_left hil, ← hst]
      exact hi
    · obtain ⟨-, π, hπ, -⟩ := h.stk c'' (by rw [hst]; rw [hst'] at hm; simp [hm])
      exact (List.getElem?_eq_some_iff.mp hπ).1
    · rw [hst', ← List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1, ← hst] at hj
      exact hj
  refine ⟨⟨h.step.trans hst1, ⟨hwk, fun a b' c' k' hk' => ?_⟩, fun c hc => ?_,
    fun c hc => ?_, fun c hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpot⟩
  · -- the sets
    rw [keyGet_inserted hins] at hk'
    cases hold : keyGet kt a b' c' with
    | some k0 =>
      rw [hold, Option.some_or] at hk'
      have e := Option.some.inj hk'
      subst e
      obtain ⟨hb, hc, π, s0, hπ, hs0, hS⟩ := hms1.2 a b' c' k0 hold
      refine ⟨hb, hc, π, s0, hπ, ?_, hS⟩
      rw [hsets]
      exact getElem?_append_of hs0
    | none =>
      rw [hold, Option.none_or] at hk'
      split_ifs at hk' with hkey
      obtain ⟨ha, hb, hc⟩ := hkey
      cases hk'
      refine ⟨by simpa using hb.symm, by simpa using hc.symm, πt, s, ?_, ?_, ?_⟩
      · rw [← ha]
        obtain ⟨u, hu⟩ := hpre
        rw [← hu]
        exact getElem?_append_of hπt
      · rw [hsets, hi1]
        simp
      · rw [P.eq T1 σt πt hst1.state.run (P.mono T T1 σt htpre hSt) (done_prefix htpre hdt)]
        exact hks
  · exact stackOK_mono P htpre hpre (h.stk c (by rw [hst]; rw [hst'] at hc; simp [hc]))
  · rcases (hk1 c).mp hc with hc | rfl
    · exact stackOK_mono P htpre hpre (h.cmp c hc)
    · exact stackOK_mono P htpre hpre (h.stk t htmem)
  · obtain ⟨hct, hwc⟩ := (hw2 c).mp hc
    refine ⟨?_, hbelow c hc⟩
    rw [kt_inserted hins, (h.wtg c hwc).1]
    simp [hct]
  · rcases h.bot with hb | ⟨c', h0, hc'⟩
    · exact Or.inl ((hk1 c0).mpr (Or.inl hb))
    · rw [hst] at h0
      cases st0 with
      | nil =>
        simp at h0
        subst h0
        exact Or.inl ((hk1 c0).mpr (Or.inr hc'.symm))
      | cons a st2 =>
        refine Or.inr ⟨c', ?_, hc'⟩
        rw [hst']
        simpa using h0
  · rw [← Nat.succ_le_iff] at hpot
    refine hwl1.trans ?_
    have := hH.1 h.wlb
    rw [← Function.iterate_succ_apply' H] at this
    exact this.trans (iterate_le_iterate hH hpot _)
  · have h1 := h.slen
    have h2 : st'.val.length < st.val.length := by rw [hst, hst']; simp
    have h3 := Nat.mul_le_mul_right (B + 1) hpot.le
    omega
  · have := h.setsl
    rw [hsets, List.length_append, List.length_singleton]
    omega
  · have := h.entl
    have hle : kt1.entries.val.length ≤ kt.entries.val.length + 1 := by
      rcases hins with ⟨-, -, he⟩ | ⟨-, -, he⟩
      · rw [he, List.length_append, List.length_singleton]
      · cases he
        omega
    omega
  · rw [hwt2, List.length_set, List.length_set]
    have := hpre.length_le
    have := h.wtl
    omega

end Lemma.Link.QueryMust
