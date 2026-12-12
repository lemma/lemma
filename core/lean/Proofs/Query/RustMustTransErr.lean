module
public import Proofs.Query.RustMustTransOk

/-! Part C10b of goal 5, run 2: **the places a top needs, pushed, keep the invariant of the loop of
`must`** (`LI_err`): the top is under way below them, each lower than it in `m`; the new top has no
set and is not under way; the potential goes up. -/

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

/-- **The places a top needs, pushed, keep the invariant.** -/
theorem LI_err (P : MPrem w A G Ask Stk m D K) (hH : Grows H)
    (hB : B = H^[4 * D.card + 2] (wl W0 heap0 ps0 T0)) {W W1 : eval.query.world.World}
    {heap heap1 : eval.heap.Heap} {kt : eval.table.KeyTable}
    {sets : alloc.vec.Vec eval.query.machine.KeySet} {wt wt1 : alloc.vec.Vec Bool}
    {st st1 : alloc.vec.Vec Usize} {ps ps1 : List Place} {T T1 : List Key}
    (h : LI nodes ctx w A G Stk m D H W0 heap0 ps0 T0 B c0 W heap kt sets wt st ps T)
    {t : Usize} {st0 : List Usize} (hst : st.val = st0 ++ [t]) (ht : keyGet kt t.val 0 0 = none)
    {σt πt : Place} (hπt : ps[t.val]? = some πt) (hSt : Stk T σt) (hdt : Done w T σt πt)
    (hst1 : MStep nodes ctx w false G W heap ps T W1 heap1 ps1 T1)
    (hwl1 : wl W1 heap1 ps1 T1 ≤ H (wl W heap ps T))
    (hms1 : MustsRep heap1 w A ps1 ⟨kt, sets, wt1⟩) {k : Nat}
    (hl : t.val < (wt.val ++ List.replicate k false).length)
    (hlm : (wt.val ++ List.replicate k false).length ≤ max wt.val.length (t.val + 1))
    (hwt1 : wt1.val = (wt.val ++ List.replicate k false).set t.val true)
    {ids0 : List Usize} {cq : Usize} {πq : Place}
    (hst1v : st1.val = st.val ++ ids0 ++ [cq]) (hids : ids0.length ≤ H (wl W heap ps T))
    (hcq : ps1[cq.val]? = some πq) (hcqn : ∃ c : Nat, ps1[c]? = some πq ∧ keyGet kt c 0 0 = none)
    (hQ : ∀ c ∈ ids0 ++ [cq], ∃ π, ps1[c.val]? = some π ∧
      ∃ σ, MustNeeds w πt σ ∧ Done w T1 σ π) :
    LI nodes ctx w A G Stk m D H W0 heap0 ps0 T0 B c0 W1 heap1 kt sets wt1 st1 ps1 T1 ∧
      pot D ps kt wt.val st.val < pot D ps1 kt wt1.val st1.val := by
  have hM := h.step.state
  have hnd := hM.rep.table.2.1
  have hnd1 := hst1.state.rep.table.2.1
  have hG1 := hst1.state.run
  have hpre := hst1.pre
  have htpre := hst1.tpre
  have htl : t.val < ps.length := (List.getElem?_eq_some_iff.mp hπt).1
  have hD : πt ∈ D := P.inD T σt πt hM.run hSt hdt
  have hw1 : ∀ c, wt1.val[c]? = some true ↔ c = t.val ∨ wt.val[c]? = some true :=
    wait_true hwt1 hl
  have hlt1 : ∀ π, (∃ σ, MustNeeds w πt σ ∧ Done w T1 σ π) → m π < m πt := by
    rintro π ⟨σ, hn, hd⟩
    exact P.lt T1 σt πt σ π hG1 (P.mono T T1 σt htpre hSt) (done_prefix htpre hdt) hn hd
  have hπt1 : ps1[t.val]? = some πt := by
    obtain ⟨u, hu⟩ := hpre
    rw [← hu]
    exact getElem?_append_of hπt
  have hlen : st.val.length = st0.length + 1 := by rw [hst]; simp
  -- the new top
  have hcqk : keyGet kt cq.val 0 0 = none := by
    obtain ⟨c, hc, hn⟩ := hcqn
    have : c = cq.val := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hc).1 hnd1).mp
      (hc.trans hcq.symm)
    rw [← this]
    exact hn
  have hcqw : wt1.val[cq.val]? ≠ some true := by
    obtain ⟨π, hπ, hq⟩ := hQ cq (by simp)
    exact no_wait P h hst hπt hSt hdt hpre htpre hG1 hw1 cq.val π hπ hq
  -- potential
  have hC : (D.filter (CP ps1 kt)).card = (D.filter (CP ps kt)).card :=
    congrArg Finset.card (filter_CP_ext hpre (kt_lt h.rep))
  have hW : (D.filter (WtP ps1 wt1.val)).card =
      (D.filter (WtP ps wt.val)).card + (if wt.val[t.val]? = some true then 0 else 1) := by
    rw [filter_WtP_ext hpre (fun c hc => by
      rcases (hw1 c).mp hc with rfl | hc
      · exact htl
      · exact h.wt_lt c hc)]
    exact card_WtP_wait hnd hπt hD hw1
  have htn0 : topNew kt wt.val st.val = if wt.val[t.val]? = some true then 0 else 1 := by
    rw [hst]
    exact topNew_top ht
  have htn1 : topNew kt wt1.val st1.val = 1 := by
    unfold topNew
    split_ifs with hx
    · rfl
    · exact absurd ⟨cq, by rw [hst1v]; simp, hcqk, hcqw⟩ hx
  have hpot : pot D ps kt wt.val st.val < pot D ps1 kt wt1.val st1.val := by
    unfold pot
    rw [hC, hW, htn0, htn1]
    split_ifs <;> omega
  -- the ids of the stack
  have hold : ∀ c ∈ st.val, c.val < ps.length := by
    intro c hc
    obtain ⟨-, π, hπ, -⟩ := h.stk c hc
    exact (List.getElem?_eq_some_iff.mp hπ).1
  have hnew : ∀ (j : Nat) (c' : Usize), st.val.length ≤ j → st1.val[j]? = some c' →
      ∃ π, ps1[c'.val]? = some π ∧ ∃ σ, MustNeeds w πt σ ∧ Done w T1 σ π := by
    intro j c' hj hc'
    rw [hst1v, List.append_assoc, List.getElem?_append_right hj] at hc'
    exact hQ c' (List.mem_of_getElem? hc')
  have hst1old : ∀ (j : Nat) (c' : Usize), j < st.val.length → st1.val[j]? = some c' → st.val[j]? = some c' := by
    intro j c' hj hc'
    rwa [hst1v, List.append_assoc, List.getElem?_append_left hj] at hc'
  have hst1st : ∀ (j : Nat) (c' : Usize), st.val[j]? = some c' → st1.val[j]? = some c' := by
    intro j c' hc'
    rw [hst1v, List.append_assoc]
    exact getElem?_append_of hc'
  refine ⟨⟨h.step.trans hst1, hms1, fun c hc => ?_, fun c hc => stackOK_mono P htpre hpre (h.cmp c hc),
    fun c hc => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpot⟩
  · rw [hst1v, List.append_assoc] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact stackOK_mono P htpre hpre (h.stk c hc)
    · obtain ⟨π, hπ, σ, hn, hd⟩ := hQ c hc
      exact ⟨σ, π, hπ, (P.need T1 σt πt σ hG1 (P.mono T T1 σt htpre hSt)
        (done_prefix htpre hdt) hn).2, hd⟩
  · -- under way
    have hct : c = t.val ∨ wt.val[c]? = some true := (hw1 c).mp hc
    have hkn : keyGet kt c 0 0 = none := by
      rcases hct with rfl | hc
      · exact ht
      · exact (h.wtg c hc).1
    refine ⟨hkn, ?_⟩
    by_cases hctop : c = t.val
    · subst hctop
      refine ⟨st0.length, t, hst1st _ _ (by rw [hst]; simp), rfl, ?_⟩
      intro j c' π π' hij hj hπ' hπ
      rw [hπt1] at hπ
      cases hπ
      obtain ⟨π'', hπ'', hq⟩ := hnew j c' (by omega) hj
      rw [hπ''] at hπ'
      cases hπ'
      exact hlt1 _ hq
    · have hwc := hct.resolve_left hctop
      obtain ⟨-, i, c', hi, hc', hb⟩ := h.wtg c hwc
      have hcl := h.wt_lt c hwc
      have hil : i < st0.length := by
        by_contra hil
        rw [hst, List.getElem?_append_right (by omega)] at hi
        have hi0 : i - st0.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp hi).1
          simp at this
          omega
        rw [hi0] at hi
        cases hi
        exact hctop hc'.symm
      refine ⟨i, c', hst1st _ _ hi, hc', ?_⟩
      intro j c'' π π' hij hj hπ' hπ
      obtain ⟨u, hu⟩ := hpre
      rw [← hu, List.getElem?_append_left hcl] at hπ
      by_cases hjl : j < st.val.length
      · have hj' := hst1old j c'' hjl hj
        have hc''l := hold c'' (List.mem_of_getElem? hj')
        rw [← hu, List.getElem?_append_left hc''l] at hπ'
        exact hb j c'' π π' hij hj' hπ' hπ
      · obtain ⟨π'', hπ'', hq⟩ := hnew j c'' (by omega) hj
        rw [hπ''] at hπ'
        cases hπ'
        have h1 := hlt1 _ hq
        have h2 := hb st0.length t π πt hil (by rw [hst]; simp) hπt hπ
        exact lt_trans h1 h2
  · rcases h.bot with hb | ⟨c', h0, hc'⟩
    · exact Or.inl hb
    · exact Or.inr ⟨c', hst1st _ _ h0, hc'⟩
  · rw [← Nat.succ_le_iff] at hpot
    refine hwl1.trans ?_
    have := hH.1 h.wlb
    rw [← Function.iterate_succ_apply' H] at this
    exact this.trans (iterate_le_iterate hH hpot _)
  · -- the length of the stack
    have hpl : pot D ps1 kt wt1.val st1.val ≤ 4 * D.card + 1 :=
      pot_le st1.val hnd1 (fun c hc => by
        rcases (hw1 c).mp hc with rfl | hc
        · exact ht
        · exact (h.wtg c hc).1)
    have hidsB : ids0.length ≤ B := by
      refine hids.trans ?_
      have := hH.1 h.wlb
      rw [← Function.iterate_succ_apply' H] at this
      rw [hB]
      exact this.trans (iterate_le_iterate hH (by omega) _)
    have h1 := h.slen
    have h3 := Nat.mul_le_mul_right (B + 1) (Nat.succ_le_of_lt hpot)
    have hl1 : st1.val.length = st.val.length + ids0.length + 1 := by
      rw [hst1v, List.length_append, List.length_append, List.length_singleton]
    rw [Nat.succ_mul] at h3
    omega
  · exact h.setsl.trans hpot.le
  · exact h.entl.trans hpot.le
  · rw [hwt1, List.length_set]
    have := hpre.length_le
    have := h.wtl
    omega

end Lemma.Link.QueryMust
