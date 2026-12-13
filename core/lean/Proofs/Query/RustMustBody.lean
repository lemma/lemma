module
public import Proofs.Query.RustMustTransErr

/-! Part C10b of goal 5, run 2: **the loop of `must`** (`must_loop`, `machine.rs`): one turn keeps
the invariant `LI` and lowers `(4 |D| + 2 - pot, length of the stack)` (`must_body_spec`); at the
end the entry id has its set (`must_loop_spec`). The panic of `push_needs` is impossible
(`no_wait`). The room: `(4 |D| + 3) (B + 1) + 2 B + 4 ≤ Usize.max` with `B = H^[4 |D| + 2]` of the
measure of the world at the start, `H = compK ..` (one call of `compute`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {w : World} {A : Annotations}
  {G : List Key → Prop}

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem spec_of_eq {α : Type} {x : Result α} {v : α} (h : x = ok v) : x ⦃ fun r => r = v ⦄ := by
  rw [h, spec_ok]

variable {β : Type} [Preorder β] {Ask Stk : List Key → Place → Prop} {m : Place → β}
  {D : Finset Place} {K : Nat} {W0 : eval.query.world.World}
  {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key} {B c0 : Nat}

/-- A state of the loop and its measure. -/
def MI (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (Stk : List Key → Place → Prop) (m : Place → β) (D : Finset Place)
    (H : Nat → Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (T0 : List Key) (B c0 : Nat)
    (x : eval.query.world.World × eval.heap.Heap × eval.table.KeyTable ×
      alloc.vec.Vec eval.query.machine.KeySet × alloc.vec.Vec Bool × alloc.vec.Vec Usize)
    (d : Nat × Nat) : Prop :=
  ∃ W heap kt sets wt st ps T, x = (W, heap, kt, sets, wt, st) ∧
    LI nodes ctx w A G Stk m D H W0 heap0 ps0 T0 B c0 W heap kt sets wt st ps T ∧
    d = (4 * D.card + 2 - pot D ps kt wt.val st.val, st.val.length)

/-- What the loop gives: the entry id has its set, and one more step of the world stays below `B`. -/
def MPost (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World) (A : Annotations)
    (G : List Key → Prop) (H : Nat → Nat) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (T0 : List Key) (B c0 : Nat)
    (z : WTup (eval.heap.Heap × eval.table.KeyTable × alloc.vec.Vec eval.query.machine.KeySet ×
      alloc.vec.Vec Bool)) : Prop :=
  ∃ W heap kt sets wt ps T, z = tup W (heap, kt, sets, wt) ∧
    MStep nodes ctx w false G W0 heap0 ps0 T0 W heap ps T ∧ MustsRep heap w A ps ⟨kt, sets, wt⟩ ∧
    keyGet kt c0 0 0 ≠ none ∧ H (wl W heap ps T) ≤ B

/-- **One turn of the loop of `must`.** -/
theorem must_body_spec {gE g : Nat → Nat} (hwe : WfExprs nodes) (hgE : Monotone gE)
    (hg : Grows g) (hc : WCtx nodes ctx w) (hR : RecallFSpec nodes w false g)
    (hens : ∀ σ, EnsureAt nodes ctx w A false gE G Ask D σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    (P : MPrem w A G Ask Stk m D K)
    (hB : B = (compK gE g D K)^[4 * D.card + 2] (wl W0 heap0 ps0 T0))
    (hroom : (4 * D.card + 3) * (B + 1) + 2 * B + 4 ≤ Usize.max)
    (x : eval.query.world.World × eval.heap.Heap × eval.table.KeyTable ×
      alloc.vec.Vec eval.query.machine.KeySet × alloc.vec.Vec Bool × alloc.vec.Vec Usize)
    (d : Nat × Nat)
    (hx : MI nodes ctx w A G Stk m D (compK gE g D K) W0 heap0 ps0 T0 B c0 x d) :
    (fun (world1, heap1, kt1, v2, v3, stack1) =>
      eval.query.machine.must_loop.body world1 heap1 kt1 v2 v3 stack1) x ⦃ y =>
      match y with
      | .done z => MPost nodes ctx w A G (compK gE g D K) W0 heap0 ps0 T0 B c0 z
      | .cont x' => ∃ d', MI nodes ctx w A G Stk m D (compK gE g D K) W0 heap0 ps0 T0 B c0 x' d' ∧
          Prod.Lex (· < ·) (· < ·) d' d ⦄ := by
  set H := compK gE g D K with hHdef
  have hH : Grows H := grows_compK hgE hg D K
  obtain ⟨W, heap, kt, sets, wt, st, ps, T, rfl, h, rfl⟩ := hx
  have hM := h.step.state
  have hnd := hM.rep.table.2.1
  have hpl : pot D ps kt wt.val st.val ≤ 4 * D.card + 1 :=
    pot_le st.val hnd (fun c hc => (h.wtg c hc).1)
  have hwlB : wl W heap ps T ≤ B := by
    rw [hB]
    exact h.wlb.trans (iterate_le_iterate hH (by omega) _)
  have hHB : H (wl W heap ps T) ≤ B := by
    rw [hB]
    have := hH.1 h.wlb
    rw [← Function.iterate_succ_apply' H] at this
    exact this.trans (iterate_le_iterate hH (by omega) _)
  have hcells := cells_le_wl W heap ps T
  have hr1 : 4 * D.card + 3 ≤ (4 * D.card + 3) * (B + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hr2 : (4 * D.card + 3) * (B + 1) = (4 * D.card + 1) * (B + 1) + 2 * (B + 1) := by ring
  have hr3 : pot D ps kt wt.val st.val * (B + 1) ≤ (4 * D.card + 1) * (B + 1) :=
    Nat.mul_le_mul_right _ hpl
  dsimp only
  unfold eval.query.machine.must_loop.body
  rw [show alloc.vec.Vec.is_empty st = ok (decide (st.length = 0)) from rfl, bind_ok]
  by_cases hem : st.val = []
  · have hb : decide (st.length = 0) = true := by simp [alloc.vec.Vec.length, hem]
    rw [hb]
    simp only [↓reduceIte, spec_ok]
    refine ⟨W, heap, kt, sets, wt, ps, T, rfl, h.step, h.rep, ?_, hHB⟩
    rcases h.bot with hb | ⟨c', h0, -⟩
    · exact hb
    · rw [hem] at h0
      cases h0
  · have hb : decide (st.length = 0) = false := by simp [alloc.vec.Vec.length, hem]
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨st0, t, hst⟩ := (List.eq_nil_or_concat st.val).resolve_left hem
    rw [List.concat_eq_append] at hst
    have hlen : st.val.length = st0.length + 1 := by rw [hst]; simp
    obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len st) (y := 1#usize)
      (by simp [alloc.vec.Vec.len]; omega)
    have hi' : i.val = st0.length := by simp [alloc.vec.Vec.len] at hiv; omega
    rw [hi, bind_ok]
    have hti : st.val[i.val]? = some t := by rw [hst, hi']; simp
    rw [vec_index_ok hti, bind_ok]
    have htmem : t ∈ st.val := List.mem_of_getElem? hti
    obtain ⟨σt, πt, hπt, hSt, hdt⟩ := h.stk t htmem
    have htl : t.val < ps.length := (List.getElem?_eq_some_iff.mp hπt).1
    have hpsl : ps.length ≤ wl W heap ps T := by omega
    refine spec_bind (get_spec kt (t, 0#usize, 0#usize) h.rep.1) ?_
    intro o ho
    have hresize : ∀ st' : alloc.vec.Vec Usize, st'.val = st.val.resize i.val 0#usize →
        st'.val = st0 := by
      intro st' h'
      rw [h', Lemma.Link.QuerySearch.resize_eq_take _ _ _ (by omega), hst, hi']
      simp
    cases o with
    | some k =>
      have ht : keyGet kt t.val 0 0 ≠ none := by
        have hk : keyGet kt t.val 0 0 = some k.val := by simpa using ho.symm
        rw [hk]
        simp
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
      refine spec_bind (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i 0#usize (by rfl)) ?_
      intro st' hst'
      rw [spec_ok]
      obtain ⟨h', hpot⟩ := LI_pop hH h hst ht (hresize st' hst')
      refine ⟨_, ⟨W, heap, kt, sets, wt, st', ps, T, rfl, h', rfl⟩, ?_⟩
      have hl' : st'.val.length < st.val.length := by rw [hresize st' hst', hlen]; omega
      have hpl' : pot D ps kt wt.val st'.val ≤ 4 * D.card + 1 :=
        pot_le st'.val hnd (fun c hc => (h'.wtg c hc).1)
      by_cases he : pot D ps kt wt.val st'.val = pot D ps kt wt.val st.val
      · rw [he]
        exact Prod.Lex.right _ hl'
      · exact Prod.Lex.left _ _ (by omega)
    | none =>
      have ht : keyGet kt t.val 0 0 = none := by
        simpa using ho.symm
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have htmax : t.val < Usize.max := by omega
      refine spec_bind (wait_spec { index := kt, sets := sets, waiting := wt } t htmax) ?_
      rintro ⟨kt', sets', wt1⟩ ⟨-, hkt', hsets', k, hl, hlm, hwt1⟩
      dsimp only at hkt' hsets' hl hlm hwt1
      subst kt' sets'
      refine spec_bind (placeTable_place_spec hM.rep.table hπt) ?_
      rintro p ⟨hp, -⟩
      have hAsk : ∀ T', T <+: T' → G T' → ∀ σ, MustNeeds w πt σ → Ask T' σ :=
        fun T' h1 h2 σ hn => (P.need T' σt πt σ h2 (P.mono T T' σt h1 hSt) (done_prefix h1 hdt) hn).1
      obtain ⟨hK1, hK2⟩ := P.len T σt πt hM.run hSt hdt
      have hcB : compB gE g D πt.expr (wl W heap ps T) ≤ H (wl W heap ps T) :=
        compB_le_compK hgE hg D hK1 hK2 _
      refine spec_bind (compute_spec (ms := ⟨kt, sets, wt1⟩) hwe hgE hg hc hR hens hcan hM h.rep hp
        hAsk (by simp; omega)) ?_
      rintro ⟨r, W1, heap1, more⟩ ⟨ps1, T1, hst1, hms1, hwl1, hok, herr⟩
      dsimp only at hst1 hms1 hwl1 hok herr
      have hwl1' : wl W1 heap1 ps1 T1 ≤ H (wl W heap ps T) := hwl1.trans hcB
      have hw1 := wait_true hwt1 hl
      have hnd1 := hst1.state.rep.table.2.1
      cases r with
      | Ok s =>
        obtain ⟨-, hks⟩ := hok s rfl
        show (do
          let (_, kt1) ← eval.table.KeyTable.insert kt (t, 0#usize, 0#usize) (alloc.vec.Vec.len sets)
          let v2 ← alloc.vec.Vec.push sets s
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) wt1 t
          let stack1 ← alloc.vec.Vec.resize core.clone.CloneUsize st i 0#usize
          ok (cont (W1, heap1, kt1, v2, index_mut_back false, stack1))) ⦃ _ ⦄
        refine spec_bind (insert_spec kt (t, 0#usize, 0#usize) (alloc.vec.Vec.len sets) h.rep.1
          (fun _ => by have := h.entl; omega)) ?_
        rintro ⟨b, kt1⟩ ⟨hins, hwk⟩
        refine spec_bind (alloc.vec.Vec.push_spec sets s (by have := h.setsl; omega)) ?_
        intro v2 hv2
        have hwt1t : wt1.val[t.val]? = some true := (hw1 t.val).mpr (Or.inl rfl)
        refine spec_bind (spec_of_eq (vec_index_mut_ok hwt1t)) ?_
        rintro _ rfl
        refine spec_bind (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i 0#usize (by rfl)) ?_
        intro st' hst'
        apply (spec_ok _).mpr
        obtain ⟨h', hpot⟩ := LI_ok (wt2 := alloc.vec.Vec.set wt1 t false) P hH h hst ht hπt hst1
          hwl1' hms1 hks (i1 := alloc.vec.Vec.len sets) (by simp) hins hwk hv2 hl hlm
          (by rw [alloc.vec.Vec.set_val_eq, hwt1]) (hresize st' hst')
        refine ⟨_, ⟨W1, heap1, kt1, v2, _, st', ps1, T1, rfl, h', rfl⟩, Prod.Lex.left _ _ ?_⟩
        have := pot_le (D := D) st'.val hnd1 (fun c hc => (h'.wtg c hc).1)
        omega
      | Err q =>
        obtain ⟨hge, extra, hmore, hexl, hex⟩ := herr q rfl
        have hmore' : more.val = extra := by simpa using hmore
        obtain ⟨cqq, σq, πq, hnq, hdq, hprq, hcq, hkq, -⟩ := hge
        have hml : more.val.length ≤ H (wl W heap ps T) := by rw [hmore']; omega
        have hps1 : ps1.length + 2 ≤ wl W1 heap1 ps1 T1 := by
          have := cells_le_wl W1 heap1 ps1 T1
          omega
        show (do
          let (world2, stack1) ← eval.query.machine.push_needs (alloc.vec.Vec.deref wt1) W1 q
            (alloc.vec.Vec.deref more) st
          ok (cont (world2, heap1, kt, sets, wt1, stack1))) ⦃ _ ⦄
        refine spec_bind (push_needs_spec (Q := fun π => ∃ σ, MustNeeds w πt σ ∧ Done w T1 σ π)
          (πq := πq) hwe hst1.state.wf hst1.state.rep
          ⟨hprq, List.mem_of_getElem? hcq, σq, hnq, hdq⟩ (fun z hz => ?_)
          (fun c π hc hQ => by
            rw [deref_val]
            exact no_wait P h hst hπt hSt hdt hst1.pre hst1.tpre hst1.state.run hw1 c π hc hQ)
          (by omega) (by
            rw [deref_val]
            have := h.slen
            omega)) ?_
        · have hz' : z ∈ extra := by rw [← hmore', ← deref_val]; exact hz
          obtain ⟨c, σ, π, hn, hd, hpr, hc', -, -⟩ := hex z hz'
          exact ⟨π, hpr, List.mem_of_getElem? hc', σ, hn, hd⟩
        rintro ⟨W2, st1⟩ ⟨-, hW2, ids0, cq, hst1v, hidl, hcq', hQ⟩
        dsimp only at hW2 hst1v hidl hcq' hQ
        subst hW2
        apply (spec_ok _).mpr
        have hids : ids0.length ≤ H (wl W heap ps T) := by
          rw [hidl]
          rw [deref_val]
          omega
        obtain ⟨h', hpot⟩ := LI_err P hH hB h hst ht hπt hSt hdt hst1 hwl1' hms1 hl hlm hwt1
          hst1v hids hcq' ⟨cqq.val, hcq, hkq⟩ hQ
        refine ⟨_, ⟨W2, heap1, kt, sets, wt1, st1, ps1, T1, rfl, h', rfl⟩, Prod.Lex.left _ _ ?_⟩
        have := pot_le (D := D) st1.val hnd1 (fun c hc => (h'.wtg c hc).1)
        omega

end Lemma.Link.QueryMust
