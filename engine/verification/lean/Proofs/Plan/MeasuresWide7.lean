module
public import Proofs.Plan.MeasuresWide6

/-! Package PM-B: the merge loop `wide_dim_axpy` (`engine/src/core/plan/measures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

/-- One step of the loop body when an entry is left. -/
def axpy_core (d : Slice (Usize × plan.measures.Wide)) (k : plan.measures.Wide)
    (e : Slice (Usize × plan.measures.Wide)) (out : alloc.vec.Vec (Usize × plan.measures.Wide))
    (i j : Usize) :
    Result (ControlFlow ((alloc.vec.Vec (Usize × plan.measures.Wide)) × Usize × Usize)
      (alloc.vec.Vec (Usize × plan.measures.Wide))) := do
  let from_d ← axpy_pick_d d e i j
  let from_e ← axpy_pick_e d e i j
  let measure ← axpy_pick_m d e i j from_d
  axpy_tail d k e out i j from_d from_e measure

theorem axpy_body_eq (d : Slice (Usize × plan.measures.Wide)) (k : plan.measures.Wide)
    (e : Slice (Usize × plan.measures.Wide)) (out : alloc.vec.Vec (Usize × plan.measures.Wide))
    (i j : Usize) : plan.measures.wide_dim_axpy_loop.body d k e out i j =
      if i < Slice.len d then axpy_core d k e out i j
      else if j < Slice.len e then axpy_core d k e out i j else ok (done out) := by
  unfold plan.measures.wide_dim_axpy_loop.body axpy_core axpy_pick_d axpy_pick_e axpy_pick_m
    axpy_tail axpy_stage1 axpy_stage2
  rfl

theorem axpy_core_spec (hp : Lemma.Ir.Platform64) (d e : Slice (Usize × plan.measures.Wide))
    (k : plan.measures.Wide) (out : alloc.vec.Vec (Usize × plan.measures.Wide)) (i j : Usize)
    (n Bd Be K : Nat) (hn : n ≤ 2 ^ 32) (hd : WDimOk n Bd d.val) (he : WDimOk n Be e.val)
    (hk : Natural.Wf k.magnitude) (hK : (wint k).natAbs ≤ K) (hsd : Small Bd) (hsk : Small K)
    (hse : Small Be) (hs : Small (Bd + K * Be))
    (inv : AxInv n (Bd + K * Be) d.val e.val k out.val i.val j.val)
    (hne : i.val < d.val.length ∨ j.val < e.val.length) :
    axpy_core d k e out i j ⦃ r => ∃ (out' : alloc.vec.Vec (Usize × plan.measures.Wide)) (i' j' : Usize),
      r = cont (out', i', j') ∧ AxInv n (Bd + K * Be) d.val e.val k out'.val i'.val j'.val ∧
      (d.val.length - i'.val) + (e.val.length - j'.val) <
        (d.val.length - i.val) + (e.val.length - j.val) ⦄ := by
  unfold axpy_core
  have hm := usize_max_64 hp
  have hsrd : Srt d.val := hd.1
  have hsre : Srt e.val := he.1
  have hld := hsrd.length_le (fun p hp => (hd.2 p hp).1)
  have hle := hsre.length_le (fun p hp => (he.2 p hp).1)
  have hout : out.val.length < Usize.max := by
    have := inv.2.2.1
    have := inv.1
    have := inv.2.1
    omega
  have hd' : ∀ p ∈ d.val, Natural.Wf p.2.magnitude ∧ (wint p.2).natAbs ≤ Bd :=
    fun p hp => ⟨(hd.2 p hp).2.1, (hd.2 p hp).2.2.2⟩
  have he' : ∀ p ∈ e.val, Natural.Wf p.2.magnitude ∧ (wint p.2).natAbs ≤ Be :=
    fun p hp => ⟨(he.2 p hp).2.1, (he.2 p hp).2.2.2⟩
  step with axpy_pick_d_spec d e i j as ⟨fd, hfd⟩
  step with axpy_pick_e_spec d e i j as ⟨fe, hfe⟩
  step with axpy_pick_m_spec d e i j fd hne hfd as ⟨mk, hmk, hfdi, hfdj⟩
  have hfdi' : fd = true → i.val < d.val.length := fun h => kk_le_pos hne (hfd.mp h)
  have hfej : fe = true → j.val < e.val.length := fun h => kk_le_pos (Or.symm hne) (hfe.mp h)
  step with axpy_tail_spec hp d e k out i j fd fe mk Bd Be K hk hK hsd hsk hse hs hfdi' hfej hd' he'
    hout as ⟨r0, out', s, i', j', hr, h1, h2, h3, h4, h5, h6⟩
  subst hr
  obtain ⟨hinv', hmeas⟩ := axInv_step hsrd hsre hd he inv hfd hfe hmk hfdi' hfej h1 h2 h3 h4 h5 h6
  exact ⟨out', i', j', rfl, hinv', hmeas⟩

theorem axpy_loop_spec (hp : Lemma.Ir.Platform64) (d e : Slice (Usize × plan.measures.Wide))
    (k : plan.measures.Wide) (n Bd Be K : Nat) (hn : n ≤ 2 ^ 32) (hd : WDimOk n Bd d.val)
    (he : WDimOk n Be e.val) (hk : Natural.Wf k.magnitude) (hK : (wint k).natAbs ≤ K)
    (hsd : Small Bd) (hsk : Small K) (hse : Small Be) (hs : Small (Bd + K * Be)) :
    plan.measures.wide_dim_axpy_loop d k e (alloc.vec.Vec.new (Usize × plan.measures.Wide))
      0#usize 0#usize ⦃ out =>
      WDimOk n (Bd + K * Be) out.val ∧ ∀ m, wval out.val m = wval d.val m + wint k * wval e.val m ⦄ := by
  unfold plan.measures.wide_dim_axpy_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × plan.measures.Wide) × Usize × Usize) =>
      (d.val.length - q.2.1.val) + (e.val.length - q.2.2.val))
    (inv := fun q => AxInv n (Bd + K * Be) d.val e.val k q.1.val q.2.1.val q.2.2.val)
  · rintro ⟨out, i, j⟩ hinv
    simp only at hinv ⊢
    rw [axpy_body_eq]
    by_cases hi : i < Slice.len d
    · simp only [hi, ite_true]
      have hne : i.val < d.val.length ∨ j.val < e.val.length := Or.inl (by scalar_tac)
      refine spec_mono (axpy_core_spec hp d e k out i j n Bd Be K hn hd he hk hK hsd hsk hse hs
        hinv hne) fun r ⟨o, i', j', hr, h1, h2⟩ => ?_
      subst hr
      exact ⟨h1, h2⟩
    · by_cases hj : j < Slice.len e
      · simp only [hi, hj, ite_true, ite_false]
        have hne : i.val < d.val.length ∨ j.val < e.val.length := Or.inr (by scalar_tac)
        refine spec_mono (axpy_core_spec hp d e k out i j n Bd Be K hn hd he hk hK hsd hsk hse hs
          hinv hne) fun r ⟨o, i', j', hr, h1, h2⟩ => ?_
        subst hr
        exact ⟨h1, h2⟩
      · simp only [hi, hj, ite_false, spec_ok]
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv
        have hid : i.val = d.val.length := by scalar_tac
        have hjd : j.val = e.val.length := by scalar_tac
        refine ⟨h4, fun m => ?_⟩
        have := h6 m
        rwa [hid, hjd, List.take_length, List.take_length] at this
  · refine ⟨by simp, by simp, by simp, ⟨by simp, by simp⟩, by simp, fun m => by simp [wval_nil]⟩

theorem wide_dim_axpy_proof (d e : Slice (Usize × plan.measures.Wide)) (k : plan.measures.Wide)
    (hp : Lemma.Ir.Platform64) (n Bd Be K : Nat) (hn : n ≤ 2 ^ 32) (hd : WDimOk n Bd d.val)
    (he : WDimOk n Be e.val) (hk : Natural.Wf k.magnitude) (hK : (wint k).natAbs ≤ K)
    (hsd : Small Bd) (hsk : Small K) (hse : Small Be) (hs : Small (Bd + K * Be)) :
    plan.measures.wide_dim_axpy d k e ⦃ out =>
      WDimOk n (Bd + K * Be) out.val ∧ ∀ m, wval out.val m = wval d.val m + wint k * wval e.val m ⦄ := by
  unfold plan.measures.wide_dim_axpy
  exact axpy_loop_spec hp d e k n Bd Be K hn hd he hk hK hsd hsk hse hs

end Lemma.Link.Meas
