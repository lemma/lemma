module
public import Proofs.Plan.MeasuresWide6

/-! The merge loop `wide_dim_axpy` (`engine/src/core/plan/measures.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

open SC.DiscoveryWriter Lemma.Ir

def axpy_core (d : Slice Term) (k : plan.measures.Wide) (e : Slice Term)
    (out : Terms) (i j : Usize) : ReadCall MergeState := fun inst s => do
  let fd ← axpy_pick_d d e i j
  let fe ← axpy_pick_e d e i j
  let mk ← axpy_pick_m d e i j fd
  axpy_tail d k e out i j fd fe mk inst s

theorem axpy_core_spec (d e : Slice Term)
    (k : plan.measures.Wide) (out : Terms) (i j : Usize)
    (n Bd Be K : Nat) (hn : 2 * n < Usize.max) (hd : WDimOk n Bd d.val) (he : WDimOk n Be e.val)
    (hk : Natural.Wf k.magnitude) (hK : (wint k).natAbs ≤ K) (hsd : Small Bd) (hsk : Small K)
    (hse : Small Be) (hs : Small (Bd + K * Be))
    (inv : AxInv n (Bd + K * Be) d.val e.val k out.val i.val j.val)
    (hne : i.val < d.val.length ∨ j.val < e.val.length) :
    ∃ (out' : Terms) (i' j' : Usize),
      MergeCall n (axpy_core d k e out i j) (out',i',j') ∧
      AxInv n (Bd + K * Be) d.val e.val k out'.val i'.val j'.val ∧
      (d.val.length - i'.val) + (e.val.length - j'.val) <
        (d.val.length - i.val) + (e.val.length - j.val) := by
  have hsrd : Srt d.val := hd.1
  have hsre : Srt e.val := he.1
  have sorted : Srt out.val := inv.2.2.2.1.1
  have small : out.val.length < n := by
    obtain ⟨entry,mem,lt⟩ : ∃ t ∈ d.val.drop i.val ++ e.val.drop j.val, t.1.val < n := by
      rcases hne with hi | hj
      · exact ⟨d.val[i.val],List.mem_append_left _ (by rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self),
          (hd.2 _ (List.getElem_mem _)).1⟩
      · exact ⟨e.val[j.val],List.mem_append_right _ (by rw [List.drop_eq_getElem_cons hj]; exact List.mem_cons_self),
          (he.2 _ (List.getElem_mem _)).1⟩
    exact lt_of_le_of_lt (sorted.length_le (fun p hp => inv.2.2.2.2.1 p hp entry mem)) lt
  have hd' : ∀ p ∈ d.val, Natural.Wf p.2.magnitude ∧ (wint p.2).natAbs ≤ Bd :=
    fun p hp => ⟨(hd.2 p hp).2.1, (hd.2 p hp).2.2.2⟩
  have he' : ∀ p ∈ e.val, Natural.Wf p.2.magnitude ∧ (wint p.2).natAbs ≤ Be :=
    fun p hp => ⟨(he.2 p hp).2.1, (he.2 p hp).2.2.2⟩
  obtain ⟨fd,rd,hfd⟩ := spec_imp_exists (axpy_pick_d_spec d e i j)
  obtain ⟨fe,re,hfe⟩ := spec_imp_exists (axpy_pick_e_spec d e i j)
  obtain ⟨mk,rm,hmk,_,_⟩ := spec_imp_exists (axpy_pick_m_spec d e i j fd hne hfd)
  have hfdi : fd = true → i.val < d.val.length := fun h => kk_le_pos hne (hfd.mp h)
  have hfej : fe = true → j.val < e.val.length := fun h => kk_le_pos (Or.symm hne) (hfe.mp h)
  obtain ⟨out',s,i',j',tail,h1,h2,h3,h4,h5,h6⟩ :=
    axpy_tail_spec d e k out i j fd fe mk Bd Be K hk hK hsd hsk hse hs hfdi hfej hd' he' n
      (by omega) small
  have step := axInv_step hsrd hsre hd he inv hfd hfe hmk hfdi hfej h1 h2 h3 h4 h5 h6
  refine ⟨out',i',j',?_,step⟩
  have eq : @axpy_core d k e out i j = @axpy_tail d k e out i j fd fe mk := by
    funext M inst state
    simp [axpy_core,rd,re,rm]
  rw [eq]
  exact tail

theorem bind_continuations {α β : Type} {v : Result α} {f g : α → Result β}
    (h : ∀ a, f a = g a) : Std.bind v f = Std.bind v g := by rw [funext h]

set_option maxHeartbeats 1600000 in
theorem axpy_body_eq {M : Type} (inst : plan.reports.ReportBuffer M) (state : M)
    (d : Slice Term) (k : plan.measures.Wide) (e : Slice Term) (out : Terms) (i j : Usize)
    (active : i < Slice.len d ∨ j < Slice.len e) :
    plan.measures.try_wide_dim_axpy_loop.body inst.MeasureBufferInst d k e state out i j =
      (do let (result,next) ← axpy_core d k e out i j inst state
          match result with
          | .Ok (row,u,v) => ok (cont (next,row,u,v))
          | .Err reason => ok (done (.Err reason,next))) := by
  unfold plan.measures.try_wide_dim_axpy_loop.body
  dsimp only
  by_cases hi : i < Slice.len d
  case' pos => rw [ite_eq_left hi]
  case' neg => rw [ite_eq_right hi,ite_eq_left (active.resolve_left hi)]
  all_goals
    simp only [axpy_core,axpy_pick_d,axpy_pick_e,axpy_pick_m,axpy_tail,
      Std.bind_assoc]
    apply bind_continuations
    intro fd
    apply bind_continuations
    intro fe
    apply bind_continuations
    intro measure
    apply bind_continuations
    intro n
    cases fd <;> cases fe <;>
      simp only [axpy_stage1,axpy_stage2,axpy_plus,finishTerm,emitTerm,Bool.false_eq_true,
        ↓reduceIte,Std.bind_assoc,bind_ok,uncurry]
    repeat' first
      | (apply bind_continuations; rintro ⟨(_|_),next⟩ <;>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Std.bind_assoc,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from])
      | (apply bind_continuations; intro val)
      | (split; all_goals simp only [Std.bind_assoc,bind_ok,uncurry])

    all_goals simp

theorem axpy_loop_spec (d e : Slice Term) (k : plan.measures.Wide)
    (n Bd Be K : Nat) (hn : 2 * n < Usize.max) (hd : WDimOk n Bd d.val)
    (he : WDimOk n Be e.val) (hk : Natural.Wf k.magnitude) (hK : (wint k).natAbs ≤ K)
    (hsd : Small Bd) (hsk : Small K) (hse : Small Be) (hs : Small (Bd + K * Be))
    (out : Terms) (i j : Usize) (inv : AxInv n (Bd + K * Be) d.val e.val k out.val i.val j.val) :
    ∃ row, MergeCall n (fun inst state =>
      plan.measures.try_wide_dim_axpy_loop inst.MeasureBufferInst state d k e out i j) row ∧
      WDimOk n (Bd + K * Be) row.val ∧ ∀ m, wval row.val m = wval d.val m + wint k * wval e.val m := by
  by_cases active : i < Slice.len d ∨ j < Slice.len e
  · have hne : i.val < d.val.length ∨ j.val < e.val.length := by scalar_tac
    obtain ⟨o,u,v,one,next,decr⟩ := axpy_core_spec d e k out i j n Bd Be K hn hd he hk hK
      hsd hsk hse hs inv hne
    obtain ⟨row,tail,post⟩ := axpy_loop_spec d e k n Bd Be K hn hd he hk hK hsd hsk hse hs o u v next
    refine ⟨row,one.thenCall tail ?_ ?_,post⟩
    · intro M inst state after call
      unfold plan.measures.try_wide_dim_axpy_loop
      rw [loop.eq_def]
      simp only [axpy_body_eq inst state d k e out i j active,call,bind_ok,uncurry]
    · intro M inst state reason after call
      unfold plan.measures.try_wide_dim_axpy_loop
      rw [loop.eq_def]
      simp only [axpy_body_eq inst state d k e out i j active,call,bind_ok,uncurry]
  · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := inv
    obtain ⟨hi,hj⟩ := not_or.mp active
    refine ⟨out,merge_checked (Checks.constant _ ?_),h4,fun m => ?_⟩
    · intro M inst state
      unfold plan.measures.try_wide_dim_axpy_loop
      rw [loop.eq_def]
      simp only [plan.measures.try_wide_dim_axpy_loop.body,hi,hj,↓reduceIte,bind_ok]
    · have hid : i.val = d.val.length := by scalar_tac
      have hjd : j.val = e.val.length := by scalar_tac
      have := h6 m
      rwa [hid,hjd,List.take_length,List.take_length] at this
termination_by (d.val.length - i.val) + (e.val.length - j.val)

theorem wide_dim_axpy_checked (d e : Slice Term) (k : plan.measures.Wide)
    (n Bd Be K : Nat) (hn : 2 * n < Usize.max) (hd : WDimOk n Bd d.val)
    (he : WDimOk n Be e.val) (hk : Natural.Wf k.magnitude) (hK : (wint k).natAbs ≤ K)
    (hsd : Small Bd) (hsk : Small K) (hse : Small Be) (hs : Small (Bd + K * Be)) :
    ∃ row, MergeCall n (fun inst state =>
      plan.measures.try_wide_dim_axpy inst.MeasureBufferInst state d k e) row ∧
      WDimOk n (Bd + K * Be) row.val ∧ ∀ m, wval row.val m = wval d.val m + wint k * wval e.val m := by
  apply axpy_loop_spec d e k n Bd Be K hn hd he hk hK hsd hsk hse hs (alloc.vec.Vec.new _) 0#usize 0#usize
  refine ⟨by simp, by simp, by simp, ⟨by simp, by simp⟩, by simp, fun m => by simp [wval_nil]⟩

theorem wide_dim_axpy_proof (d e : Slice (Usize × plan.measures.Wide)) (k : plan.measures.Wide)
    (n Bd Be K : Nat) (hn : 2 * n < Usize.max) (hd : WDimOk n Bd d.val)
    (he : WDimOk n Be e.val) (hk : Natural.Wf k.magnitude) (hK : (wint k).natAbs ≤ K)
    (hsd : Small Bd) (hsk : Small K) (hse : Small Be) (hs : Small (Bd + K * Be)) :
    plan.measures.wide_dim_axpy d k e ⦃ out =>
      WDimOk n (Bd + K * Be) out.val ∧ ∀ m, wval out.val m = wval d.val m + wint k * wval e.val m ⦄ := by
  obtain ⟨row,call,post⟩ := wide_dim_axpy_checked d e k n Bd Be K hn hd he hk hK hsd hsk hse hs
  have direct := call.direct
  change plan.measures.try_wide_dim_axpy plan.occurrences.Direct.Insts.Lemma_irPlanReportsMeasureBuffer
    () d k e = _ at direct
  simpa only [plan.measures.wide_dim_axpy,direct,bind_ok,uncurry,spec_ok] using post

end Lemma.Link.Meas
