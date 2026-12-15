module
public import Proofs.Steps.GivenAmountLoopEq

/-! Package F2-C2: one step of the loop over the factors of an amount: the invariant is kept
(soundness), and the step ends or goes on as the reading of an extension of the memo says
(completeness). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem ga_take_sum_le (l : List Nat) (i : Nat) : (l.take i).sum ≤ l.sum := by
  have := List.sum_append (l₁ := l.take i) (l₂ := l.drop i)
  rw [List.take_append_drop] at this
  omega

/-- What the state of the loop says of the factor `i`. -/
theorem am_prep (A : AmIn) (hOk : AmOk A) {h1 : eval.heap.Heap}
    {reads : alloc.vec.Vec eval.outcome.Place} {os : alloc.vec.Vec eval.outcome.Outcome}
    {rjP : List Place} {osP : List Outcome} {i : Usize}
    (hst : AmState A h1 reads os i.val rjP osP) (hlt : i.val < A.fl.length) :
    ∃ (f : eval.request.ReqFactor) (fli : Key × Nat × Nat × Int),
      A.fs.val[i.val]? = some f ∧ A.fl[i.val]? = some fli ∧
      PathRep h1 f.path.val fli.1 ∧
      h1.cells.val.length + 8 * (fli.1.length + 3) < Usize.max ∧
      A.growth (i.val + 1) = A.growth i.val + (3 * fli.1.length + 3) ∧
      A.growth i.val + 8 * (fli.1.length + 3) ≤ A.fsum ∧
      A.ks.take (i.val + 1) = A.ks.take i.val ++ [fli.1] := by
  have hlt' : i.val < A.fs.val.length := by rw [hOk.len_eq]; exact hlt
  obtain ⟨f, fli, hf, hfl, hrep⟩ := ga_f2_get hOk.hF hlt'
  have hfl' : A.fl[i.val]'hlt = fli := by
    have := List.getElem?_eq_getElem hlt
    rw [hfl] at this
    exact (Option.some.inj this).symm
  have hgs := A.growth_succ hlt
  have hra := A.room_at hlt
  rw [hfl'] at hgs hra
  obtain ⟨hf1, hf2⟩ := ga_room_facts A hOk
  have hlen := hst.len
  refine ⟨f, fli, hf, hfl, gv_pathRep_ext hst.ext hrep.1, ?_, hgs, hra, ?_⟩
  · have := A.cost_eq
    omega
  · have hks : A.ks[i.val]? = some fli.1 := by simp [AmIn.ks, hfl]
    rw [List.take_add_one, hks]
    rfl

/-- The path of every factor is a site (`Shape.amount`). -/
theorem am_site (A : AmIn) (hOk : AmOk A) {i : Nat} {fli : Key × Nat × Nat × Int}
    (hfl : A.fl[i]? = some fli) : ∃ d, A.c.evidence.site fli.1 = some d := by
  obtain ⟨dim, -, -, hu, -⟩ := ga_shape_amount_inv hOk.hShape
  obtain ⟨dd, -, hd, -⟩ := hu fli (List.mem_of_getElem? hfl)
  exact ⟨dd, hd⟩

/-- The objects of reading the path of a factor and the raise of `shape` are objects of the
amount. -/
theorem am_objs_sub (A : AmIn) {i : Nat} {fli : Key × Nat × Nat × Int}
    (hfl : A.fl[i]? = some fli) {S : List RoomLedger.SObj} (hS : ∀ x ∈ A.objs, x ∈ S) :
    ∀ x ∈ RoomCount.factorObjs A.c fli.1 ++ raiseObjs A.c A.Φ (.shape A.Tm), x ∈ S := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hS x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨fli, List.mem_of_getElem? hfl, hx⟩))
  · exact hS x (List.mem_append_right _ hx)

/-- One step of the loop keeps the state, or ends with the place that is needed. -/
theorem am_step_sound (H : AmHyps) (A : AmIn) (hOk : AmOk A) {h1 : eval.heap.Heap}
    {reads : alloc.vec.Vec eval.outcome.Place} {os : alloc.vec.Vec eval.outcome.Outcome}
    {rjP : List Place} {osP : List Outcome} {i : Usize}
    (hst : AmState A h1 reads os i.val rjP osP) (hlt : i.val < A.fl.length)
    {r_ : ControlFlow (eval.heap.Heap × alloc.vec.Vec eval.outcome.Place ×
      alloc.vec.Vec eval.outcome.Outcome × Usize) (eval.outcome.Stepped × eval.heap.Heap)}
    (hb : eval.given.reads_amount_loop0.body A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request A.memo A.s A.n A.fs h1 reads os i = ok r_) :
    (∀ h2 reads2 os2 i2, r_ = ControlFlow.cont (h2, reads2, os2, i2) →
      ∃ rjP' osP', AmState A h2 reads2 os2 (i.val + 1) rjP' osP' ∧ i2.val = i.val + 1) ∧
    (∀ y, r_ = ControlFlow.done y → (∃ p, y.1 = eval.outcome.Stepped.Need p 0#usize) ∧
      AmSound A i.val rjP osP y) := by
  obtain ⟨f, fli, hf, hfl, hq, hroom, hgs, hra, htake⟩ := am_prep A hOk hst hlt
  have hlt' : i.val < A.fs.val.length := by rw [hOk.len_eq]; exact hlt
  have hE1 : StepEnvCore A.ctx h1 A.c A.L A.memo A.es := ga_stepEnv_ext hOk.hE hst.ext hst.wf
  have hS1 := ga_supRep_ext hst.ext hOk.hS
  rw [am_body_eq A.ctx A.memo A.s A.n A.fs h1 reads os i f hlt' hf] at hb
  obtain ⟨⟨r, heap1⟩, hrf, hb2⟩ := ga_bind_ok hb
  change amCont reads os i r heap1 = ok r_ at hb2
  obtain ⟨hp1, -⟩ := am_read_factor H hE1 hOk.hPd hS1 hst.small hq hroom
  obtain ⟨hext, hwf, hcs, hlen, hres⟩ := hp1 r heap1 hrf
  have hgr1 : ∀ S : List RoomLedger.SObj, (∀ x ∈ A.objs, x ∈ S) → Grow A.nodes S 0 A.heap0 heap1 :=
    fun S hS => grow_trans (hst.grow S hS) (am_read_factor_grow H hE1 hOk.hPd hS1 hst.small hq hroom
      (am_site A hOk hfl) r heap1 hrf S (am_objs_sub A hfl hS))
  obtain ⟨hf1, hf2⟩ := ga_room_facts A hOk
  have hnfs : A.fl.length ≤ A.fsum := A.length_le_fsum
  have hlen' : heap1.cells.val.length ≤ A.heap0.cells.val.length + A.growth (i.val + 1) := by
    have := hst.len
    omega
  rcases r with ⟨r1, o⟩ | p
  · obtain ⟨reads1, os1, i2, hr1, hos1, hi2, hr_⟩ := amCont_ok_iff reads os i r1 o heap1 hb2
    obtain ⟨⟨rs0, o0, hdr⟩, hall⟩ := hres
    have hRW := hall rs0 o0 hdr
    have hpaths' : PathsReadW A.c A.M A.w (A.ks.take (i.val + 1)) (osP ++ [o0]) (rjP ++ rs0) := by
      rw [htake]
      exact hst.paths.snoc hRW
    have hrb : (rjP ++ rs0).length ≤ A.fsum := by
      have h1' := hpaths'.reads_le
      have h2' : ((A.ks.take (i.val + 1)).map List.length).sum ≤ (A.ks.map List.length).sum := by
        rw [List.map_take]
        exact ga_take_sum_le _ _
      have h3' : (A.ks.map List.length).sum = (A.fl.map fun f => f.1.length).sum := by
        simp [AmIn.ks, List.map_map, Function.comp_def]
      have h4' := A.keys_le_fsum
      omega
    have hrs0len : r1.val.length = rs0.length := hdr.1.length_eq
    have hreadsLen : reads.val.length = rjP.length := hst.reads.length_eq
    have hroomR : reads.val.length + r1.val.length ≤ Usize.max := by
      simp only [List.length_append] at hrb
      omega
    have hosLen : os.val.length = i.val := by
      rw [hst.os.length_eq, hst.paths.length_eq]
      simp only [List.length_take, AmIn.ks, List.length_map]
      omega
    have hroomO : os.val.length < Usize.max := by omega
    have hroomI : i.val + 1 ≤ Usize.max := by omega
    obtain ⟨reads1', hr1', hv1⟩ := gv_spec_ok (ga_places_loop0 reads r1 hroomR)
    obtain ⟨os1', hos1', hv2⟩ := ga_push os o hroomO
    obtain ⟨i2', hi2', hv3⟩ := ga_add_one i hroomI
    have e1 : reads1 = reads1' := Result.ok_injective (hr1.symm.trans hr1')
    have e2 : os1 = os1' := Result.ok_injective (hos1.symm.trans hos1')
    have e3 : i2 = i2' := Result.ok_injective (hi2.symm.trans hi2')
    subst e1 e2 e3
    have hstate : AmState A heap1 reads1 os1 (i.val + 1) (rjP ++ rs0) (osP ++ [o0]) := by
      refine ⟨by omega, (HeapSpec.heapExtends_trans hst.ext hext), hwf, hcs, ?_, ?_, ?_, hpaths', hgr1⟩
      · omega
      · rw [hv1]
        exact List.rel_append (gv_placesRep_ext hext hst.reads) hdr.1
      · rw [hv2]
        exact List.rel_append (ga_outcomesRep_ext hext hst.os) (.cons hdr.2 .nil)
    refine ⟨?_, ?_⟩
    · intro h2 reads2 os2 i2' hcont
      rw [hr_] at hcont
      simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at hcont
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hcont
      exact ⟨_, _, hstate, hv3⟩
    · intro y hy
      rw [hr_] at hy
      exact absurd hy (by simp)
  · rw [amCont_err] at hb2
    have hr_ := Result.ok_injective hb2
    refine ⟨?_, ?_⟩
    · intro h2 reads2 os2 i2 hcont
      rw [← hr_] at hcont
      exact absurd hcont (by simp)
    · intro y hy
      rw [← hr_] at hy
      have hy' : (eval.outcome.Stepped.Need p 0#usize, heap1) = y := ControlFlow.done.inj hy
      subst hy'
      refine ⟨⟨p, rfl⟩, ?_⟩
      intro _
      refine ⟨(HeapSpec.heapExtends_trans hst.ext hext), hwf, hcs, ?_,
        fun S hS _ => hgr1 S fun x hx => hS x (List.mem_append_left _ hx), hres⟩
      have := hst.len
      have := A.cost_eq
      show heap1.cells.val.length ≤ A.heap0.cells.val.length + A.cost
      omega

/-- One step of the loop, for a reading of the factor in an extension of the memo. -/
theorem am_step_compl (H : AmHyps) (A : AmIn) (hOk : AmOk A) {h1 : eval.heap.Heap}
    {reads : alloc.vec.Vec eval.outcome.Place} {os : alloc.vec.Vec eval.outcome.Outcome}
    {rjP : List Place} {osP : List Outcome} {i : Usize}
    (hst : AmState A h1 reads os i.val rjP osP) (hlt : i.val < A.fl.length)
    {fli : Key × Nat × Nat × Int} (hfl : A.fl[i.val]? = some fli)
    {M' : Memo} {o : Outcome} {r : List Place}
    (hM : ∀ x v, A.M x = some v → M' x = some v) (hRW : ReadW A.c M' A.w fli.1 o r) :
    ((∀ x ∈ r, A.M x ≠ none) →
      ∃ h2 reads2 os2 i2,
        eval.given.reads_amount_loop0.body A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request A.memo A.s A.n A.fs h1 reads os i =
          ok (ControlFlow.cont (h2, reads2, os2, i2)) ∧
        AmState A h2 reads2 os2 (i.val + 1) (rjP ++ r) (osP ++ [o]) ∧ i2.val = i.val + 1) ∧
    ((¬ ∀ x ∈ r, A.M x ≠ none) →
      ∃ p heap2 πp,
        eval.given.reads_amount_loop0.body A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request A.memo A.s A.n A.fs h1 reads os i =
          ok (ControlFlow.done (eval.outcome.Stepped.Need p 0#usize, heap2)) ∧
        PlaceRep A.nodes heap2 p πp ∧
        ∃ pre post, r = pre ++ πp :: post ∧ A.M πp = none ∧ ∀ x ∈ pre, A.M x ≠ none) := by
  obtain ⟨f, fli', hf, hfl', hq, hroom, hgs, hra, htake⟩ := am_prep A hOk hst hlt
  rw [hfl] at hfl'
  obtain rfl := Option.some.inj hfl'
  have hlt' : i.val < A.fs.val.length := by rw [hOk.len_eq]; exact hlt
  have hE1 : StepEnvCore A.ctx h1 A.c A.L A.memo A.es := ga_stepEnv_ext hOk.hE hst.ext hst.wf
  have hS1 := ga_supRep_ext hst.ext hOk.hS
  obtain ⟨hp1, hp2⟩ := am_read_factor H hE1 hOk.hPd hS1 hst.small hq hroom
  obtain ⟨hc1, hc2⟩ := hp2 M' r o hM hRW
  have hbody := am_body_eq A.ctx A.memo A.s A.n A.fs h1 reads os i f hlt' hf
  obtain ⟨hf1, hf2⟩ := ga_room_facts A hOk
  have hnfs : A.fl.length ≤ A.fsum := A.length_le_fsum
  refine ⟨?_, ?_⟩
  · intro hall
    obtain ⟨rs, o_r, heap1, hrf, hdr⟩ := hc1 hall
    obtain ⟨hext, hwf, hcs, hlen, hres⟩ := hp1 _ heap1 hrf
    have hgr1 : ∀ S : List RoomLedger.SObj, (∀ x ∈ A.objs, x ∈ S) → Grow A.nodes S 0 A.heap0 heap1 :=
      fun S hS => grow_trans (hst.grow S hS) (am_read_factor_grow H hE1 hOk.hPd hS1 hst.small hq
        hroom (am_site A hOk hfl) _ heap1 hrf S (am_objs_sub A hfl hS))
    have hRWm : ReadW A.c A.M A.w fli.1 o r := hres.2 r o hdr
    have hlen' : heap1.cells.val.length ≤ A.heap0.cells.val.length + A.growth (i.val + 1) := by
      have := hst.len
      omega
    have hpaths' : PathsReadW A.c A.M A.w (A.ks.take (i.val + 1)) (osP ++ [o]) (rjP ++ r) := by
      rw [htake]
      exact hst.paths.snoc hRWm
    have hrb : (rjP ++ r).length ≤ A.fsum := by
      have h1' := hpaths'.reads_le
      have h2' : ((A.ks.take (i.val + 1)).map List.length).sum ≤ (A.ks.map List.length).sum := by
        rw [List.map_take]
        exact ga_take_sum_le _ _
      have h3' : (A.ks.map List.length).sum = (A.fl.map fun f => f.1.length).sum := by
        simp [AmIn.ks, List.map_map, Function.comp_def]
      have h4' := A.keys_le_fsum
      omega
    have hrs0len : rs.val.length = r.length := hdr.1.length_eq
    have hreadsLen : reads.val.length = rjP.length := hst.reads.length_eq
    have hroomR : reads.val.length + rs.val.length ≤ Usize.max := by
      simp only [List.length_append] at hrb
      omega
    have hosLen : os.val.length = i.val := by
      rw [hst.os.length_eq, hst.paths.length_eq]
      simp only [List.length_take, AmIn.ks, List.length_map]
      omega
    have hroomO : os.val.length < Usize.max := by omega
    have hroomI : i.val + 1 ≤ Usize.max := by omega
    obtain ⟨reads1, hr1, hv1⟩ := gv_spec_ok (ga_places_loop0 reads rs hroomR)
    obtain ⟨os1, hos1, hv2⟩ := ga_push os o_r hroomO
    obtain ⟨i2, hi2, hv3⟩ := ga_add_one i hroomI
    have hstate : AmState A heap1 reads1 os1 (i.val + 1) (rjP ++ r) (osP ++ [o]) := by
      refine ⟨by omega, (HeapSpec.heapExtends_trans hst.ext hext), hwf, hcs, ?_, ?_, ?_, hpaths', hgr1⟩
      · omega
      · rw [hv1]
        exact List.rel_append (gv_placesRep_ext hext hst.reads) hdr.1
      · rw [hv2]
        exact List.rel_append (ga_outcomesRep_ext hext hst.os) (.cons hdr.2 .nil)
    refine ⟨heap1, reads1, os1, i2, ?_, hstate, hv3⟩
    rw [hbody, hrf]
    simp only [bind_ok]
    exact amCont_ok reads os i rs o_r heap1 hr1 hos1 hi2
  · intro hnot
    obtain ⟨p, heap1, πp, hrf, hpl, pre, post, hrp, hnone, hpre⟩ := hc2 hnot
    refine ⟨p, heap1, πp, ?_, hpl, pre, post, hrp, hnone, hpre⟩
    rw [hbody, hrf]
    simp only [bind_ok]
    exact amCont_err reads os i p heap1

end Lemma.Link
