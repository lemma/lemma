module
public import Proofs.Steps.GivenAmountStep

/-! The loop over the factors of an amount, by induction on the factors that are
left. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The loop of `reads_amount`, as `loop` of the body. -/
theorem am_loop_def (A : AmIn) (h1 : eval.heap.Heap) (reads : alloc.vec.Vec eval.outcome.Place)
    (os : alloc.vec.Vec eval.outcome.Outcome) (i : Usize) :
    eval.given.reads_amount_loop0 A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request h1 A.memo A.known A.s.frame A.s.instance A.s.definition A.s.label A.s.ty A.n A.fs reads os i =
      loop (fun (x : eval.heap.Heap × alloc.vec.Vec eval.outcome.Place ×
          alloc.vec.Vec eval.outcome.Outcome × Usize) =>
        eval.given.reads_amount_loop0.body A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request A.memo A.known A.s.frame A.s.instance A.s.definition A.s.label A.s.ty A.n A.fs x.1 x.2.1 x.2.2.1 x.2.2.2)
        (h1, reads, os, i) := rfl

/-- When every factor has been read, the loop is the rest of the rule. -/
theorem am_loop_end (H : AmHyps) (A : AmIn) (hOk : AmOk A) {h1 : eval.heap.Heap}
    {reads : alloc.vec.Vec eval.outcome.Place} {os : alloc.vec.Vec eval.outcome.Outcome}
    {rjP : List Place} {osP : List Outcome} {i : Usize}
    (hst : AmState A h1 reads os i.val rjP osP) (hge : ¬ i.val < A.fl.length) :
    AmRun A i.val rjP osP (eval.given.reads_amount_loop0 A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request h1 A.memo A.known A.s.frame A.s.instance A.s.definition A.s.label A.s.ty A.n A.fs reads os i) := by
  have hi : i.val = A.fl.length := by have := hst.le; omega
  have hfs : A.fs.val.length ≤ i.val := by rw [hOk.len_eq]; omega
  obtain ⟨he1, he2⟩ := am_end_ok A.ctx A.memo A.known A.s A.n A.fs h1 reads os i hfs
  have hst' : AmState A h1 reads os A.fl.length rjP osP := by rw [← hi]; exact hst
  obtain ⟨htS, htC⟩ := am_tail H A hOk hst'
  rw [am_loop_def]
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨r, hr, hcase⟩ := Lemma.Link.Cursor.cursor_loop_ok _ _ _ hy
    obtain ⟨y', hAS, hry⟩ := he2 r hr
    rcases hcase with ⟨x', hx', -⟩ | hdone
    · rw [hry] at hx'
      exact absurd hx' (by simp)
    · rw [hry] at hdone
      have : y' = y := ControlFlow.done.inj hdone
      subst this
      rw [hi]
      exact htS y' hAS
  · intro M' osT rjT osS o' hM hD hGets hstr
    rw [hi] at hD
    obtain ⟨c1, c2⟩ := htC M' osT rjT osS o' hM hD hGets hstr
    refine ⟨fun hall => ?_, fun hnot => ?_⟩
    · obtain ⟨rs, o, heap', hrun, hdr⟩ := c1 hall
      refine ⟨rs, o, heap', ?_, hdr⟩
      rw [ga_loop_done _ _ _ (he1 _ hrun)]
    · obtain ⟨q, k, heap', πq, hrun, hpl, hrest⟩ := c2 hnot
      refine ⟨q, k, heap', πq, ?_, hpl, hrest⟩
      rw [ga_loop_done _ _ _ (he1 _ hrun)]

/-- The loop over the factors. -/
theorem am_loop (H : AmHyps) (A : AmIn) (hOk : AmOk A) :
    ∀ (m : Nat) {h1 : eval.heap.Heap} {reads : alloc.vec.Vec eval.outcome.Place}
      {os : alloc.vec.Vec eval.outcome.Outcome} (i : Usize) {rjP : List Place} {osP : List Outcome},
      A.fl.length - i.val = m → AmState A h1 reads os i.val rjP osP →
      AmRun A i.val rjP osP
        (eval.given.reads_amount_loop0 A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request h1 A.memo A.known A.s.frame A.s.instance A.s.definition A.s.label A.s.ty A.n A.fs reads os i) := by
  intro m
  induction m with
  | zero =>
    intro h1 reads os i rjP osP hm hst
    exact am_loop_end H A hOk hst (by omega)
  | succ m ih =>
    intro h1 reads os i rjP osP hm hst
    have hlt : i.val < A.fl.length := by omega
    refine ⟨?_, ?_⟩
    · intro y hy
      rw [am_loop_def] at hy
      obtain ⟨r, hr, hcase⟩ := Lemma.Link.Cursor.cursor_loop_ok _ _ _ hy
      change eval.given.reads_amount_loop0.body A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request A.memo A.known A.s.frame A.s.instance A.s.definition A.s.label A.s.ty A.n A.fs h1 reads os i = ok r at hr
      obtain ⟨hsc, hsd⟩ := am_step_sound H A hOk hst hlt hr
      rcases hcase with ⟨x', hx', hloop'⟩ | hdone
      · obtain ⟨h2, reads2, os2, i2⟩ := x'
        subst hx'
        obtain ⟨rjP', osP', hst2, hi2⟩ := hsc h2 reads2 os2 i2 rfl
        have hst2' : AmState A h2 reads2 os2 i2.val rjP' osP' := by rw [hi2]; exact hst2
        have ih2 := ih i2 (by omega) hst2'
        have hy' := ih2.1 y hloop'
        intro _
        exact hy' (by rw [hi2]; exact hst2.paths)
      · exact (hsd y hdone).2
    · intro M' osT rjT osS o' hM hD hGets hstr
      obtain ⟨f, fli, kp, hf, hfl, -⟩ := am_prep A hOk hst hlt
      have hlt2 : i.val < A.ks.length := by simp [AmIn.ks]; omega
      have hks : A.ks[i.val]'hlt2 = fli.1 := by
        have h1' := List.getElem?_eq_getElem hlt2
        have h2' : A.ks[i.val]? = some fli.1 := by simp [AmIn.ks, hfl]
        rw [h2'] at h1'
        exact (Option.some.inj h1').symm
      rw [List.drop_eq_getElem_cons hlt2, hks] at hD
      obtain ⟨o, r, osT', rjT', rfl, rfl, hRW, hD'⟩ := hD.cons_inv
      obtain ⟨hc1, hc2⟩ := am_step_compl H A hOk hst hlt hfl hM hRW
      have hEq : AmReads A rjP (r ++ rjT') (osP ++ o :: osT') =
          AmReads A (rjP ++ r) rjT' ((osP ++ [o]) ++ osT') := by
        simp [AmReads, List.append_assoc]
      by_cases hr_all : ∀ x ∈ r, A.M x ≠ none
      · obtain ⟨h2, reads2, os2, i2, hb, hst2, hi2⟩ := hc1 hr_all
        have hst2' : AmState A h2 reads2 os2 i2.val (rjP ++ r) (osP ++ [o]) := by
          rw [hi2]; exact hst2
        have ih2 := ih i2 (by omega) hst2'
        have hloop : eval.given.reads_amount_loop0 A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request h1 A.memo A.known A.s.frame A.s.instance A.s.definition A.s.label A.s.ty A.n A.fs reads os i =
            eval.given.reads_amount_loop0 A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request h2 A.memo A.known A.s.frame A.s.instance A.s.definition A.s.label A.s.ty A.n A.fs reads2 os2 i2 := by
          rw [am_loop_def, am_loop_def]
          exact Lemma.Link.Cursor.cursor_loop_cont _ _ _ hb
        have hD'' : PathsReadW A.c M' A.w (A.ks.drop i2.val) osT' rjT' := by
          rw [hi2]; exact hD'
        have hGets' : Gets M' (sizePlaces A.names ((osP ++ [o]) ++ osT')) osS := by
          simpa [List.append_assoc] using hGets
        have hstr' : strict (((osP ++ [o]) ++ osT') ++ osS) A.sup = some o' := by
          simpa [List.append_assoc] using hstr
        obtain ⟨k1, k2⟩ := ih2.2 M' osT' rjT' osS o' hM hD'' hGets' hstr'
        rw [hloop, hEq]
        exact ⟨k1, k2⟩
      · obtain ⟨p, heap2, πp, hb, hpl, pre, post, hrp, hnone, hpre⟩ := hc2 hr_all
        have hloop : eval.given.reads_amount_loop0 A.ctx.program A.ctx.annotations A.ctx.tables A.ctx.request h1 A.memo A.known A.s.frame A.s.instance A.s.definition A.s.label A.s.ty A.n A.fs reads os i =
            ok (eval.outcome.Stepped.Need p 0#usize, heap2) := by
          rw [am_loop_def]
          exact ga_loop_done _ _ _ hb
        have hrjIn : ∀ x ∈ rjP, A.M x ≠ none := hst.paths.in_memo
        refine ⟨fun hall => absurd (fun x hx => hall x ?_) hr_all, fun _ => ?_⟩
        · unfold AmReads
          simp [hx]
        · refine ⟨p, 0#usize, heap2, πp, hloop, hpl, rjP ++ pre, post ++ rjT' ++
            sizePlaces A.names (osP ++ o :: osT'), ?_, hnone, ?_⟩
          · unfold AmReads
            rw [hrp]
            simp [List.append_assoc]
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hrjIn x hx
            · exact hpre x hx

end Lemma.Link
