module
public import Proofs.Steps.GivenAmountState

/-! Package F2-C2: the end of `amount_sizes`, after the outcomes of the sizes: the strict operator,
the dimension of the factors, the sizes and the supplied amount. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

/-- The end of `amount_sizes` (`Strict`, then `supplied_out`). -/
def amEnd (ctx : eval.context.Ctx) (heap1 : eval.heap.Heap) (s : eval.given.Sup)
    (n : math.rationals.Rational) (fs : Slice eval.request.ReqFactor) (exps : alloc.vec.Vec I64)
    (reads : alloc.vec.Vec eval.outcome.Place) (all : alloc.vec.Vec eval.outcome.Outcome) :
    Result (eval.outcome.Stepped × eval.heap.Heap) := do
  let (s5, heap2) ← eval.outcomes.strict heap1 (alloc.vec.Vec.deref all)
  match s5 with
  | eval.outcomes.Strict.Values vs =>
    let v ← eval.given.measure_exponents fs
    let s6 := alloc.vec.Vec.deref v
    let dimension ← eval.context.Ctx.factors_dimension_narrow ctx s6
    let s7 := alloc.vec.Vec.deref vs
    let i := Slice.len fs
    let size_values ← eval.copies.copy_tail s7 i
    let s8 := alloc.vec.Vec.deref exps
    let s9 := alloc.vec.Vec.deref dimension
    let s10 := alloc.vec.Vec.deref size_values
    let (out, heap3) ← eval.units.supplied_out ctx heap2 s.frame n s8 s9 s10
    match out with
    | none => fail Error.panic
    | some o => ok (eval.outcome.Stepped.Done reads o, heap3)
  | eval.outcomes.Strict.Violation o => ok (eval.outcome.Stepped.Done reads o, heap2)

theorem ga_exps_rep {heap : eval.heap.Heap} {fs : List eval.request.ReqFactor}
    {fl : List (Key × Nat × Nat × Int)} (hF : List.Forall₂ (ReqFactorRep heap) fs fl) :
    (fs.map fun f => f.exponent).map (fun z => z.val) = fl.map fun f => f.2.2.2 := by
  induction hF with
  | nil => rfl
  | cons h _ ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h.2.2.2.1, ih⟩

theorem ga_names_rep {heap : eval.heap.Heap} {fs : List eval.request.ReqFactor}
    {fl : List (Key × Nat × Nat × Int)} (hF : List.Forall₂ (ReqFactorRep heap) fs fl) :
    List.Forall₂ (fun (p : Usize × Usize) (q : Nat × Nat) => NatRep p.1 q.1 ∧ NatRep p.2 q.2)
      (fs.map fun f => (f.measure, f.unit)) (fl.map fun f => (f.2.1, f.2.2.1)) := by
  induction hF with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h.2.1, h.2.2.1⟩ ih

theorem ga_fd_rep {heap : eval.heap.Heap} {fs : List eval.request.ReqFactor}
    {fl : List (Key × Nat × Nat × Int)} (hF : List.Forall₂ (ReqFactorRep heap) fs fl) :
    List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
      NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) (fs.map fun f => (f.measure, f.exponent)) fl := by
  induction hF with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h.2.1, h.2.2.2⟩ ih

theorem ga_mapM_value_len {os : List Outcome} {xs : List Value}
    (h : os.mapM Outcome.value? = some xs) : os.all Outcome.IsVal = true ∧ xs.length = os.length := by
  induction os generalizing xs with
  | nil => simp at h; subst h; simp
  | cons o os ih =>
    cases o with
    | val v =>
      simp only [List.mapM_cons, Outcome.value?] at h
      cases hr : os.mapM Outcome.value? with
      | none => simp [hr] at h
      | some ys =>
        simp [hr] at h
        subst h
        obtain ⟨h1, h2⟩ := ih hr
        simp [Outcome.IsVal, h1, h2]
    | violation ss hne => simp [List.mapM_cons, Outcome.value?] at h

theorem ga_shape_amount_inv {c : Ctx} {d l : Nat} {M' : Meas} {n : ℚ}
    {fs : List (Key × Nat × Nat × Int)}
    (h : Shape c d l (.elem (.measure M')) (.amount n fs)) :
    ∃ dim, M' = .dimension dim ∧ fs ≠ [] ∧
      (∀ f ∈ fs, ∃ dd e, c.evidence.site f.1 = some dd ∧
        (c.prog.definitions[dd]?).bind (·.size f.2.1 f.2.2.1) = some e ∧
        c.evidence.unit dd f.2.1 f.2.2.1 < c.evidence.member d l) ∧
      c.prog.factorsDim fs = dim := by
  cases h with
  | amount h hf hu hd => exact ⟨_, rfl, hf, hu, hd⟩

theorem AmOk.fits (A : AmIn) (hOk : AmOk A) : (A.c.prog.factorsDim A.fl).Fits64 := by
  obtain ⟨dim, hM, -, -, hd⟩ := ga_shape_amount_inv hOk.hShape
  rw [hd]
  have := hOk.hNamed
  rw [hM] at this
  exact this.2

theorem AmOk.len_eq (A : AmIn) (hOk : AmOk A) : A.fs.val.length = A.fl.length :=
  hOk.hF.length_eq

/-- A product of sizes fails only by `mul` or `pow` beyond exact arithmetic. -/
theorem unitProduct_error {acc : ℚ} {l : List (ℚ × Int)} {e : Op × Cause}
    (h : unitProduct acc l = .error e) : e = (.mul, .beyondExact) ∨ e = (.pow, .beyondExact) := by
  induction l generalizing acc with
  | nil => simp [unitProduct] at h
  | cons p rest ih =>
    obtain ⟨s, k⟩ := p
    simp only [unitProduct] at h
    split_ifs at h with h1 h2
    · exact ih h
    · cases h; exact Or.inl rfl
    · cases h; exact Or.inr rfl

theorem suppliedProduct_error {n : ℚ} {l : List (ℚ × Int)} {e : Op × Cause}
    (h : suppliedProduct n l = .error e) : e = (.mul, .beyondExact) ∨ e = (.pow, .beyondExact) := by
  unfold suppliedProduct at h
  cases hu : unitProduct 1 l with
  | ok p =>
    rw [hu] at h
    simp only at h
    split_ifs at h
    cases h; exact Or.inl rfl
  | error e' =>
    rw [hu] at h
    cases h
    exact unitProduct_error hu

/-- The objects of the outcome of a supplied amount: its value, or a raise of `withinExactLimit`. -/
theorem outObjs_suppliedOut {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ}
    {es : List Int} {d : Dimension} {xs : List Value} {o : Outcome}
    (h : suppliedOut c Φ names n es d xs = some o) :
    ∀ x ∈ outObjs c Φ o, x ∈ voObjs o ∨ x ∈ raiseObjs c Φ (.withinExactLimit .mul) ∨
      x ∈ raiseObjs c Φ (.withinExactLimit .pow) := by
  rw [suppliedOut_eq] at h
  cases hq : F1.qsOf xs names.length with
  | none => simp [hq] at h
  | some qs =>
    rw [hq] at h
    simp only [Option.bind_some] at h
    cases hp : suppliedProduct n (qs.zip es) with
    | ok p =>
      rw [hp] at h
      simp only [Option.some.injEq] at h
      subst h
      intro x hx
      exact Or.inl (by simpa [outObjs, voObjs] using hx)
    | error e =>
      rw [hp] at h
      simp only [Option.some.injEq] at h
      subst h
      intro x hx
      rw [outObjs_raise] at hx
      rcases suppliedProduct_error hp with rfl | rfl
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)

/-- The violation of an outcome is its object. -/
theorem srcsOf_sub_voObjs (o : Outcome) : ∀ x ∈ RoomCount.srcsOf (some o), x ∈ voObjs o := by
  cases o <;> simp [RoomCount.srcsOf, voObjs]

/-- What the end of `amount_sizes` gives, from the outcomes of the paths and of the sizes. -/
theorem ga_end (H : AmHyps) (A : AmIn) (hOk : AmOk A) {heap2 : eval.heap.Heap}
    (hext : HeapExtends A.heap0 heap2)
    (hE2 : StepEnvCore A.ctx heap2 A.c A.L A.memo A.es) (hcs2 : CellsSmall heap2)
    (hroom : heap2.cells.val.length + 8 < Usize.max)
    {exps : alloc.vec.Vec I64} (hexps : exps.val.map (fun z => z.val) = A.exps)
    {reads : alloc.vec.Vec eval.outcome.Place} {all : alloc.vec.Vec eval.outcome.Outcome}
    {osA : List Outcome}
    (hall : List.Forall₂ (OutcomeRep A.nodes heap2) all.val osA)
    (hlenA : A.fl.length ≤ osA.length) :
    (∀ y, amEnd A.ctx heap2 A.s A.n A.fs exps reads all = .ok y →
      ∃ o heap3 o_l, y = (.Done reads o, heap3) ∧ HeapExtends heap2 heap3 ∧
        WfHeap A.nodes heap3 ∧ CellsSmall heap3 ∧
        heap3.cells.val.length ≤ heap2.cells.val.length + 8 ∧
        OutcomeRep A.nodes heap3 o o_l ∧ strict osA A.sup = some o_l ∧
        ∀ S : List RoomLedger.SObj, (∀ x ∈ A.exactObjs, x ∈ S) → (∀ x ∈ voObjs o_l, x ∈ S) →
          Grow A.nodes S 0 heap2 heap3) ∧
    (∀ o_l, strict osA A.sup = some o_l →
      ∃ o heap3, amEnd A.ctx heap2 A.s A.n A.fs exps reads all = .ok (.Done reads o, heap3) ∧
        HeapExtends heap2 heap3 ∧ WfHeap A.nodes heap3 ∧ CellsSmall heap3 ∧
        heap3.cells.val.length ≤ heap2.cells.val.length + 8 ∧
        OutcomeRep A.nodes heap3 o o_l) := by
  have hpure := ga_pure hE2 hcs2
  have hwf2 : WfHeap A.nodes heap2 := hE2.2.1.2.2.1
  obtain ⟨r, heap2', hr, hg', hrr⟩ := s1_spec_exists_pair (s1_strict hwf2 (by omega)
    (alloc.vec.Vec.deref all) (by simpa [alloc.vec.Vec.deref] using hall))
  have hsg := spec_at (s1_strict_grow hwf2 (by omega) (alloc.vec.Vec.deref all)
    (by simpa [alloc.vec.Vec.deref] using hall)) hr
  unfold amEnd
  rw [hr]
  simp only [bind_ok, uncurry_apply_pair]
  cases r with
  | Violation o =>
    obtain ⟨hnot, hrep⟩ := hrr
    obtain ⟨hext', hwf', hlen', hcs'⟩ := hg'
    have hstrict : strict osA A.sup = Outcome.combined osA := by
      unfold strict
      simp [hnot]
    obtain ⟨o_l, hol, hol'⟩ : ∃ o_l, Outcome.combined osA = some o_l ∧
        OutcomeRep A.nodes heap2' o o_l := by
      cases hn : Outcome.combined osA with
      | none => simp [OptOutcomeRep, hn] at hrep
      | some o_l => exact ⟨o_l, rfl, by simpa [OptOutcomeRep, hn] using hrep⟩
    refine ⟨?_, ?_⟩
    · intro y hy
      have hy' := Result.ok_injective hy
      refine ⟨o, heap2', o_l, hy'.symm, hext', hwf', hcs' hcs2, by omega, hol',
        by rw [hstrict, hol], fun S _ hvo => hsg S fun x hx => hvo x ?_⟩
      rw [hol] at hx
      exact srcsOf_sub_voObjs o_l x hx
    · intro o_l' hs
      rw [hstrict, hol] at hs
      obtain rfl := Option.some.inj hs
      exact ⟨o, heap2', rfl, hext', hwf', hcs' hcs2, by omega, hol'⟩
  | Values vs =>
    have hSeq := s1_strict_values_heap hr
    subst heap2'
    obtain ⟨xs, hxs, hvrep⟩ := hrr
    obtain ⟨hallv, hlenx⟩ := ga_mapM_value_len hxs
    have hstrict : strict osA A.sup = A.sup xs := by
      unfold strict
      simp [hallv, hxs]
    have hnlen : (Slice.len A.fs).val = A.fl.length := by
      rw [Slice.len_val]
      exact hOk.len_eq
    obtain ⟨v, hv, hvval⟩ := gv_spec_ok (ga_measure_exponents A.fs)
    rw [hv]
    simp only [bind_ok]
    have hfd : List.Forall₂ (fun (p : Usize × I64) (f : Key × Nat × Nat × Int) =>
        NatRep p.1 f.2.1 ∧ IntRep p.2 f.2.2.2) (alloc.vec.Vec.deref v).val A.fl := by
      have := ga_fd_rep hOk.hF
      simpa [alloc.vec.Vec.deref, hvval] using this
    obtain ⟨dimension, hdim, hdr⟩ := gv_spec_ok
      (ga_factors_narrow H.factorsDim (alloc.vec.Vec.deref v) A.fl hE2 (gs_amount_len hOk.hcost) hfd (AmOk.fits A hOk))
    rw [hdim]
    simp only [bind_ok]
    have hvlen : (alloc.vec.Vec.deref vs).val.length = xs.length := by
      have := hvrep.length_eq
      simpa [ids, alloc.vec.Vec.deref] using this
    have hcl : (Slice.len A.fs).val ≤ (alloc.vec.Vec.deref vs).val.length := by
      omega
    obtain ⟨sv, hsv, hsvval⟩ := gv_spec_ok (ga_copy_tail (alloc.vec.Vec.deref vs) (Slice.len A.fs) hcl)
    rw [hsv]
    simp only [bind_ok]
    have hvals : ValuesRep A.nodes heap2 (alloc.vec.Vec.deref sv) (xs.drop A.fl.length) := by
      have h1 := List.forall₂_drop A.fl.length hvrep
      have h2 : (alloc.vec.Vec.deref sv).val.map (fun z => z.val) =
          (ids vs).drop A.fl.length := by
        rw [s1_deref_val, hsvval, hnlen, s1_deref_val]
        simp [ids, List.map_drop]
      unfold ValuesRep
      rw [h2]
      exact h1
    have hframe : FrameRep A.nodes heap2 A.s.frame.val A.Φ :=
      ga_frameRep_ext hext hOk.hS.1
    have hexps' : (alloc.vec.Vec.deref exps).val.map (fun z => z.val) = A.exps := by
      rw [s1_deref_val]; exact hexps
    have hdr' : DimListRep (alloc.vec.Vec.deref dimension).val (A.c.prog.factorsDim A.fl) := by
      rw [s1_deref_val]; exact hdr
    obtain ⟨out, heap3, hso, hext3, hlen3, hcs3, hwf3, hor⟩ := H.supplied A.ctx heap2 A.c A.s.frame A.Φ
      A.n A.nq (alloc.vec.Vec.deref exps) (alloc.vec.Vec.deref dimension)
      (alloc.vec.Vec.deref sv) (xs.drop A.fl.length) A.exps (A.c.prog.factorsDim A.fl) hpure hframe
      hOk.hn hOk.hq hexps' hdr' hvals hroom A.names (by simp [AmIn.names, AmIn.exps])
    have hsog := spec_at (supplied_out_grow (c := A.c) hpure hframe hOk.hn hOk.hq hexps' hdr' hvals
      hroom A.names (by simp [AmIn.names, AmIn.exps])) hso
    rw [hso]
    simp only [bind_ok]
    have hsup : A.sup xs = Ir.suppliedOut A.c A.Φ A.names A.nq A.exps (A.c.prog.factorsDim A.fl)
        (xs.drop A.fl.length) := rfl
    cases out with
    | none =>
      refine ⟨?_, ?_⟩
      · intro y hy
        exact absurd hy (by simp)
      · intro o_l hs
        rw [hstrict, hsup] at hs
        cases hl : Ir.suppliedOut A.c A.Φ A.names A.nq A.exps (A.c.prog.factorsDim A.fl)
          (xs.drop A.fl.length) with
        | none => rw [hl] at hs; simp at hs
        | some _ => rw [hl] at hor; exact absurd hor (by simp [OptOutcomeRep])
    | some o =>
      cases hl : Ir.suppliedOut A.c A.Φ A.names A.nq A.exps (A.c.prog.factorsDim A.fl)
          (xs.drop A.fl.length) with
      | none => rw [hl] at hor; exact absurd hor (by simp [OptOutcomeRep])
      | some o_l =>
        rw [hl] at hor
        have hor' : OutcomeRep A.nodes heap3 o o_l := hor
        refine ⟨?_, ?_⟩
        · intro y hy
          have hy' := Result.ok_injective hy
          refine ⟨o, heap3, o_l, hy'.symm, hext3, hwf3, hcs3, hlen3, hor', by rw [hstrict, hsup, hl],
            fun S hex hvo => hsog S fun x hx => ?_⟩
          rw [hl] at hx
          rcases outObjs_suppliedOut hl x hx with h1 | h1 | h1
          · exact hvo x h1
          · exact hex x (List.mem_append_left _ h1)
          · exact hex x (List.mem_append_right _ h1)
        · intro o_l' hs
          rw [hstrict, hsup, hl] at hs
          obtain rfl := Option.some.inj hs
          exact ⟨o, heap3, rfl, hext3, hwf3, hcs3, hlen3, hor'⟩

end Lemma.Link
