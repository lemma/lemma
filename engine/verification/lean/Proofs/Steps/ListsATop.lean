module
public import Proofs.Steps.ListsStepEnd
public import Proofs.Steps.ListsAAppend
public import Proofs.Primitives.Dimensions
public import Proofs.Steps.PureProofs

/-! `top_out` (`engine/src/core/eval/lists.rs`) and the rule of `top` (`step_top`): the
first elements of a list, so many as a whole number of at least zero says. The count is read first
(`count_of`), and only the thunks that are kept are taken from the list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical

/-- `raise`, from the scalar rules (`s1_raise`). -/
theorem gvRaise_proof : GvRaise := by
  intro ctx heap c frame Φ r q hp hΦ hreq hrs hlen hsm
  obtain ⟨hP, hWP, hwf, hδ, hT⟩ := hp
  have h := s1_raise hP hT rfl hwf hWP.1 (by omega) hsm hΦ hreq hrs
  obtain ⟨o, heap', hr, hx⟩ := s1_spec_exists_pair h
  exact ⟨o, heap', hr, hx.1, hx.2.2.1, hx.2.2.2.1, hx.2.1, hx.2.2.2.2⟩

/-- What `count_of` says of a valid number. -/
theorem count_of_spec (q : math.rationals.Rational) (hq : Rational.Valid q) :
    eval.lists.count_of q ⦃ r =>
      match r with
      | .Not => ¬ ∃ n : ℕ, (n : ℚ) = Rational.toQ q
      | .Some n => (n.val : ℚ) = Rational.toQ q
      | .More => ∃ N : ℕ, (N : ℚ) = Rational.toQ q ∧ Usize.max < N ⦄ := by
  have hbits : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 :=
    System.Platform.numBits_eq
  have hmax : Usize.max ≤ 2 ^ 64 - 1 := by
    rcases hbits with h | h <;> simp [Usize.max, Usize.numBits, h]
  have hcast : (UScalar.hcast .I128 core.num.Usize.MAX).val = (Usize.max : ℤ) := by
    rw [UScalar.hcast_val_eq]
    simp only [core.num.Usize.MAX, UScalar.ofNatCore_val_eq, IScalarTy.numBits, Int.bmod]
    split_ifs <;> omega
  have hw := hq.wf
  unfold eval.lists.count_of
  obtain ⟨b, hb, hbi⟩ := rationals_is_integer_ok hw
  rw [hb]
  simp only [Std.bind_ok]
  by_cases hint : b = true
  · simp only [hint, ↓reduceIte]
    obtain ⟨b1, hb1, hneg⟩ := rationals_is_negative_ok hw
    rw [hb1]
    simp only [Std.bind_ok]
    by_cases hn : b1 = true
    · simp only [hn, ↓reduceIte, spec_ok]
      rintro ⟨n, hn'⟩
      have h1 := hneg.mp hn
      have h2 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      linarith
    · simp only [hn, Bool.false_eq_true, ↓reduceIte]
      have hnonneg : ¬ Rational.toQ q < 0 := fun h => hn (hneg.mpr h)
      obtain ⟨m, hm⟩ := hbi.mp hint
      have hqm : Rational.toQ q = (m : ℚ) := hm
      have hm0 : 0 ≤ m := by
        have : ¬ (m : ℚ) < 0 := by rw [← hqm]; exact hnonneg
        exact_mod_cast not_lt.mp this
      have hmN : ((m.toNat : ℕ) : ℚ) = Rational.toQ q := by
        rw [hqm, ← Int.cast_natCast, Int.toNat_of_nonneg hm0]
      step with rationals_small_integer_spec hw hm as ⟨o, ho⟩
      rcases ho with ⟨x, rfl, hx⟩ | ⟨rfl, hr⟩
      · simp only [lift, Std.bind_ok]
        split_ifs with h1
        · simp only [spec_ok]
          have hlt : x.val ≤ (Usize.max : ℤ) := by rw [← hcast]; exact h1
          have hx0 : 0 ≤ x.val := by rw [hx]; exact hm0
          rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt hx0, hx]
          · exact hmN
          rcases hbits with h | h <;> simp [Usize.max, Usize.numBits, h] at hlt ⊢ <;> omega
        · simp only [spec_ok]
          refine ⟨m.toNat, hmN, ?_⟩
          have : ¬ x.val ≤ (UScalar.hcast .I128 core.num.Usize.MAX).val := h1
          omega
      · simp only [spec_ok]
        refine ⟨m.toNat, hmN, ?_⟩
        omega
  · simp only [hint, Bool.false_eq_true, ↓reduceIte, spec_ok]
    rintro ⟨n, hn'⟩
    apply hint
    apply hbi.mpr
    exact ⟨n, by exact_mod_cast hn'.symm⟩

theorem rat_natCast_take {q : ℚ} {n : ℕ} (h : (n : ℚ) = q) (ts : List Ir.Thunk) :
    ts.take q.num.toNat = ts.take n := by
  subst h
  simp

/-- A whole count larger than the input or the machine word selects
exactly the complete input. No conversion of such a count is needed. -/
theorem prefix_length_spec (q : math.rationals.Rational) (hq : Rational.Valid q)
    (len : Usize) (ts : List Ir.Thunk) (hl : len.val = ts.length) :
    ∃ count result, eval.lists.count_of q = ok count ∧
      eval.lists.prefix_length count len = ok result ∧
      match result with
      | none => ¬ ∃ n : ℕ, (n : ℚ) = Rational.toQ q
      | some n => n.val ≤ ts.length ∧
        ∃ N : ℕ, (N : ℚ) = Rational.toQ q ∧ ts.take n.val = ts.take N := by
  obtain ⟨count,run,ok⟩ := spec_imp_exists (count_of_spec q hq)
  cases count with
  | Not => exact ⟨_,none,run,rfl,ok⟩
  | Some k =>
    by_cases small : k < len
    · exact ⟨_,some k,run,by simp [eval.lists.prefix_length,small],
        by scalar_tac,k.val,ok,rfl⟩
    · exact ⟨_,some len,run,by simp [eval.lists.prefix_length,small],
        hl.le,k.val,ok,by rw [hl,List.take_length,List.take_of_length_le (by scalar_tac)]⟩
  | More =>
    obtain ⟨N,eq,large⟩ := ok
    exact ⟨_,some len,run,rfl,hl.le,N,eq,by
      rw [hl,List.take_length,List.take_of_length_le (by scalar_tac)]⟩

theorem top_out_char (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (frame : Usize) (Φ : Frame) (vs : Slice Usize) (xs : List Value) (henv : PureEnv ctx heap c)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap vs xs) :
    eval.lists.top_out ctx heap frame vs ⦃ r =>
      HeapExtends heap r.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2 ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2 r.1 (Ir.topOut c Φ xs) ∧
      ∀ o', Ir.topOut c Φ xs = some o' →
        r.2.cells.val.length ≤ heap.cells.val.length + 3 + 2 * o'.listLen ∧ CellsSmall r.2 ⦄ := by
  obtain ⟨hP, hWP, hwf, hδ, hroom, hsm, hT⟩ := henv
  have hRoom := ListRoom.of_stepRoom hroom hsm
  have hroom' := hRoom.slack
  unfold eval.lists.top_out eval.lists.try_top_out
  by_cases h2 : vs.val.length = 2
  · obtain ⟨a, b, x, y, hvab, rfl, hx, hy⟩ := valuesRep_two hvs h2
    have hc : (Slice.len vs = 2#usize) := (slice_len_eq vs 2#usize).mpr (by simpa using h2)
    have hb : (Slice.len vs != 2#usize) = false := by simp [hc]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [Lemma.Link.typ_slice_index vs 1#usize b (by simp [hvab])]
    simp only [Std.bind_ok]
    cases hy with
    | bool h =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, uncurry, spec_ok]
      exact ⟨HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | amt h hv hq hm =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, uncurry, spec_ok]
      exact ⟨HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | text h _ hp =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, uncurry, spec_ok]
      exact ⟨HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | inst h hj =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, uncurry, spec_ok]
      exact ⟨HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | list h _ ht =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, uncurry, spec_ok]
      exact ⟨HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | keyed h _ _ hr =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, uncurry, spec_ok]
      exact ⟨HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | range h hl hh =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, uncurry, spec_ok]
      exact ⟨HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | @num _ xn r q h hr hv hq =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok]
      obtain ⟨_,read⟩ := rational_checked heap hr hv
      have compute := read.direct
      simp only [compute,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      rw [Lemma.Link.typ_slice_index vs 0#usize a (by simp [hvab])]
      simp only [Std.bind_ok]
      obtain ⟨o, ho, hlm⟩ := spec_imp_exists (list_len_spec heap a x hx)
      rw [ho]
      simp only [Std.bind_ok]
      cases o with
      | none =>
        simp only [uncurry,bind_ok,spec_ok]
        cases hxa : x.asList? with
        | none =>
          exact ⟨HeapSpec.heapExtends_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut, hxa], by
            intro o' h; simp [Ir.topOut, hxa] at h⟩
        | some _ => rw [hxa] at hlm; exact hlm.elim
      | some len =>
        cases hxa : x.asList? with
        | none => rw [hxa] at hlm; exact hlm.elim
        | some ts =>
          rw [hxa] at hlm
          have hlts : ts.length ≤ stepRoom := hRoom.asList_len hx hxa
          obtain ⟨cnt,result,count,portion,selected⟩ := prefix_length_spec r hv len ts hlm
          simp only [count,portion,bind_ok]
          have hqx : Rational.toQ r = q := hq
          rw [hqx] at selected
          cases result with
          | none =>
            have hnex : ¬ ∃ n : ℕ, (n : ℚ) = q := selected
            have hyr : ValueRep ctx.program.exprs.nodes.val heap b.val (.num q) :=
              .num h hr hv hq
            have hreq : RequirementRep ctx.program.exprs.nodes.val heap
                (eval.heap.Requirement.CountWhole b) (.countWhole (.num q)) := hyr
            obtain ⟨o1,heap1,raised,hext1,hw1,hlen1,hcs1,hor⟩ := s1_spec_exists_pair
              (s1_raise hP hT rfl hwf hWP.1 (by omega) hsm hΦ hreq
                (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens]))
            simp only [plan.occurrences.Direct.Insts.Lemma_irEvalListsTopBuffer.count_whole,
              raised,uncurry,bind_ok,spec_ok]
            have hout : Ir.topOut c Φ [x, .num q] = some (c.raise Φ (.countWhole (.num q))) := by
              simp [Ir.topOut, hxa, hnex]
            refine ⟨hext1, hw1, ?_, ?_⟩
            · rw [hout]; exact hor
            · intro o' h
              rw [hout] at h
              cases h
              refine ⟨?_, hcs1⟩
              have : (c.raise Φ (.countWhole (.num q))).listLen = 0 := by
                unfold Ctx.raise; simp [Outcome.listLen]
              omega
          | some n =>
            obtain ⟨fits,N,hnq,take⟩ := selected
            have hex : ∃ m : ℕ, (m : ℚ) = q := ⟨N,hnq⟩
            have room := hRoom.len (2 * stepRoom + 2) (by omega)
            obtain ⟨_,readItems,heap1,items,rfl,hg1,ht⟩ := spec_imp_exists
              (prefix_items_spec heap n a x ts [] (by omega) (by simp; omega) hx hxa fits
                hwf (alloc.vec.Vec.new _) .nil)
            rw [List.nil_append] at ht
            have hl1 : heap1.cells.val.length + 2 ≤ Usize.max := by have := hg1.2.2.1; omega
            have size : items.val.length ≤ stepRoom := by
              have := ht.length_eq
              simp only [ids,List.length_map,List.length_take] at this
              omega
            obtain ⟨⟨id,dst⟩,make,hg2,hvr⟩ := spec_imp_exists
              (value_list_spec heap1 items _ hg1.2.1 hl1 size ht)
            unfold eval.cells.value_list at make
            simp only [directRows] at readItems
            simp only [plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
              plan.occurrences.Direct.Insts.Lemma_irEvalStepsListBuffer.list,readItems,make,
              uncurry,bind_ok,spec_ok]
            have hout : Ir.topOut c Φ [x, .num q] = some (.val (.list (ts.take n.val))) := by
              simp [Ir.topOut,hxa,hex,rat_natCast_take hnq,take]
            refine ⟨HeapSpec.heapExtends_trans hg1.1 hg2.1,hg2.2.1,?_,?_⟩
            · rw [hout]; exact .val hvr
            · intro o' h
              rw [hout] at h
              cases h
              refine ⟨?_,hg2.2.2.2 (hg1.2.2.2 hsm)⟩
              have e1 := hg1.2.2.1
              have e2 := hg2.2.2.1
              dsimp only at e2
              simp only [Outcome.listLen,List.length_take]
              omega
  · have hc : ¬ (Slice.len vs = 2#usize) := fun h => h2 (by simpa using (slice_len_eq vs 2#usize).mp h)
    have hb : (Slice.len vs != 2#usize) = true := by simpa using hc
    simp only [hb, ↓reduceIte, uncurry, bind_ok, spec_ok]
    have hlen := valuesRep_length hvs
    refine ⟨HeapSpec.heapExtends_refl _, hwf, ?_, ?_⟩
    · have : xs.length ≠ 2 := by omega
      match xs, this with
      | [], _ => simp [OptOutcomeRep, Ir.topOut]
      | [_], _ => simp [OptOutcomeRep, Ir.topOut]
      | [_, _], h => exact absurd rfl h
      | _ :: _ :: _ :: _, _ => simp [OptOutcomeRep, Ir.topOut]
    · intro o' h
      have : xs.length ≠ 2 := by omega
      match xs, this with
      | [], _ => simp [Ir.topOut] at h
      | [_], _ => simp [Ir.topOut] at h
      | [_, _], h => exact absurd rfl h
      | _ :: _ :: _ :: _, _ => simp [Ir.topOut] at h

end Lemma.Link.Lists
