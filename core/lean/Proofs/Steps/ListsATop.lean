module
public import Proofs.Steps.ListsStepEnd
public import Proofs.Primitives.Dimensions
public import Proofs.Steps.PureProofs

/-! Package S3 (part A): `top_out` (`core/src/eval/lists.rs`) and the rule of `top` (`step_top`): the
first elements of a list, so many as a whole number of at least zero says. The count is read first
(`count_of`), and only the thunks that are kept are taken from the list. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical

/-- `raise`, from the proof of package S1 (`s1_raise`). -/
theorem gvRaise_proof : GvRaise := by
  intro ctx heap c frame Φ r q hp hΦ hreq hlen hsm
  obtain ⟨hP, hWP, hwf, hδ⟩ := hp
  have h := s1_raise hP rfl hwf hWP (by omega) hsm hΦ hreq
  obtain ⟨o, heap', hr, hx⟩ := s1_spec_exists_pair h
  exact ⟨o, heap', hr, hx.1, hx.2.2.1, hx.2.2.2.1, hx.2.1, hx.2.2.2.2⟩

/-- The machine word has 64 bits when the heap has room for 2^45 cells. -/
theorem usize_numBits_64 (h : 2 ^ 45 ≤ Usize.max) : UScalarTy.Usize.numBits = 64 := by
  rcases System.Platform.numBits_eq with h32 | h64
  · exfalso
    have h2 : UScalarTy.Usize.numBits = 32 := h32
    have : Usize.max = 2 ^ 32 - 1 := by simp [Usize.max, Usize.numBits, h2]
    omega
  · exact h64

theorem nat_two_limbs {l : List U32} (h : l.length ≤ 2) : nat l = limbAt l 0 + base * limbAt l 1 := by
  match l, h with
  | [], _ => simp [nat, limbAt]
  | [x], _ => simp [nat, limbAt]
  | [x, y], _ => simp [nat, limbAt]

/-- What `count_of` says of a valid number. -/
theorem count_of_spec (q : math.rationals.Rational) (hq : Rational.Valid q)
    (h64 : UScalarTy.Usize.numBits = 64) :
    eval.lists.count_of q ⦃ r =>
      match r with
      | .Not => ¬ ∃ n : ℕ, (n : ℚ) = Rational.toQ q
      | .Some n => (n.val : ℚ) = Rational.toQ q
      | .More => ∃ N : ℕ, (N : ℚ) = Rational.toQ q ∧ 2 ^ 64 ≤ N ⦄ := by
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
      have hden : Natural.value q.denominator = 1 := hw.integer_iff.mpr (hbi.mp hint)
      have hneg' : q.negative = false := by
        by_contra h
        have h' : q.negative = true := by simpa using h
        have hN := hw.sign h'
        apply hnonneg
        have hpos : (0 : ℚ) < Natural.value q.numerator := by
          exact_mod_cast Nat.pos_of_ne_zero hN
        simp only [Rational.toQ, Rational.value, signed, h', hden, ↓reduceIte, Nat.cast_one, div_one]
        linarith
      have hqN : Rational.toQ q = (Natural.value q.numerator : ℚ) := by
        simp [Rational.toQ, Rational.value, signed, hneg', hden]
      step with Lemma.Proofs.Approximate.limb_count_bounds hw.numerator as ⟨cnt, hc1, hc2, hc3⟩
      by_cases hle : cnt ≤ 2#usize
      · simp only [hle, ↓reduceIte]
        step with dim_low_u64_spec q.numerator as ⟨i1, hi1⟩
        simp only [lift, Std.bind_ok, spec_ok]
        have hlen : q.numerator.limbs.val.length ≤ 2 := by
          have : cnt.val ≤ 2 := by scalar_tac
          omega
        have hval : i1.val = Natural.value q.numerator := by
          rw [hi1, ← nat_two_limbs hlen]; rfl
        have hlt : i1.val < 2 ^ 64 := by
          have := i1.hmax
          simpa [UScalarTy.numBits] using this
        rw [UScalar.cast_val_eq]
        have : (UScalarTy.Usize.numBits) = 64 := h64
        rw [this, Nat.mod_eq_of_lt hlt, hval, hqN]
      · simp only [hle, ↓reduceIte, spec_ok]
        have hcnt : 3 ≤ cnt.val := by scalar_tac
        have hNpos : 0 < Natural.value q.numerator := by
          by_contra h0
          have h0' : Natural.value q.numerator = 0 := by omega
          have hnil : q.numerator.limbs.val = [] := (hw.numerator.eq_nil).mpr h0'
          rw [hnil] at hc3
          simp only [List.length_nil] at hc3
          omega
        obtain ⟨-, hc4⟩ := hc2 hNpos
        refine ⟨Natural.value q.numerator, hqN.symm, ?_⟩
        have : base ^ 2 ≤ base ^ (cnt.val - 1) := Nat.pow_le_pow_right base_pos (by omega)
        have h2 : base ^ 2 = 2 ^ 64 := by unfold base; norm_num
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

theorem top_out_char (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (frame : Usize) (Φ : Frame) (vs : Slice Usize) (xs : List Value) (henv : PureEnv ctx heap c)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val frame.val Φ)
    (hvs : ValuesRep ctx.program.exprs.nodes.val heap.cells.val vs xs) :
    eval.lists.top_out ctx heap frame vs ⦃ r =>
      HeapExtends heap r.2 ∧ WfHeap ctx.program.exprs.nodes.val r.2.cells.val ∧
      OptOutcomeRep ctx.program.exprs.nodes.val r.2.cells.val r.1 (Ir.topOut c Φ xs) ∧
      ∀ o', Ir.topOut c Φ xs = some o' →
        r.2.cells.val.length ≤ heap.cells.val.length + 2 + 2 * o'.listLen ∧ CellsSmall r.2 ⦄ := by
  obtain ⟨hP, hWP, hwf, hδ, hroom, hsm⟩ := henv
  have hRoom : ListRoom heap := ⟨by unfold HeapRoom at hroom; omega, hsm⟩
  have hroom' : heap.cells.val.length + 2 ^ 45 ≤ Usize.max := hroom
  have h64 : UScalarTy.Usize.numBits = 64 := usize_numBits_64 (by omega)
  unfold eval.lists.top_out
  by_cases h2 : vs.val.length = 2
  · obtain ⟨a, b, x, y, hvab, rfl, hx, hy⟩ := valuesRep_two hvs h2
    have hc : (Slice.len vs = 2#usize) := (slice_len_eq vs 2#usize).mpr (by simpa using h2)
    have hb : (Slice.len vs != 2#usize) = false := by simp [hc]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [slice_index_ok vs 1#usize b (by simp [hvab])]
    simp only [Std.bind_ok]
    cases hy with
    | bool h =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact ⟨List.prefix_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | amt h hv hq hm =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact ⟨List.prefix_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | text h hp =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact ⟨List.prefix_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | inst h hj =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact ⟨List.prefix_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | list h ht =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact ⟨List.prefix_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | keyed h hr =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact ⟨List.prefix_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | range h hl hh =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok, spec_ok]
      exact ⟨List.prefix_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut], by
        intro o' h; simp [Ir.topOut] at h⟩
    | @num _ r q h hv hq =>
      rw [given_index_cell heap b _ h]
      simp only [Std.bind_ok]
      rw [rational_clone_eq r]
      simp only [Std.bind_ok]
      rw [slice_index_ok vs 0#usize a (by simp [hvab])]
      simp only [Std.bind_ok]
      obtain ⟨o, ho, hlm⟩ := spec_imp_exists (list_len_spec heap a x hx)
      rw [ho]
      simp only [Std.bind_ok]
      cases o with
      | none =>
        simp only [spec_ok]
        cases hxa : x.asList? with
        | none =>
          exact ⟨List.prefix_refl _, hwf, by simp [OptOutcomeRep, Ir.topOut, hxa], by
            intro o' h; simp [Ir.topOut, hxa] at h⟩
        | some _ => rw [hxa] at hlm; exact hlm.elim
      | some len =>
        cases hxa : x.asList? with
        | none => rw [hxa] at hlm; exact hlm.elim
        | some ts =>
          rw [hxa] at hlm
          have hlts : ts.length ≤ 2 ^ 30 := hRoom.asList_len hx hxa
          obtain ⟨cnt, hcnt, hcm⟩ := spec_imp_exists (count_of_spec r hv h64)
          rw [hcnt]
          simp only [Std.bind_ok]
          have hqx : Rational.toQ r = q := hq
          have hyr : ValueRep ctx.program.exprs.nodes.val heap.cells.val b.val (.num q) :=
            .num h hv hq
          cases cnt with
          | Not =>
            have hnex : ¬ ∃ n : ℕ, (n : ℚ) = q := by rw [← hqx]; exact hcm
            have hreq : ReqRep ctx.program.exprs.nodes.val heap.cells.val
                (eval.heap.Req.CountWhole b) (.countWhole (.num q)) := hyr
            step with s1_raise hP rfl hwf hWP (by omega) hsm hΦ hreq as
              ⟨o1, heap1, hext1, hw1, hlen1, hcs1, hor⟩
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
          | Some n =>
            have hnq : (n.val : ℚ) = q := by rw [← hqx]; exact hcm
            have hex : ∃ m : ℕ, (m : ℚ) = q := ⟨n.val, hnq⟩
            have hpre := as_list_prefix_spec heap a n x ts hwf (by
              have := hRoom.len (2 * 2 ^ 30 + 2) (by norm_num); omega) hx hxa
            step with hpre as ⟨first, heap1, hg1, hth1⟩
            have hl30 : first.val.length ≤ 2 ^ 30 := by
              have := hth1.length_eq
              simp only [ids, List.length_map, List.length_take] at this
              omega
            have hl1 : heap1.cells.val.length < Usize.max := by
              have := hg1.2.2.1; have := hRoom.len (2 * 2 ^ 30 + 2) (by norm_num); omega
            have hvl := value_list_spec heap1 first _ hg1.2.1 hl1 hl30 hth1
            unfold eval.cells.value_list at hvl
            step with hvl as ⟨v, heap2, hg2, hvr⟩
            have hout : Ir.topOut c Φ [x, .num q] = some (.val (.list (ts.take n.val))) := by
              simp [Ir.topOut, hxa, hex, rat_natCast_take hnq]
            have hfl : (ts.take n.val).length = min n.val ts.length := by simp
            refine ⟨hg1.1.trans hg2.1, hg2.2.1, ?_, ?_⟩
            · rw [hout]; exact .val hvr
            · intro o' h
              rw [hout] at h
              cases h
              refine ⟨?_, hg2.2.2.2 (hg1.2.2.2 hsm)⟩
              have e1 := hg1.2.2.1
              have e2 := hg2.2.2.1
              simp only [Outcome.listLen, hfl]
              omega
          | More =>
            obtain ⟨N, hNq, hN⟩ := hcm
            have hNq' : (N : ℚ) = q := by rw [← hqx]; exact hNq
            have hex : ∃ m : ℕ, (m : ℚ) = q := ⟨N, hNq'⟩
            have hlenv : len.val = ts.length := hlm
            have hpre := as_list_prefix_spec heap a len x ts hwf (by
              have := hRoom.len (2 * 2 ^ 30 + 2) (by norm_num); omega) hx hxa
            step with hpre as ⟨first, heap1, hg1, hth1⟩
            have hl30 : first.val.length ≤ 2 ^ 30 := by
              have := hth1.length_eq
              simp only [ids, List.length_map, List.length_take] at this
              omega
            have hl1 : heap1.cells.val.length < Usize.max := by
              have := hg1.2.2.1; have := hRoom.len (2 * 2 ^ 30 + 2) (by norm_num); omega
            have hvl := value_list_spec heap1 first _ hg1.2.1 hl1 hl30 hth1
            unfold eval.cells.value_list at hvl
            step with hvl as ⟨v, heap2, hg2, hvr⟩
            have htake : ts.take len.val = ts := List.take_of_length_le (by omega)
            have htake2 : ts.take N = ts := List.take_of_length_le (by omega)
            have hout : Ir.topOut c Φ [x, .num q] = some (.val (.list ts)) := by
              simp [Ir.topOut, hxa, hex, rat_natCast_take hNq', htake2]
            refine ⟨hg1.1.trans hg2.1, hg2.2.1, ?_, ?_⟩
            · rw [hout]; exact .val (by rw [htake] at hvr; exact hvr)
            · intro o' h
              rw [hout] at h
              cases h
              refine ⟨?_, hg2.2.2.2 (hg1.2.2.2 hsm)⟩
              have e1 := hg1.2.2.1
              have e2 := hg2.2.2.1
              simp only [Outcome.listLen]
              have : min len.val ts.length = ts.length := by omega
              omega
  · have hc : ¬ (Slice.len vs = 2#usize) := fun h => h2 (by simpa using (slice_len_eq vs 2#usize).mp h)
    have hb : (Slice.len vs != 2#usize) = true := by simpa using hc
    simp only [hb, ↓reduceIte, spec_ok]
    have hlen := valuesRep_length hvs
    refine ⟨List.prefix_refl _, hwf, ?_, ?_⟩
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

theorem pure_topOut : Pure.topOut := by
  intro ctx heap c frame Φ vs xs henv hΦ hvs
  obtain ⟨⟨r, heap'⟩, hr, hext, hw, hrep, -⟩ :=
    spec_imp_exists (top_out_char ctx heap c frame Φ vs xs henv hΦ hvs)
  exact ⟨r, heap', hr, hext, hw, hrep⟩

end Lemma.Link.Lists
