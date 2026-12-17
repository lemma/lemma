module
public import Proofs.Hnf
public import Proofs.Bytes.Address
public import Proofs.Math.NaturalsMachine
public import Proofs.Math.ApproximateNaturals
public import Proofs.Heap.Slots

/-! The integers and the loops of rows of `engine/src/core/eval/query/hnf.rs` (proof
plan 2.2). An `Integer` (a sign and a `Natural`, zero not negative) stands for an `Int` (`IntRep`),
and `signed`, `zero`, `from_i128`, `is_zero`, `is_negative`, `same`, `negate`, `opposite`, `add`,
`subtract`, `multiply` and `divide` (Euclidean, `Int.ediv` and `Int.emod`) refine the operations of
`Int`; their room is a bound on the numbers of limbs of the magnitudes, as the specs of
`math.naturals` take it. A row of `Integer`s stands for a row of `Int`s (`RowRep`), and the loops
`zeros`, `copied`, `negated`, `minus_multiple`, `euclid`, `reduced_above`, the gathering loop and
the column loop of `hnf` refine `zeros`, `copied`, `negated`, `minusMultiple`, `euclid`,
`reducedAbove`, `gather` and `columns` of `Specification/Ir/Hnf.lean`, when every row that the Lean
meets has entries of at most `roomLimbs` limbs (`RowsRoomy` of `euclidRows`, `gatherRows`,
`columnsRows`).
`RustHnfMember.lean` goes on with `hnf`, `reduces` and `member`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryHnf

/-! ## The integer of an `Integer` -/

/-- The integer of a sign and a magnitude. -/
def signedVal (negative : Bool) (n : Nat) : Int := if negative then -(n : Int) else (n : Int)

/-- The integer that an `Integer` stands for: its magnitude, negated when it is negative. -/
def ival (a : eval.query.hnf.Integer) : Int := signedVal a.negative (Natural.value a.magnitude)

/-- An `Integer` stands for the integer `z`: its magnitude is well formed, zero is not negative,
and `z` is its value. -/
def IntRep (a : eval.query.hnf.Integer) (z : Int) : Prop :=
  Natural.Wf a.magnitude ∧ (a.negative = true → Natural.value a.magnitude ≠ 0) ∧ ival a = z

theorem IntRep.natAbs {a : eval.query.hnf.Integer} {z : Int} (h : IntRep a z) :
    z.natAbs = Natural.value a.magnitude := by
  obtain ⟨-, -, rfl⟩ := h
  unfold ival signedVal
  split <;> simp

theorem IntRep.negative_iff {a : eval.query.hnf.Integer} {z : Int} (h : IntRep a z) :
    a.negative = true ↔ z < 0 := by
  obtain ⟨-, hn, rfl⟩ := h
  unfold ival signedVal
  cases hneg : a.negative
  · simp
  · have := hn hneg
    simp only [↓reduceIte, true_iff]
    omega

/-- Two integers are equal iff their signs and their magnitudes are. -/
theorem IntRep.eq_iff {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z)
    (hb : IntRep b w) :
    z = w ↔ a.negative = b.negative ∧ Natural.value a.magnitude = Natural.value b.magnitude := by
  obtain ⟨-, hna, rfl⟩ := ha
  obtain ⟨-, hnb, rfl⟩ := hb
  unfold ival signedVal
  cases hx : a.negative <;> cases hy : b.negative <;> simp_all

theorem IntRep.unique {a : eval.query.hnf.Integer} {z w : Int} (hz : IntRep a z)
    (hw : IntRep a w) : z = w := hz.2.2.symm.trans hw.2.2

/-- The magnitude of an integer below `base ^ k` has at most `k` limbs. -/
theorem IntRep.length_le {a : eval.query.hnf.Integer} {z : Int} (h : IntRep a z) {k : Nat} :
    a.magnitude.limbs.val.length ≤ k ↔ z.natAbs < base ^ k := by
  rw [h.natAbs]
  exact Natural.length_iff h.1

/-! ## Signs -/

@[step]
theorem signed_spec (negative : Bool) {magnitude : math.naturals.Natural}
    (hm : Natural.Wf magnitude) :
    eval.query.hnf.signed negative magnitude ⦃ r =>
      IntRep r (signedVal negative (Natural.value magnitude)) ∧ r.magnitude = magnitude ⦄ := by
  unfold eval.query.hnf.signed
  step with is_zero_spec hm as ⟨b, hb⟩
  split_ifs with h
  · have h0 := hb.mp h
    rw [spec_ok]
    refine ⟨⟨hm, by simp, ?_⟩, rfl⟩
    cases negative <;> simp [ival, signedVal, h0]
  · rw [spec_ok]
    exact ⟨⟨hm, fun _ hv => h (hb.mpr hv), rfl⟩, rfl⟩

@[step]
theorem opposite_spec (a b : Bool) : eval.query.hnf.opposite a b ⦃ r => r = (a != b) ⦄ := by
  unfold eval.query.hnf.opposite
  cases a <;> cases b <;> simp

@[step]
theorem zero_spec : eval.query.hnf.zero ⦃ r => IntRep r 0 ⦄ := by
  unfold eval.query.hnf.zero
  step with Lemma.Proofs.zero_spec as ⟨n, hn, hv⟩
  step with signed_spec false hn as ⟨r, hr, _⟩
  simpa [signedVal, hv] using hr

@[step]
theorem from_i128_spec (x : I128) : eval.query.hnf.from_i128 x ⦃ r => IntRep r x.val ⦄ := by
  unfold eval.query.hnf.from_i128
  split_ifs with h
  · have hx : x.val < 0 := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    simp only [lift, bind_ok]
    have h1 := hcast_u128 i1 (by omega)
    have hm := i1.hmax
    step as ⟨i3, hi3⟩
    step with from_u128_spec as ⟨n, hn, hnv⟩
    step with signed_spec true hn as ⟨r, hr, _⟩
    convert hr using 1
    simp only [signedVal, ↓reduceIte, hnv]
    omega
  · have hx : 0 ≤ x.val := by scalar_tac
    simp only [lift, bind_ok]
    have h1 := hcast_u128 x hx
    step with from_u128_spec as ⟨n, hn, hnv⟩
    step with signed_spec false hn as ⟨r, hr, _⟩
    convert hr using 1
    simp only [signedVal, Bool.false_eq_true, ↓reduceIte, hnv]
    omega

@[step]
theorem is_zero_spec {a : eval.query.hnf.Integer} {z : Int} (ha : IntRep a z) :
    eval.query.hnf.is_zero a ⦃ r => r = true ↔ z = 0 ⦄ := by
  unfold eval.query.hnf.is_zero
  step with Lemma.Proofs.is_zero_spec ha.1 as ⟨b, hb⟩
  rw [hb, ← ha.natAbs]
  omega

@[step]
theorem is_negative_spec {a : eval.query.hnf.Integer} {z : Int} (ha : IntRep a z) :
    eval.query.hnf.is_negative a ⦃ r => r = true ↔ z < 0 ⦄ := by
  unfold eval.query.hnf.is_negative
  simp only [spec_ok]
  exact ha.negative_iff

@[step]
theorem same_spec {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z)
    (hb : IntRep b w) : eval.query.hnf.same a b ⦃ r => r = true ↔ z = w ⦄ := by
  unfold eval.query.hnf.same
  rw [IntRep.eq_iff ha hb]
  split_ifs with h
  · step with Approximate.same_spec ha.1 hb.1 as ⟨r, hr⟩
    rw [hr]
    simp [h]
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun hv => h hv.1

theorem integer_clone_eq (a : eval.query.hnf.Integer) :
    eval.query.hnf.Integer.Insts.CoreCloneClone.clone a = ok a := by
  simp [eval.query.hnf.Integer.Insts.CoreCloneClone.clone, natural_clone_eq, lift,
    core.clone.impls.CloneBool.clone]

@[step]
theorem negate_spec {a : eval.query.hnf.Integer} {z : Int} (ha : IntRep a z) :
    eval.query.hnf.negate a ⦃ r => IntRep r (-z) ∧ r.magnitude = a.magnitude ⦄ := by
  unfold eval.query.hnf.negate
  rw [natural_clone_eq, bind_ok]
  obtain ⟨hwf, hnz, rfl⟩ := ha
  step with signed_spec (¬ a.negative) hwf as ⟨r, hr, hm⟩
  refine ⟨?_, hm⟩
  have he : -ival a = signedVal (decide ¬ a.negative = true) (Natural.value a.magnitude) := by
    unfold ival signedVal
    cases a.negative <;> simp
  rw [he]
  exact hr

/-! ## Sums, products and quotients -/

@[step]
theorem add_spec {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z) (hb : IntRep b w)
    (hla : a.magnitude.limbs.val.length < Usize.max)
    (hlb : b.magnitude.limbs.val.length < Usize.max) :
    eval.query.hnf.add a b ⦃ r => IntRep r (z + w) ⦄ := by
  unfold eval.query.hnf.add
  obtain ⟨hwa, hna, rfl⟩ := ha
  obtain ⟨hwb, hnb, rfl⟩ := hb
  split_ifs with h
  · step with add_natural_spec a.magnitude b.magnitude hla hlb as ⟨n, hn, hnv⟩
    step with signed_spec a.negative hn as ⟨r, hr, _⟩
    have he : ival a + ival b = signedVal a.negative (Natural.value n) := by
      unfold ival signedVal
      rw [hnv, ← h]
      cases a.negative <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
    rw [he]
    exact hr
  · step with compare_natural_spec hwa hwb as ⟨o, ho⟩
    cases o with
    | Less =>
      have ho : Natural.value a.magnitude < Natural.value b.magnitude := ho
      step with subtract_natural_spec hwa ho.le as ⟨n, hn, hnv⟩
      step with signed_spec b.negative hn as ⟨r, hr, _⟩
      have he : ival a + ival b = signedVal b.negative (Natural.value n) := by
        unfold ival signedVal
        rw [hnv]
        cases hx : a.negative <;> cases hy : b.negative <;> simp_all <;> omega
      rw [he]
      exact hr
    | Equal =>
      have ho : Natural.value a.magnitude = Natural.value b.magnitude := ho
      step with zero_spec as ⟨r, hr⟩
      have he : ival a + ival b = 0 := by
        unfold ival signedVal
        cases hx : a.negative <;> cases hy : b.negative <;> simp_all
      rw [he]
      exact hr
    | Greater =>
      have ho : Natural.value b.magnitude < Natural.value a.magnitude := ho
      step with subtract_natural_spec hwb ho.le as ⟨n, hn, hnv⟩
      step with signed_spec a.negative hn as ⟨r, hr, _⟩
      have he : ival a + ival b = signedVal a.negative (Natural.value n) := by
        unfold ival signedVal
        rw [hnv]
        cases hx : a.negative <;> cases hy : b.negative <;> simp_all <;> omega
      rw [he]
      exact hr

@[step]
theorem subtract_spec {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z)
    (hb : IntRep b w) (hla : a.magnitude.limbs.val.length < Usize.max)
    (hlb : b.magnitude.limbs.val.length < Usize.max) :
    eval.query.hnf.subtract a b ⦃ r => IntRep r (z - w) ⦄ := by
  unfold eval.query.hnf.subtract
  step with negate_spec hb as ⟨n, hn, hm⟩
  step with add_spec ha hn hla (by rw [hm]; exact hlb) as ⟨r, hr⟩
  rw [sub_eq_add_neg]
  exact hr

@[step]
theorem multiply_spec {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z)
    (hb : IntRep b w)
    (h : a.magnitude.limbs.val.length + b.magnitude.limbs.val.length ≤ Usize.max) :
    eval.query.hnf.multiply a b ⦃ r => IntRep r (z * w) ⦄ := by
  unfold eval.query.hnf.multiply
  obtain ⟨hwa, hna, rfl⟩ := ha
  obtain ⟨hwb, hnb, rfl⟩ := hb
  step with opposite_spec as ⟨s, hs⟩
  step with multiply_natural_spec a.magnitude b.magnitude h as ⟨n, hn, hnv⟩
  step with signed_spec s hn as ⟨r, hr, _⟩
  have he : ival a * ival b = signedVal s (Natural.value n) := by
    unfold ival signedVal
    rw [hnv, hs]
    cases a.negative <;> cases b.negative <;> simp
  rw [he]
  exact hr

/-- The Euclidean quotient and remainder by an integer that is not zero, from those of the
magnitudes: `Int.ediv` and `Int.emod` of the integers of signs and magnitudes. -/
theorem signed_ediv_emod (sa sb : Bool) (m k : Nat) (hk : 0 < k) (hm : sa = true → m ≠ 0) :
    signedVal sa m / signedVal sb k =
        (if sa = false ∨ m % k = 0 then signedVal (sa != sb) (m / k)
          else signedVal (!sb) (m / k + 1)) ∧
      signedVal sa m % signedVal sb k =
        (if sa = false ∨ m % k = 0 then ((m % k : Nat) : Int) else ((k - m % k : Nat) : Int)) := by
  have hdm := Nat.div_add_mod m k
  have hlt := Nat.mod_lt m hk
  generalize m / k = Q at hdm ⊢
  generalize m % k = R at hdm hlt ⊢
  subst hdm
  have hkz : (0 : Int) < k := by exact_mod_cast hk
  have hRk : (R : Int) < k := by exact_mod_cast hlt
  cases sb with
  | false =>
    rw [show signedVal false k = (k : Int) by simp [signedVal], Int.ediv_emod_unique hkz]
    cases sa <;> by_cases hR : R = 0
    · subst hR; simpa [signedVal] using hk
    · simp [signedVal, hR]; omega
    · subst hR; simpa [signedVal] using hk
    · simp [signedVal, hR, Nat.cast_sub hlt.le]; refine ⟨by ring, by omega, by omega⟩
  | true =>
    rw [show signedVal true k = -(k : Int) by simp [signedVal], Int.ediv_emod_unique' (by omega)]
    cases sa <;> by_cases hR : R = 0
    · subst hR; simpa [signedVal] using hk
    · simp [signedVal, hR]; omega
    · subst hR; simpa [signedVal] using hk
    · simp [signedVal, hR, Nat.cast_sub hlt.le]; refine ⟨by ring, by omega, by omega⟩

@[step]
theorem divide_spec {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z)
    (hb : IntRep b w) (hw0 : w ≠ 0) (hla : a.magnitude.limbs.val.length + 1 < Usize.max) :
    eval.query.hnf.divide a b ⦃ d => IntRep d.quotient (z / w) ∧ IntRep d.remainder (z % w) ⦄ := by
  unfold eval.query.hnf.divide
  have hza := ha.natAbs
  have hzb := hb.natAbs
  have hk : 0 < Natural.value b.magnitude := by rw [← hzb]; omega
  have hma := ha.2.1
  have hz := ha.2.2
  have hw := hb.2.2
  have hwfa := ha.1
  have hwfb := hb.1
  have hed := signed_ediv_emod a.negative b.negative _ _ hk hma
  rw [ival] at hz hw
  rw [← hz, ← hw]
  step with is_zero_spec hb as ⟨b0, hb0⟩
  have hb0' : b0 = false := by
    cases b0
    · rfl
    · exact absurd (hb0.mp rfl) hw0
  rw [hb0']
  simp only [massert, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
  step with divide_natural_spec hwfa hwfb hk (by omega) as ⟨dv, hq, hr, hqv, hrv⟩
  split_ifs with hneg
  · step with Lemma.Proofs.is_zero_spec hr as ⟨b2, hb2⟩
    split_ifs with hb2'
    · have hR : Natural.value a.magnitude % Natural.value b.magnitude = 0 := by
        rw [← hrv]; exact hb2.mp hb2'
      step with opposite_spec as ⟨s, hs⟩
      step with signed_spec s hq as ⟨i, hi, _⟩
      step with signed_spec false hr as ⟨i1, hi1, _⟩
      rw [hed.1, hed.2, ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hR)),
        ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hR))]
      refine ⟨by rw [hs] at hi; rw [← hqv]; exact hi, ?_⟩
      convert hi1 using 1
      rw [hrv]
      simp [signedVal]
    · have hR : Natural.value a.magnitude % Natural.value b.magnitude ≠ 0 := by
        rw [← hrv]; exact fun h => hb2' (hb2.mpr h)
      step with one_natural_spec as ⟨one, hone, honev⟩
      have hql : dv.quotient.limbs.val.length < Usize.max := by
        have : dv.quotient.limbs.val.length ≤ a.magnitude.limbs.val.length := by
          rw [Natural.length_iff hq, hqv]
          exact lt_of_le_of_lt (Nat.div_le_self _ _) ((Natural.length_iff hwfa).mp le_rfl)
        omega
      have hol : one.limbs.val.length < Usize.max := by
        have : one.limbs.val.length ≤ 1 := by
          rw [Natural.length_iff hone, honev]; decide
        have : (1 : Nat) < Usize.max := by scalar_tac
        omega
      step with add_natural_spec dv.quotient one hql hol as ⟨q1, hq1, hq1v⟩
      step with signed_spec (¬ b.negative) hq1 as ⟨i, hi, _⟩
      have hle : Natural.value dv.remainder ≤ Natural.value b.magnitude := by
        rw [hrv]; exact (Nat.mod_lt _ hk).le
      step with subtract_natural_spec hr hle as ⟨n1, hn1, hn1v⟩
      step with signed_spec false hn1 as ⟨i1, hi1, _⟩
      have hc : ¬ (a.negative = false ∨
          Natural.value a.magnitude % Natural.value b.magnitude = 0) := by
        simp [hneg, hR]
      rw [hed.1, hed.2, ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
      refine ⟨?_, ?_⟩
      · convert hi using 2
        · simp
        · rw [hq1v, hqv, honev]
      · convert hi1 using 1
        rw [hn1v, hrv]
        simp [signedVal]
  · have hneg' : a.negative = false := by simpa using hneg
    step with opposite_spec as ⟨s, hs⟩
    step with signed_spec s hq as ⟨i, hi, _⟩
    step with signed_spec false hr as ⟨i1, hi1, _⟩
    rw [hed.1, hed.2, ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hneg')),
      ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hneg'))]
    refine ⟨by rw [hs] at hi; rw [← hqv]; exact hi, ?_⟩
    convert hi1 using 1
    rw [hrv]
    simp [signedVal]

/-! ## Rows -/

open Lemma.Ir.Hnf Lemma.Link.HeapSpec

/-- A row of `Integer`s stands for a row of integers, entry by entry. -/
def RowRep (v : List eval.query.hnf.Integer) (r : List Int) : Prop := List.Forall₂ IntRep v r

theorem roomLimbs_lt : 2 * roomLimbs + 2 < Usize.max := by
  have fit := Lemma.Bytes.AddressWidth.hnfScratch (w := .current)
    (n := 2 * roomLimbs + 2) (by rw [roomLimbs_def])
  have width : Lemma.Bytes.AddressWidth.current.bits = System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Lemma.Bytes.AddressWidth.current, h, Lemma.Bytes.AddressWidth.bits]
  have idx := fit.index (by decide)
  rw [width] at idx
  simpa only [Usize.max, Usize.numBits, UScalarTy.numBits] using idx

theorem IntRep.length_room {a : eval.query.hnf.Integer} {z : Int} (h : IntRep a z) (hr : Roomy z) :
    a.magnitude.limbs.val.length ≤ roomLimbs := h.length_le.mpr hr

theorem entry_eq {r : List Int} {i : Nat} (h : i < r.length) : entry r i = r[i] := by
  simp [entry, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem rowRep_get {v : List eval.query.hnf.Integer} {r : List Int} (h : RowRep v r) {i : Nat}
    (hi : i < r.length) : ∃ x, v[i]? = some x ∧ IntRep x (entry r i) := by
  have hl := h.length_eq
  refine ⟨v[i]'(by omega), List.getElem?_eq_getElem _, ?_⟩
  rw [entry_eq hi]
  exact (List.forall₂_iff_get.mp h).2 i (by omega) hi

theorem rowRep_append {v : List eval.query.hnf.Integer} {r : List Int} (h : RowRep v r)
    {x : eval.query.hnf.Integer} {z : Int} (hx : IntRep x z) : RowRep (v ++ [x]) (r ++ [z]) :=
  List.rel_append h (List.Forall₂.cons hx List.Forall₂.nil)

theorem rowRep_length {v : List eval.query.hnf.Integer} {r : List Int} (h : RowRep v r) :
    v.length = r.length := h.length_eq

theorem range_map_succ (f : Nat → Int) (i : Nat) :
    (List.range (i + 1)).map f = (List.range i).map f ++ [f i] := by
  rw [List.range_succ, List.map_append]
  rfl

/-- A Euclidean quotient is no larger than the dividend. -/
theorem roomy_ediv {x y : Int} (h : Roomy x) : Roomy (x / y) :=
  lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs x y) h

/-- The entry `a - q * b` of rows whose entries are `Roomy`: the room of `subtract` and
`multiply`. -/
theorem minus_entry_ok {x q y : eval.query.hnf.Integer} {a z b : Int} (hx : IntRep x a)
    (hq : IntRep q z) (hy : IntRep y b) (ha : Roomy a) (hz : Roomy z) (hb : Roomy b) :
    ∃ p r, eval.query.hnf.multiply q y = ok p ∧ eval.query.hnf.subtract x p = ok r ∧
      IntRep r (a - z * b) := by
  have hlq := hq.length_room hz
  have hly := hy.length_room hb
  have hlx := hx.length_room ha
  have hl := roomLimbs_lt
  obtain ⟨p, hp, hpv⟩ := spec_imp_exists (multiply_spec hq hy (by omega))
  have hpl : p.magnitude.limbs.val.length ≤ 2 * roomLimbs := by
    rw [hpv.length_le, Int.natAbs_mul, two_mul, pow_add]
    unfold Roomy at hz hb
    exact Nat.mul_lt_mul'' hz hb
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (subtract_spec hx hpv (by omega) (by omega))
  exact ⟨p, r, hp, hr, hrv⟩

/-! ## The loops of rows -/

theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ w : alloc.vec.Vec α, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w, hw, hv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v x h)
  exact ⟨w, hw, hv⟩

theorem zeros_loop_spec (width : Usize) (out : alloc.vec.Vec eval.query.hnf.Integer) (i : Usize)
    (hi : i.val ≤ width.val) (h : RowRep out.val ((List.range i.val).map fun _ => (0 : Int))) :
    eval.query.hnf.zeros_loop width out i ⦃ r => RowRep r.val (zeros width.val) ⦄ := by
  unfold eval.query.hnf.zeros_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.query.hnf.Integer × Usize => width.val - q.2.val)
    (inv := fun q => q.2.val ≤ width.val ∧
      RowRep q.1.val ((List.range q.2.val).map fun _ => (0 : Int)))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho ⊢
    unfold eval.query.hnf.zeros_loop.body
    split_ifs with hlt
    · have hlt' : j.val < width.val := hlt
      obtain ⟨z, hz, hzv⟩ := spec_imp_exists zero_spec
      rw [hz, bind_ok]
      have hol : o.val.length < Usize.max := by
        rw [rowRep_length ho]; simp; scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := push_ok o z hol
      rw [ho1, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      rw [hj1, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      rw [ho1v, hj1', range_map_succ]
      exact rowRep_append ho hzv
    · rw [spec_ok]
      have hj' : j.val = width.val := by scalar_tac
      rw [hj'] at ho
      exact ho
  · exact ⟨hi, h⟩

@[step]
theorem zeros_spec (width : Usize) :
    eval.query.hnf.zeros width ⦃ r => RowRep r.val (zeros width.val) ⦄ :=
  zeros_loop_spec width _ _ (by simp) (by simp [RowRep, alloc.vec.Vec.with_capacity])

/-- The loop of `copied`. -/
theorem copied_loop_spec (a : Slice eval.query.hnf.Integer) (width : Usize) {ra : List Int}
    (ha : RowRep a.val ra) (hw : width.val ≤ ra.length)
    (out : alloc.vec.Vec eval.query.hnf.Integer) (i : Usize) (hi : i.val ≤ width.val)
    (h : RowRep out.val ((List.range i.val).map fun j => entry ra j)) :
    eval.query.hnf.copied_loop a width out i ⦃ r => RowRep r.val (copied width.val ra) ⦄ := by
  unfold eval.query.hnf.copied_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.query.hnf.Integer × Usize => width.val - q.2.val)
    (inv := fun q => q.2.val ≤ width.val ∧
      RowRep q.1.val ((List.range q.2.val).map fun j => entry ra j))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho ⊢
    unfold eval.query.hnf.copied_loop.body
    split_ifs with hlt
    · have hlt' : j.val < width.val := hlt
      obtain ⟨x, hx, hxv⟩ := rowRep_get ha (i := j.val) (by omega)
      rw [slice_index_ok hx, bind_ok, integer_clone_eq, bind_ok]
      have hol : o.val.length < Usize.max := by
        rw [rowRep_length ho]; simp; scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := push_ok o x hol
      rw [ho1, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      rw [hj1, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      rw [ho1v, hj1', range_map_succ]
      exact rowRep_append ho hxv
    · rw [spec_ok]
      have hj' : j.val = width.val := by scalar_tac
      rw [hj'] at ho
      exact ho
  · exact ⟨hi, h⟩

@[step]
theorem copied_spec (a : Slice eval.query.hnf.Integer) (width : Usize) {ra : List Int}
    (ha : RowRep a.val ra) (hw : width.val ≤ ra.length) :
    eval.query.hnf.copied a width ⦃ r => RowRep r.val (copied width.val ra) ⦄ :=
  copied_loop_spec a width ha hw _ _ (by simp) (by simp [RowRep, alloc.vec.Vec.with_capacity])

/-- The loop of `negated`. -/
theorem negated_loop_spec (a : Slice eval.query.hnf.Integer) (width : Usize) {ra : List Int}
    (ha : RowRep a.val ra) (hw : width.val ≤ ra.length)
    (out : alloc.vec.Vec eval.query.hnf.Integer) (i : Usize) (hi : i.val ≤ width.val)
    (h : RowRep out.val ((List.range i.val).map fun j => -entry ra j)) :
    eval.query.hnf.negated_loop a width out i ⦃ r => RowRep r.val (negated width.val ra) ⦄ := by
  unfold eval.query.hnf.negated_loop
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec eval.query.hnf.Integer × Usize => width.val - q.2.val)
    (inv := fun q => q.2.val ≤ width.val ∧
      RowRep q.1.val ((List.range q.2.val).map fun j => -entry ra j))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho ⊢
    unfold eval.query.hnf.negated_loop.body
    split_ifs with hlt
    · have hlt' : j.val < width.val := hlt
      obtain ⟨x, hx, hxv⟩ := rowRep_get ha (i := j.val) (by omega)
      rw [slice_index_ok hx, bind_ok]
      obtain ⟨y, hy, hyv, -⟩ := spec_imp_exists (negate_spec hxv)
      rw [hy, bind_ok]
      have hol : o.val.length < Usize.max := by
        rw [rowRep_length ho]; simp; scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := push_ok o y hol
      rw [ho1, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      rw [hj1, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      rw [ho1v, hj1', range_map_succ]
      exact rowRep_append ho hyv
    · rw [spec_ok]
      have hj' : j.val = width.val := by scalar_tac
      rw [hj'] at ho
      exact ho
  · exact ⟨hi, h⟩

@[step]
theorem negated_spec (a : Slice eval.query.hnf.Integer) (width : Usize) {ra : List Int}
    (ha : RowRep a.val ra) (hw : width.val ≤ ra.length) :
    eval.query.hnf.negated a width ⦃ r => RowRep r.val (negated width.val ra) ⦄ :=
  negated_loop_spec a width ha hw _ _ (by simp) (by simp [RowRep, alloc.vec.Vec.with_capacity])

/-- The loop of `minus_multiple`. -/
theorem minus_multiple_loop_spec (a : Slice eval.query.hnf.Integer) (q : eval.query.hnf.Integer)
    (b : Slice eval.query.hnf.Integer) (width : Usize) {ra rb : List Int} {z : Int}
    (ha : RowRep a.val ra) (hq : IntRep q z) (hb : RowRep b.val rb) (hwa : width.val ≤ ra.length)
    (hwb : width.val ≤ rb.length) (hra : ∀ x ∈ ra, Roomy x) (hz : Roomy z)
    (hrb : ∀ x ∈ rb, Roomy x)
    (out : alloc.vec.Vec eval.query.hnf.Integer) (i : Usize) (hi : i.val ≤ width.val)
    (h : RowRep out.val ((List.range i.val).map fun j => entry ra j - z * entry rb j)) :
    eval.query.hnf.minus_multiple_loop a q b width out i ⦃ r =>
      RowRep r.val (minusMultiple width.val ra z rb) ⦄ := by
  unfold eval.query.hnf.minus_multiple_loop
  apply loop.spec_decr_nat
    (measure := fun p : alloc.vec.Vec eval.query.hnf.Integer × Usize => width.val - p.2.val)
    (inv := fun p => p.2.val ≤ width.val ∧
      RowRep p.1.val ((List.range p.2.val).map fun j => entry ra j - z * entry rb j))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho ⊢
    unfold eval.query.hnf.minus_multiple_loop.body
    split_ifs with hlt
    · have hlt' : j.val < width.val := hlt
      obtain ⟨x, hx, hxv⟩ := rowRep_get ha (i := j.val) (by omega)
      obtain ⟨y, hy, hyv⟩ := rowRep_get hb (i := j.val) (by omega)
      rw [slice_index_ok hx, bind_ok, slice_index_ok hy, bind_ok]
      have hxr : Roomy (entry ra j.val) := by
        rw [entry_eq (by omega)]; exact hra _ (List.getElem_mem _)
      have hyr : Roomy (entry rb j.val) := by
        rw [entry_eq (by omega)]; exact hrb _ (List.getElem_mem _)
      obtain ⟨p, r, hp, hr, hrv⟩ := minus_entry_ok hxv hq hyv hxr hz hyr
      rw [hp, bind_ok, hr, bind_ok]
      have hol : o.val.length < Usize.max := by
        rw [rowRep_length ho]; simp; scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := push_ok o r hol
      rw [ho1, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      rw [hj1, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      rw [ho1v, hj1', range_map_succ]
      exact rowRep_append ho hrv
    · rw [spec_ok]
      have hj' : j.val = width.val := by scalar_tac
      rw [hj'] at ho
      exact ho
  · exact ⟨hi, h⟩

@[step]
theorem minus_multiple_spec (a : Slice eval.query.hnf.Integer) (q : eval.query.hnf.Integer)
    (b : Slice eval.query.hnf.Integer) (width : Usize) {ra rb : List Int} {z : Int}
    (ha : RowRep a.val ra) (hq : IntRep q z) (hb : RowRep b.val rb) (hwa : width.val ≤ ra.length)
    (hwb : width.val ≤ rb.length) (hra : ∀ x ∈ ra, Roomy x) (hz : Roomy z)
    (hrb : ∀ x ∈ rb, Roomy x) :
    eval.query.hnf.minus_multiple a q b width ⦃ r =>
      RowRep r.val (minusMultiple width.val ra z rb) ⦄ := by
  unfold eval.query.hnf.minus_multiple
  step with is_zero_spec hq as ⟨zero, hzq⟩
  split
  · rename_i h
    rw [hzq.mp h]
    simpa [minusMultiple, copied] using copied_spec a width ha hwa
  · exact minus_multiple_loop_spec a q b width ha hq hb hwa hwb hra hz hrb _ _ (by simp)
      (by simp [RowRep, alloc.vec.Vec.with_capacity])

/-- `check_width`: a row of `width` entries passes. -/
theorem check_width_spec (row : Slice eval.query.hnf.Integer) (width : Usize)
    (h : row.val.length = width.val) : eval.query.hnf.check_width row width = ok () := by
  unfold eval.query.hnf.check_width
  have : Slice.len row = width := by
    apply UScalar.eq_of_val_eq
    simp [h]
  simp [this, massert]

/-- A row of `Integer`s is cloned as itself. -/
theorem row_clone_eq (v : alloc.vec.Vec eval.query.hnf.Integer) :
    alloc.vec.CloneVec.clone eval.query.hnf.Integer.Insts.CoreCloneClone v = ok v :=
  vec_clone integer_clone_eq v

/-! ## Euclid on two rows -/

theorem minusMultiple_length (n : Nat) (a : List Int) (q : Int) (b : List Int) :
    (minusMultiple n a q b).length = n := by simp [minusMultiple]

theorem negated_length (n : Nat) (a : List Int) : (negated n a).length = n := by simp [negated]

theorem zeros_length (n : Nat) : (zeros n).length = n := by simp [zeros]

theorem copied_length (n : Nat) (a : List Int) : (copied n a).length = n := by simp [copied]

theorem euclidRows_zero {n col : Nat} {a b : List Int} (h : entry b col = 0) :
    euclidRows n col a b = [a, b] := by
  rw [euclidRows, ite_eq_left h]

theorem euclidRows_step {n col : Nat} {a b : List Int} (h : entry b col ≠ 0) :
    euclidRows n col a b =
      a :: euclidRows n col b (minusMultiple n a (entry a col / entry b col) b) := by
  rw [euclidRows, ite_eq_right h]

theorem euclidRows_head {n col : Nat} {a b : List Int} : a ∈ euclidRows n col a b := by
  by_cases h : entry b col = 0
  · rw [euclidRows_zero h]; simp
  · rw [euclidRows_step h]; simp

theorem euclidRows_second {n col : Nat} {a b : List Int} : b ∈ euclidRows n col a b := by
  by_cases h : entry b col = 0
  · rw [euclidRows_zero h]; simp
  · rw [euclidRows_step h]; exact List.mem_cons_of_mem _ euclidRows_head

theorem euclid_zero {n col : Nat} {a b : List Int} (h : entry b col = 0) :
    euclid n col a b = (a, b) := by
  rw [euclid, ite_eq_left h]

theorem euclid_step {n col : Nat} {a b : List Int} (h : entry b col ≠ 0) :
    euclid n col a b = euclid n col b (minusMultiple n a (entry a col / entry b col) b) := by
  rw [euclid, ite_eq_right h]

/-- The measure of the loop of `euclid`: the magnitude of the second row at the column. -/
def euclidMeasure (column : Nat)
    (p : alloc.vec.Vec eval.query.hnf.Integer × alloc.vec.Vec eval.query.hnf.Integer) : Nat :=
  match p.2.val[column]? with
  | some x => (ival x).natAbs
  | none => 0

/-- `euclid`: the pair of rows that the Lean `euclid` gives. Every row it meets is `Roomy`. -/
@[step]
theorem euclid_rust_spec (a b : alloc.vec.Vec eval.query.hnf.Integer) (column width : Usize)
    {ra rb : List Int} (ha : RowRep a.val ra) (hb : RowRep b.val rb)
    (hla : ra.length = width.val) (hlb : rb.length = width.val) (hc : column.val < width.val)
    (hroom : RowsRoomy (euclidRows width.val column.val ra rb)) :
    eval.query.hnf.euclid a b column width ⦃ r =>
      RowRep r.1.val (euclid width.val column.val ra rb).1 ∧
        RowRep r.2.val (euclid width.val column.val ra rb).2 ⦄ := by
  unfold eval.query.hnf.euclid eval.query.hnf.euclid_loop
  apply loop.spec_decr_nat (measure := euclidMeasure column.val)
    (inv := fun p => ∃ xa xb, RowRep p.1.val xa ∧ RowRep p.2.val xb ∧ xa.length = width.val ∧
      xb.length = width.val ∧ euclid width.val column.val xa xb = euclid width.val column.val ra rb ∧
      RowsRoomy (euclidRows width.val column.val xa xb))
  · rintro ⟨A, B⟩ ⟨xa, xb, hA, hB, hxa, hxb, he, hr⟩
    dsimp only at hA hB ⊢
    unfold eval.query.hnf.euclid_loop.body
    obtain ⟨y, hy, hyv⟩ := rowRep_get hB (i := column.val) (by omega)
    rw [vec_index_ok hy, bind_ok]
    obtain ⟨b1, hb1, hb1v⟩ := spec_imp_exists (is_zero_spec hyv)
    rw [hb1, bind_ok]
    split_ifs with hz
    · rw [spec_ok]
      have h0 := hb1v.mp hz
      rw [← he, euclid_zero h0]
      exact ⟨hA, hB⟩
    · have h0 : entry xb column.val ≠ 0 := fun h => hz (hb1v.mpr h)
      obtain ⟨x, hx, hxv⟩ := rowRep_get hA (i := column.val) (by omega)
      rw [vec_index_ok hx, bind_ok]
      have hra : ∀ z ∈ xa, Roomy z := hr xa euclidRows_head
      have hrb : ∀ z ∈ xb, Roomy z := hr xb euclidRows_second
      have hxr : Roomy (entry xa column.val) := by
        rw [entry_eq (by omega)]; exact hra _ (List.getElem_mem _)
      have hxl := hxv.length_room hxr
      have hl := roomLimbs_lt
      obtain ⟨d, hd, hdq, -⟩ := spec_imp_exists (divide_spec hxv hyv h0 (by omega))
      rw [hd, bind_ok]
      obtain ⟨r, hr', hrv⟩ := spec_imp_exists (minus_multiple_spec (alloc.vec.Vec.deref A)
        d.quotient (alloc.vec.Vec.deref B) width (ra := xa) (rb := xb) (by simpa using hA) hdq
        (by simpa using hB) (by omega) (by omega) hra (roomy_ediv hxr) hrb)
      simp only
      rw [hr', bind_ok, spec_ok]
      refine ⟨⟨xb, _, hB, hrv, hxb, minusMultiple_length _ _ _ _, ?_, ?_⟩, ?_⟩
      · rw [← he, euclid_step h0]
      · intro row hrow
        exact hr row (by rw [euclidRows_step h0]; exact List.mem_cons_of_mem _ hrow)
      · have hm : euclidMeasure column.val (A, B) = (entry xb column.val).natAbs := by
          simp [euclidMeasure, hy, hyv.2.2]
        obtain ⟨y', hy', hyv'⟩ := rowRep_get hrv (i := column.val)
          (by rw [minusMultiple_length]; exact hc)
        have hm' : euclidMeasure column.val (B, r) =
            (entry (minusMultiple width.val xa (entry xa column.val / entry xb column.val) xb)
              column.val).natAbs := by
          simp [euclidMeasure, hy', hyv'.2.2]
        rw [hm, hm']
        exact natAbs_remainder_lt _ _ _ _ h0
  · exact ⟨ra, rb, ha, hb, hla, hlb, rfl, hroom⟩

/-! ## Pivots -/

/-- A pivot of the Rust stands for a pivot of the Lean: the same column, and its row. -/
def PivotRep (p : eval.query.hnf.Pivot) (P : Pivot) : Prop :=
  p.column.val = P.column ∧ RowRep p.row.val P.row

/-- The rows of `euclid` have the length of the rows it starts from. -/
theorem euclid_length {n col : Nat} {a b : List Int} (ha : a.length = n) (hb : b.length = n) :
    (euclid n col a b).1.length = n ∧ (euclid n col a b).2.length = n := by
  obtain ⟨-, -, -, -, h1, h2⟩ := Lemma.Ir.Hnf.euclid_spec n col (fun r => r.length = n)
    (fun a q b _ _ => minusMultiple_length n a q b) _ a b rfl ha hb
  exact ⟨h1, h2⟩

/-- The loop of `reduced_above`. -/
theorem reduced_above_loop_spec (done : Slice eval.query.hnf.Pivot)
    (row : Slice eval.query.hnf.Integer) (column width : Usize) {D : List Pivot} {rr : List Int}
    (hD : List.Forall₂ PivotRep done.val D) (hr : RowRep row.val rr) (hrl : rr.length = width.val)
    (hDl : ∀ P ∈ D, P.row.length = width.val) (hc : column.val < width.val)
    (h0 : entry rr column.val ≠ 0) (hrr : ∀ z ∈ rr, Roomy z)
    (hDr : ∀ P ∈ D, ∀ z ∈ P.row, Roomy z)
    (out : alloc.vec.Vec eval.query.hnf.Pivot) (i : Usize) (hi : i.val ≤ D.length)
    (h : List.Forall₂ PivotRep out.val ((reducedAbove width.val column.val D rr).take i.val)) :
    eval.query.hnf.reduced_above_loop done row column width out i ⦃ r =>
      List.Forall₂ PivotRep r.val (reducedAbove width.val column.val D rr) ⦄ := by
  unfold eval.query.hnf.reduced_above_loop
  have hlen := hD.length_eq
  apply loop.spec_decr_nat
    (measure := fun p : alloc.vec.Vec eval.query.hnf.Pivot × Usize => D.length - p.2.val)
    (inv := fun p => p.2.val ≤ D.length ∧
      List.Forall₂ PivotRep p.1.val ((reducedAbove width.val column.val D rr).take p.2.val))
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho ⊢
    unfold eval.query.hnf.reduced_above_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : j.val < D.length := by
        have : j.val < done.val.length := by scalar_tac
        omega
      have hP : PivotRep (done.val[j.val]'(by omega)) D[j.val] :=
        (List.forall₂_iff_get.mp hD).2 j.val (by omega) hlt'
      rw [slice_index_ok (x := done.val[j.val]'(by omega)) (List.getElem?_eq_getElem _), bind_ok]
      set p := done.val[j.val]'(by omega)
      set P := D[j.val]
      have hPm : P ∈ D := List.getElem_mem _
      have hPl := hDl P hPm
      have hPr := hDr P hPm
      obtain ⟨hpc, hpr⟩ := hP
      obtain ⟨x, hx, hxv⟩ := rowRep_get hpr (i := column.val) (by omega)
      rw [vec_index_ok hx, bind_ok]
      obtain ⟨y, hy, hyv⟩ := rowRep_get hr (i := column.val) (by omega)
      rw [slice_index_ok hy, bind_ok]
      have hxr : Roomy (entry P.row column.val) := by
        rw [entry_eq (by omega)]; exact hPr _ (List.getElem_mem _)
      have hxl := hxv.length_room hxr
      have hl := roomLimbs_lt
      obtain ⟨d, hd, hdq, -⟩ := spec_imp_exists (divide_spec hxv hyv h0 (by omega))
      rw [hd, bind_ok]
      obtain ⟨v, hv, hvv⟩ := spec_imp_exists (minus_multiple_spec (alloc.vec.Vec.deref p.row)
        d.quotient row width (ra := P.row) (rb := rr) (by simpa using hpr) hdq hr (by omega)
        (by omega) hPr (roomy_ediv hxr) hrr)
      rw [hv, bind_ok]
      have hol : o.val.length < Usize.max := by
        have := done.property
        have := ho.length_eq
        simp only [List.length_take, reducedAbove, List.length_map] at this
        scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := push_ok o { p with row := v } hol
      rw [ho1, bind_ok]
      obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
      rw [hj1, bind_ok, spec_ok]
      have hj1' : j1.val = j.val + 1 := by simpa using hj1v
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      rw [ho1v, hj1', List.take_add_one, List.getElem?_eq_getElem (by simp [reducedAbove]; omega)]
      refine List.rel_append ho (List.Forall₂.cons ⟨?_, ?_⟩ List.Forall₂.nil)
      · simp [reducedAbove, P, hpc]
      · simpa [reducedAbove, P] using hvv
    · rw [spec_ok]
      have hj' : j.val = D.length := by
        have : done.val.length ≤ j.val := by scalar_tac
        omega
      rw [hj'] at ho
      have hlr : (reducedAbove width.val column.val D rr).length = D.length := by
        simp [reducedAbove]
      rw [← hlr, List.take_length] at ho
      exact ho
  · exact ⟨hi, h⟩

@[step]
theorem reduced_above_spec (done : Slice eval.query.hnf.Pivot)
    (row : Slice eval.query.hnf.Integer) (column width : Usize) {D : List Pivot} {rr : List Int}
    (hD : List.Forall₂ PivotRep done.val D) (hr : RowRep row.val rr) (hrl : rr.length = width.val)
    (hDl : ∀ P ∈ D, P.row.length = width.val) (hc : column.val < width.val)
    (h0 : entry rr column.val ≠ 0) (hrr : ∀ z ∈ rr, Roomy z)
    (hDr : ∀ P ∈ D, ∀ z ∈ P.row, Roomy z) :
    eval.query.hnf.reduced_above done row column width ⦃ r =>
      List.Forall₂ PivotRep r.val (reducedAbove width.val column.val D rr) ⦄ :=
  reduced_above_loop_spec done row column width hD hr hrl hDl hc h0 hrr hDr _ _ (by simp)
    (by simp [alloc.vec.Vec.new])

/-! ## The gathering loop of a column -/

/-- Rows of the Rust stand for rows of the Lean. -/
def RowsRep (vs : List (alloc.vec.Vec eval.query.hnf.Integer)) (R : List (List Int)) : Prop :=
  List.Forall₂ (fun v r => RowRep v.val r) vs R

theorem gather_drop {n col : Nat} {R : List (List Int)} {j : Nat} (hj : j < R.length)
    (acc : List Int) (others : List (List Int)) :
    gather n col acc others (R.drop j) =
      gather n col (euclid n col acc R[j]).1 (others ++ [(euclid n col acc R[j]).2])
        (R.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj]
  rfl

theorem gatherRows_drop {n col : Nat} {R : List (List Int)} {j : Nat} (hj : j < R.length)
    (acc : List Int) :
    gatherRows n col acc (R.drop j) =
      euclidRows n col acc R[j] ++ gatherRows n col (euclid n col acc R[j]).1 (R.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj]
  rfl

/-- The gathering loop of `hnf` at a column (`hnf_loop1_loop0`): the Lean `gather`. -/
theorem gather_loop_spec (width : Usize) (rest : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer))
    (column : Usize) {R : List (List Int)} (hR : RowsRep rest.val R)
    (hRl : ∀ r ∈ R, r.length = width.val) (hc : column.val < width.val)
    (acc : alloc.vec.Vec eval.query.hnf.Integer)
    (others : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer)) (j : Usize)
    {xa : List Int} {xo : List (List Int)} (hj : j.val ≤ R.length) (hA : RowRep acc.val xa)
    (hO : RowsRep others.val xo) (hxa : xa.length = width.val)
    (hxo : ∀ r ∈ xo, r.length = width.val)
    (hroom : RowsRoomy (gatherRows width.val column.val xa (R.drop j.val)))
    (hoth : others.val.length + R.length ≤ Usize.max) :
    eval.query.hnf.hnf_loop1_loop0 width rest column acc others j ⦃ r =>
      RowRep r.1.val (gather width.val column.val xa xo (R.drop j.val)).1 ∧
      RowsRep r.2.val (gather width.val column.val xa xo (R.drop j.val)).2 ∧
      (gather width.val column.val xa xo (R.drop j.val)).1.length = width.val ∧
      ∀ r ∈ (gather width.val column.val xa xo (R.drop j.val)).2, r.length = width.val ⦄ := by
  unfold eval.query.hnf.hnf_loop1_loop0
  have hlen := hR.length_eq
  set G := gather width.val column.val xa xo (R.drop j.val)
  apply loop.spec_decr_nat
    (measure := fun p : alloc.vec.Vec eval.query.hnf.Integer ×
      alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer) × Usize => R.length - p.2.2.val)
    (inv := fun p => p.2.2.val ≤ R.length ∧ j.val ≤ p.2.2.val ∧
      p.2.1.val.length + j.val = others.val.length + p.2.2.val ∧
      ∃ ya yo, RowRep p.1.val ya ∧ RowsRep p.2.1.val yo ∧
      ya.length = width.val ∧ (∀ r ∈ yo, r.length = width.val) ∧
      gather width.val column.val ya yo (R.drop p.2.2.val) = G ∧
      RowsRoomy (gatherRows width.val column.val ya (R.drop p.2.2.val)))
  · rintro ⟨A, O, k⟩ ⟨hk, hjk, hOl, ya, yo, hA', hO', hya, hyo, hG, hr⟩
    dsimp only at hk hjk hOl hA' hO' hG hr ⊢
    unfold eval.query.hnf.hnf_loop1_loop0.body
    dsimp only
    split_ifs with hlt
    · have hlt' : k.val < R.length := by
        have : k.val < rest.val.length := by scalar_tac
        omega
      have hv : RowRep (rest.val[k.val]'(by omega)).val R[k.val] :=
        (List.forall₂_iff_get.mp hR).2 k.val (by omega) hlt'
      rw [vec_index_ok (x := rest.val[k.val]'(by omega)) (List.getElem?_eq_getElem _), bind_ok,
        row_clone_eq, bind_ok]
      have hRk := hRl _ (List.getElem_mem hlt')
      rw [gatherRows_drop hlt'] at hr
      step with euclid_rust_spec A (rest.val[k.val]'(by omega)) column width hA' hv hya hRk hc
        (fun r hr' => hr r (List.mem_append_left _ hr')) as ⟨e1, e2, he1, he2⟩
      have hel := euclid_length (col := column.val) hya hRk
      have hol : O.val.length < Usize.max := by omega
      obtain ⟨o1, ho1, ho1v⟩ := push_ok O e2 hol
      rw [ho1, bind_ok]
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      rw [hk1, bind_ok, spec_ok]
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      refine ⟨?_, ?_, ?_, ⟨_, yo ++ [(euclid width.val column.val ya R[k.val]).2], he1, ?_,
        hel.1, ?_, ?_, ?_⟩, ?_⟩
      · show k1.val ≤ R.length
        omega
      · show j.val ≤ k1.val
        omega
      · show o1.val.length + j.val = others.val.length + k1.val
        rw [ho1v, List.length_append, List.length_singleton]
        omega
      · rw [ho1v]
        exact List.rel_append hO' (List.Forall₂.cons he2 List.Forall₂.nil)
      · intro r hr'
        rcases List.mem_append.mp hr' with h | h
        · exact hyo r h
        · rw [List.mem_singleton.mp h]; exact hel.2
      · rw [hk1', ← hG, gather_drop hlt']
      · rw [hk1']
        exact fun r hr' => hr r (List.mem_append_right _ hr')
      · show R.length - k1.val < R.length - k.val
        omega
    · rw [spec_ok]
      have hk' : k.val = R.length := by
        have : rest.val.length ≤ k.val := by scalar_tac
        omega
      rw [hk', List.drop_length] at hG
      rw [← hG]
      exact ⟨hA', hO', hya, hyo⟩
  · exact ⟨hj, le_rfl, rfl, xa, xo, hA, hO, hxa, hxo, rfl, hroom⟩

/-! ## The column loop -/

theorem column_zero {n col : Nat} {done : List Pivot} {rest : List (List Int)}
    (h : entry (gather n col (zeros n) [] rest).1 col = 0) :
    column n col done rest = (done, (gather n col (zeros n) [] rest).2) := by
  simp only [column, h, ↓reduceIte]

theorem column_pivot {n col : Nat} {done : List Pivot} {rest : List (List Int)}
    (h : entry (gather n col (zeros n) [] rest).1 col ≠ 0) :
    column n col done rest =
      (reducedAbove n col done (pivotRow n col (gather n col (zeros n) [] rest).1) ++
        [{ column := col, row := pivotRow n col (gather n col (zeros n) [] rest).1 }],
        (gather n col (zeros n) [] rest).2) := by
  simp only [column, h, ↓reduceIte, pivotRow]

theorem columnsRows_succ {n col : Nat} {done : List Pivot} {rest : List (List Int)}
    (h : col < n) :
    columnsRows n col done rest = columnRows n col done rest ++
      columnsRows n (col + 1) (column n col done rest).1 (column n col done rest).2 := by
  rw [columnsRows, ite_eq_left h]

/-- The gather of rows of length `n` gives rows of length `n`. -/
theorem gather_length (n col : Nat) : ∀ (ys : List (List Int)) (acc : List Int)
    (others : List (List Int)), acc.length = n → (∀ r ∈ others, r.length = n) →
      (∀ r ∈ ys, r.length = n) →
      (gather n col acc others ys).1.length = n ∧ ∀ r ∈ (gather n col acc others ys).2, r.length = n
  | [], acc, others, ha, ho, _ => ⟨ha, ho⟩
  | y :: ys, acc, others, ha, ho, hy => by
    have he := euclid_length (col := col) ha (hy y (by simp))
    refine gather_length n col ys _ _ he.1 ?_ (fun r hr => hy r (by simp [hr]))
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact ho r h
    · rw [List.mem_singleton.mp h]; exact he.2

/-- The column loop of `hnf` (`hnf_loop1`): the Lean `columns`, with rows of the width. -/
theorem columns_loop_spec (width : Usize)
    (rest : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer))
    (done : alloc.vec.Vec eval.query.hnf.Pivot) (start : Usize) {R : List (List Int)}
    {D : List Pivot} (hc : start.val ≤ width.val) (hR : RowsRep rest.val R)
    (hD : List.Forall₂ PivotRep done.val D) (hRl : ∀ r ∈ R, r.length = width.val)
    (hDl : ∀ P ∈ D, P.row.length = width.val) (hDc : D.length ≤ start.val)
    (hroom : RowsRoomy (columnsRows width.val start.val D R)) :
    eval.query.hnf.hnf_loop1 width rest done start ⦃ r =>
      List.Forall₂ PivotRep r.val (columns width.val start.val D R) ∧
        ∀ P ∈ columns width.val start.val D R, P.row.length = width.val ⦄ := by
  unfold eval.query.hnf.hnf_loop1
  set H := columns width.val start.val D R
  apply loop.spec_decr_nat
    (measure := fun p : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer) ×
      alloc.vec.Vec eval.query.hnf.Pivot × Usize => width.val - p.2.2.val)
    (inv := fun p => p.2.2.val ≤ width.val ∧ ∃ R' D', RowsRep p.1.val R' ∧
      List.Forall₂ PivotRep p.2.1.val D' ∧ (∀ r ∈ R', r.length = width.val) ∧
      (∀ P ∈ D', P.row.length = width.val) ∧ D'.length ≤ p.2.2.val ∧
      columns width.val p.2.2.val D' R' = H ∧ RowsRoomy (columnsRows width.val p.2.2.val D' R'))
  · rintro ⟨RR, DD, c⟩ ⟨hcw, R', D', hR', hD', hRl', hDl', hDc', hH, hr⟩
    dsimp only at hcw hR' hD' hDc' hH hr ⊢
    unfold eval.query.hnf.hnf_loop1.body
    split_ifs with hlt
    · have hlt' : c.val < width.val := hlt
      rw [columnsRows_succ hlt'] at hr
      have hcr : RowsRoomy (columnRows width.val c.val D' R') :=
        fun r h => hr r (List.mem_append_left _ h)
      set g := gather width.val c.val (zeros width.val) [] R' with hg
      have hgl := gather_length width.val c.val R' (zeros width.val) [] (zeros_length _)
        (by simp) hRl'
      step with zeros_spec width as ⟨acc, hacc⟩
      have h00 : (0#usize : Usize).val = 0 := by simp
      have hRRl : RR.val.length ≤ Usize.max := RR.property
      step with gather_loop_spec width RR c hR' hRl' hlt' acc
        (alloc.vec.Vec.with_capacity (alloc.vec.Vec eval.query.hnf.Integer) RR.len) 0#usize (xa := zeros width.val)
        (xo := []) (by simp) hacc (by simp [RowsRep, alloc.vec.Vec.with_capacity]) (zeros_length _)
        (by simp) (by
          rw [h00, List.drop_zero]
          exact fun r h => hcr r (List.mem_append_left _ h))
        (by simp [alloc.vec.Vec.with_capacity]; rw [← hR'.length_eq]; exact hRRl)
        as ⟨acc1, others, ha1, ho1, _, _⟩
      rw [List.drop_zero] at ha1 ho1
      obtain ⟨y, hy, hyv⟩ := rowRep_get ha1 (i := c.val) (by rw [hgl.1]; exact hlt')
      rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hy, bind_ok]
      obtain ⟨b, hb, hbv⟩ := spec_imp_exists (is_zero_spec hyv)
      rw [hb, bind_ok]
      have hcsucc : columns width.val (c.val + 1) (column width.val c.val D' R').1
          (column width.val c.val D' R').2 = H := by
        rw [← hH, columns_succ _ _ _ _ hlt']
      by_cases hbz : b = true
      · have hz := hbv.mp hbz
        simp only [hbz, ↓reduceIte, bind_ok]
        obtain ⟨c1, hc1, hc1v⟩ := usize_add_ok (x := c) (y := 1#usize) (by simp; scalar_tac)
        rw [hc1, bind_ok, spec_ok]
        have hc1' : c1.val = c.val + 1 := by simpa using hc1v
        have hcol := column_zero (done := D') hz
        refine ⟨?_, ⟨g.2, D', ho1, hD', hgl.2, hDl', ?_, ?_, ?_⟩, ?_⟩
        · show c1.val ≤ width.val
          omega
        · show D'.length ≤ c1.val
          omega
        · show columns width.val c1.val D' g.2 = H
          rw [hc1', ← hcsucc, hcol]
        · show RowsRoomy (columnsRows width.val c1.val D' g.2)
          rw [hc1']
          have := fun r h => hr r (List.mem_append_right _ h)
          rwa [hcol] at this
        · show width.val - c1.val < width.val - c.val
          omega
      · have hnz : entry g.1 c.val ≠ 0 := fun h => hbz (hbv.mpr h)
        simp only [hbz, Bool.false_eq_true, ↓reduceIte]
        have hcol := column_pivot (done := D') hnz
        have hpr : pivotRow width.val c.val g.1 ∈ columnRows width.val c.val D' R' := by
          simp only [columnRows, ← hg, hnz, ↓reduceIte]
          exact List.mem_append_right _ (List.mem_cons_self ..)
        have hDr : ∀ P ∈ D', ∀ z ∈ P.row, Roomy z := by
          intro P hP
          apply hcr
          simp only [columnRows, ← hg, hnz, ↓reduceIte]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hP))
        obtain ⟨b1, hb1, hb1v⟩ := spec_imp_exists (is_negative_spec hyv)
        rw [hb1, bind_ok]
        obtain ⟨row, hrow, hrowv⟩ : ∃ row : alloc.vec.Vec eval.query.hnf.Integer,
            (if b1 = true then eval.query.hnf.negated (alloc.vec.Vec.deref acc1) width
              else ok acc1) = ok row ∧ RowRep row.val (pivotRow width.val c.val g.1) := by
          by_cases hb1z : b1 = true
          · have hneg := hb1v.mp hb1z
            simp only [hb1z, ↓reduceIte]
            obtain ⟨row, hrow, hrowv⟩ := spec_imp_exists (negated_spec (alloc.vec.Vec.deref acc1)
              width (ra := g.1) (by simpa using ha1) (by rw [hgl.1]))
            refine ⟨row, hrow, ?_⟩
            rw [pivotRow, ite_eq_left_of_eq_true _ _ (eq_true hneg)]
            exact hrowv
          · have hneg : ¬ entry g.1 c.val < 0 := fun h => hb1z (hb1v.mpr h)
            simp only [hb1z, Bool.false_eq_true, ↓reduceIte]
            refine ⟨acc1, rfl, ?_⟩
            rw [pivotRow, ite_eq_right_of_eq_false _ _ (eq_false hneg)]
            exact ha1
        rw [hrow, bind_ok]
        have hprl : (pivotRow width.val c.val g.1).length = width.val := by
          unfold pivotRow; split
          · exact negated_length _ _
          · exact hgl.1
        have hpr0 : entry (pivotRow width.val c.val g.1) c.val ≠ 0 := by
          unfold pivotRow; split
          · rw [Lemma.Ir.Hnf.negated, entry_map_range]
            simp [hlt', hnz]
          · exact hnz
        obtain ⟨d3, hd3, hd3v⟩ := spec_imp_exists (reduced_above_spec (alloc.vec.Vec.deref DD)
          (alloc.vec.Vec.deref row) c width (D := D') (by simpa using hD') (by simpa using hrowv)
          hprl hDl' hlt' hpr0 (hcr _ hpr) hDr)
        rw [hd3, bind_ok]
        have hd3l : d3.val.length < Usize.max := by
          have := hd3v.length_eq
          simp only [reducedAbove, List.length_map] at this
          have : (2 : Nat) ^ 32 - 1 ≤ Usize.max := by scalar_tac
          have : width.val ≤ Usize.max := by scalar_tac
          omega
        obtain ⟨d4, hd4, hd4v⟩ := push_ok d3 ({ column := c, row := row } : eval.query.hnf.Pivot) hd3l
        rw [hd4, bind_ok]
        obtain ⟨c1, hc1, hc1v⟩ := usize_add_ok (x := c) (y := 1#usize) (by simp; scalar_tac)
        rw [hc1, bind_ok, spec_ok]
        have hc1' : c1.val = c.val + 1 := by simpa using hc1v
        refine ⟨?_, ⟨g.2, reducedAbove width.val c.val D' (pivotRow width.val c.val g.1) ++
          [{ column := c.val, row := pivotRow width.val c.val g.1 }], ho1, ?_, hgl.2, ?_, ?_, ?_,
          ?_⟩, ?_⟩
        · show c1.val ≤ width.val
          omega
        · rw [hd4v]
          exact List.rel_append hd3v (List.Forall₂.cons ⟨rfl, hrowv⟩ List.Forall₂.nil)
        · intro P hP
          rcases List.mem_append.mp hP with h | h
          · simp only [reducedAbove, List.mem_map] at h
            obtain ⟨Q, -, rfl⟩ := h
            exact minusMultiple_length _ _ _ _
          · rw [List.mem_singleton.mp h]; exact hprl
        · simp only [reducedAbove, List.length_append, List.length_map, List.length_singleton]
          show D'.length + 1 ≤ c1.val
          omega
        · show columns width.val c1.val _ g.2 = H
          rw [hc1', ← hcsucc, hcol]
        · show RowsRoomy (columnsRows width.val c1.val _ g.2)
          rw [hc1']
          have := fun r h => hr r (List.mem_append_right _ h)
          rwa [hcol] at this
        · show width.val - c1.val < width.val - c.val
          omega
    · rw [spec_ok]
      have hcw' : c.val = width.val := by scalar_tac
      rw [hcw', columns_stop _ _ _ _ (Nat.lt_irrefl _)] at hH
      rw [← hH]
      exact ⟨hD', hDl'⟩
  · exact ⟨hc, R, D, hR, hD, hRl, hDl, hDc, rfl, hroom⟩

/-- A pivot is cloned as itself. -/
theorem pivot_clone_eq (p : eval.query.hnf.Pivot) :
    eval.query.hnf.Pivot.Insts.CoreCloneClone.clone p = ok p := by
  simp [eval.query.hnf.Pivot.Insts.CoreCloneClone.clone, row_clone_eq, lift,
    core.clone.impls.CloneUsize.clone]

end Lemma.Link.QueryHnf
