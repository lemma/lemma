module
public import Proofs.Hnf
public import Specification.Ir.Address
public import Proofs.Math.NaturalsMachine
public import Proofs.Math.ApproximateNaturals
public import Proofs.Heap.Slots
public import Proofs.Machine.PlaceRoom
public import Proofs.CommonRust
public import Proofs.Steps.GivenPathReadAtBase

/-! The integers and the loops of rows of `engine/src/core/eval/query/hnf.rs` (proof
plan 2.2). An `Integer` (a sign and a `Natural`, zero not negative) stands for an `Int` (`IntRep`),
and `signed`, `zero`, `from_i128`, `is_zero`, `is_negative`, `same`, `negate`, `opposite`, `add`,
`subtract`, `multiply` and `divide` (Euclidean, `Int.ediv` and `Int.emod`) refine the operations of
`Int`. `add`, `multiply` and `divide` first ask `storage::room` for the limbs of both magnitudes
(`operands_room`), so they give the value of `Int` or stop for the indices (`IndexOr`). A row of
`Integer`s stands for a row of `Int`s (`RowRep`), and the loops `zeros`, `copied`, `negated`,
`minus_multiple`, `euclid`, `reduced_above`, `gather` and the column loop of `hnf` refine `zeros`,
`copied`, `negated`, `minusMultiple`, `euclid`, `reducedAbove`, `gather` and `columns` of
`Specification/Ir/Hnf.lean`, or stop for the indices.
`RustHnfMember.lean` goes on with `hnf`, `reduces` and `member`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryHnf

open plan.occurrences.Direct.Insts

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

theorem IntRep.unique {a : eval.query.hnf.Integer} {z w : Int} (hz : IntRep a z)
    (hw : IntRep a w) : z = w := hz.2.2.symm.trans hw.2.2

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

theorem integer_clone_eq (a : eval.query.hnf.Integer) :
    eval.query.hnf.Integer.Insts.CoreCloneClone.clone a = ok a := by
  simp [eval.query.hnf.Integer.Insts.CoreCloneClone.clone, natural_clone_eq, lift,
    core.clone.impls.CloneBool.clone]

theorem try_negate_spec {a : eval.query.hnf.Integer} {z : Int} (ha : IntRep a z) :
    eval.query.hnf.try_negate (Lemma_irPlanPremisesTableBuffer _) () a ⦃ r =>
      ∃ n, r.1 = .Ok n ∧ IntRep n (-z) ∧ n.magnitude = a.magnitude ⦄ := by
  have copied := LimbCall.direct (copy_checked a.magnitude)
  simp only [eval.query.hnf.try_negate,copied,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨hwf, hnz, rfl⟩ := ha
  step with signed_spec (¬ a.negative) hwf as ⟨r, hr, hm⟩
  refine ⟨r,rfl,?_,hm⟩
  have he : -ival a = signedVal (decide ¬ a.negative = true) (Natural.value a.magnitude) := by
    unfold ival signedVal
    cases a.negative <;> simp
  rw [he]
  exact hr


@[step]
theorem negate_spec {a : eval.query.hnf.Integer} {z : Int} (ha : IntRep a z) :
    eval.query.hnf.negate a ⦃ r => IntRep r (-z) ∧ r.magnitude = a.magnitude ⦄ := by
  obtain ⟨⟨res,⟨⟩⟩,call,n,eq,post⟩ := spec_imp_exists (try_negate_spec ha)
  dsimp only at eq
  subst res
  simpa only [eval.query.hnf.negate,call,uncurry,bind_ok,spec_ok] using post

/-! ## Results that stop for the indices -/

/-- A result of the Rust that holds a value of which `P` holds, or stops for the indices. -/
def IndexOr {α : Type} (P : α → Prop) : core.result.Result α eval.storage.Stop → Prop
  | .Ok x => P x
  | .Err s => s = .Index

theorem eighth_lt : heapRoom < Usize.max := by
  have : 8 ≤ Usize.max := by scalar_tac
  omega

/-- `operands_room`: the magnitudes of both integers have room, or it stops for the indices. -/
theorem operands_room_spec (a b : eval.query.hnf.Integer) :
    eval.query.hnf.operands_room a b ⦃ r => IndexOr (fun _ =>
      a.magnitude.limbs.val.length ≤ heapRoom ∧
        b.magnitude.limbs.val.length ≤ heapRoom) r ⦄ := by
  unfold eval.query.hnf.operands_room
  simp only [math.naturals.limb_count, bind_ok]
  refine spec_bind (Machine.room_spec _) ?_
  rintro (u | s) hro
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine spec_mono (Machine.room_spec _) ?_
    rintro (u2 | s2) hro2
    · rw [alloc.vec.Vec.len_val] at hro hro2
      exact ⟨hro, hro2⟩
    · exact hro2.1
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    exact hro.1

/-! ## Sums, products and quotients -/

/-- The arithmetic itself can report an index stop only at the two input checks. -/
def OperandOr {α : Type} (a b : eval.query.hnf.Integer) (P : α → Prop) :
    core.result.Result α eval.storage.Stop → Prop
  | .Ok x => P x
  | .Err s => s = .Index ∧ eval.query.hnf.operands_room a b = ok (.Err s)

theorem OperandOr.index {α : Type} {a b : eval.query.hnf.Integer} {P : α → Prop}
    {r : core.result.Result α eval.storage.Stop} (h : OperandOr a b P r) : IndexOr P r := by
  cases r with
  | Ok _ => exact h
  | Err _ => exact h.1

theorem try_add_operands {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z) (hb : IntRep b w) :
    eval.query.hnf.try_add (Lemma_irPlanPremisesTableBuffer _) () a b ⦃ r => OperandOr a b (fun x => IntRep x (z + w)) r.1 ⦄ := by
  unfold eval.query.hnf.try_add
  obtain ⟨r,room,hro⟩ := spec_imp_exists (operands_room_spec a b)
  rw [room,bind_ok]
  rcases r with u | s
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have he8 := eighth_lt
    have hla : a.magnitude.limbs.val.length < Usize.max := by have := hro.1; omega
    have hlb : b.magnitude.limbs.val.length < Usize.max := by have := hro.2; omega
    obtain ⟨hwa, hna, rfl⟩ := ha
    obtain ⟨hwb, hnb, rfl⟩ := hb
    split_ifs with h
    · obtain ⟨n,hn,hnv,_,checked⟩ := add_checked a.magnitude b.magnitude hla hlb
      have invoked := checked.direct
      simp only [invoked,uncurry,bind_ok]
      step with signed_spec a.negative hn as ⟨r, hr, _⟩
      have he : ival a + ival b = signedVal a.negative (Natural.value n) := by
        unfold ival signedVal
        rw [hnv, ← h]
        cases a.negative <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
      show IntRep r _
      rw [he]
      exact hr
    · step with compare_natural_spec hwa hwb as ⟨o, ho⟩
      cases o with
      | Less =>
        have ho : Natural.value a.magnitude < Natural.value b.magnitude := ho
        obtain ⟨n,hn,hnv,_,checked⟩ := subtract_checked hwa ho.le
        have invoked := checked.direct
        simp only [invoked,uncurry,bind_ok]
        step with signed_spec b.negative hn as ⟨r, hr, _⟩
        have he : ival a + ival b = signedVal b.negative (Natural.value n) := by
          unfold ival signedVal
          rw [hnv]
          cases hx : a.negative <;> cases hy : b.negative <;> simp_all <;> omega
        show IntRep r _
        rw [he]
        exact hr
      | Equal =>
        have ho : Natural.value a.magnitude = Natural.value b.magnitude := ho
        step with zero_spec as ⟨r, hr⟩
        have he : ival a + ival b = 0 := by
          unfold ival signedVal
          cases hx : a.negative <;> cases hy : b.negative <;> simp_all
        show IntRep r _
        rw [he]
        exact hr
      | Greater =>
        have ho : Natural.value b.magnitude < Natural.value a.magnitude := ho
        obtain ⟨n,hn,hnv,_,checked⟩ := subtract_checked hwb ho.le
        have invoked := checked.direct
        simp only [invoked,uncurry,bind_ok]
        step with signed_spec a.negative hn as ⟨r, hr, _⟩
        have he : ival a + ival b = signedVal a.negative (Natural.value n) := by
          unfold ival signedVal
          rw [hnv]
          cases hx : a.negative <;> cases hy : b.negative <;> simp_all <;> omega
        show IntRep r _
        rw [he]
        exact hr
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    exact ⟨hro,room⟩

theorem try_add_spec {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z) (hb : IntRep b w) :
    eval.query.hnf.try_add (Lemma_irPlanPremisesTableBuffer _) () a b ⦃ r => IndexOr (fun x => IntRep x (z + w)) r.1 ⦄ := by
  refine spec_mono (try_add_operands ha hb) ?_
  exact fun _ h => OperandOr.index h

theorem add_spec {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z) (hb : IntRep b w) :
    eval.query.hnf.add a b ⦃ r => IndexOr (fun x => IntRep x (z + w)) r ⦄ := by
  obtain ⟨⟨r,⟨⟩⟩,call,post⟩ := spec_imp_exists (try_add_spec ha hb)
  simpa only [eval.query.hnf.add,call,uncurry,bind_ok,spec_ok] using post

theorem try_subtract_spec {a b : eval.query.hnf.Integer} {z w : Int}
    (ha : IntRep a z) (hb : IntRep b w) :
    eval.query.hnf.try_subtract (Lemma_irPlanPremisesTableBuffer _) () a b ⦃ r =>
      IndexOr (fun x => IntRep x (z - w)) r.1 ⦄ := by
  obtain ⟨⟨res,⟨⟩⟩,call,n,eq,hn,-⟩ := spec_imp_exists (try_negate_spec hb)
  dsimp only at eq
  subst res
  simp only [eval.query.hnf.try_subtract,call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rw [sub_eq_add_neg]
  exact try_add_spec ha hn

theorem subtract_spec {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z)
    (hb : IntRep b w) :
    eval.query.hnf.subtract a b ⦃ r => IndexOr (fun x => IntRep x (z - w)) r ⦄ := by
  obtain ⟨⟨r,⟨⟩⟩,call,post⟩ := spec_imp_exists (try_subtract_spec ha hb)
  simpa only [eval.query.hnf.subtract,call,uncurry,bind_ok,spec_ok] using post

theorem try_multiply_operands {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z)
    (hb : IntRep b w) :
    eval.query.hnf.try_multiply (Lemma_irPlanPremisesTableBuffer _) () a b ⦃ r => OperandOr a b (fun x => IntRep x (z * w)) r.1 ⦄ := by
  unfold eval.query.hnf.try_multiply
  obtain ⟨r,room,hro⟩ := spec_imp_exists (operands_room_spec a b)
  rw [room,bind_ok]
  rcases r with u | s
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have h : a.magnitude.limbs.val.length + b.magnitude.limbs.val.length ≤ Usize.max := by
      have := hro.1; have := hro.2; omega
    obtain ⟨hwa, hna, rfl⟩ := ha
    obtain ⟨hwb, hnb, rfl⟩ := hb
    step with opposite_spec as ⟨s, hs⟩
    obtain ⟨n,hn,hnv,_,checked⟩ := multiply_checked a.magnitude b.magnitude h
    have invoked := checked.direct
    simp only [invoked,uncurry,bind_ok]
    step with signed_spec s hn as ⟨r, hr, _⟩
    have he : ival a * ival b = signedVal s (Natural.value n) := by
      unfold ival signedVal
      rw [hnv, hs]
      cases a.negative <;> cases b.negative <;> simp
    show IntRep r _
    rw [he]
    exact hr
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    exact ⟨hro,room⟩


theorem try_multiply_spec {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z)
    (hb : IntRep b w) :
    eval.query.hnf.try_multiply (Lemma_irPlanPremisesTableBuffer _) () a b ⦃ r => IndexOr (fun x => IntRep x (z * w)) r.1 ⦄ := by
  refine spec_mono (try_multiply_operands ha hb) ?_
  exact fun _ h => OperandOr.index h

theorem multiply_spec {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z)
    (hb : IntRep b w) :
    eval.query.hnf.multiply a b ⦃ r => IndexOr (fun x => IntRep x (z * w)) r ⦄ := by
  obtain ⟨⟨r,⟨⟩⟩,call,post⟩ := spec_imp_exists (try_multiply_spec ha hb)
  simpa only [eval.query.hnf.multiply,call,uncurry,bind_ok,spec_ok] using post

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


theorem try_divide_operands {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z)
    (hb : IntRep b w) (hw0 : w ≠ 0) :
    eval.query.hnf.try_divide (Lemma_irPlanPremisesTableBuffer _) () a b ⦃ r => OperandOr a b (fun d =>
      IntRep d.quotient (z / w) ∧ IntRep d.remainder (z % w)) r.1 ⦄ := by
  unfold eval.query.hnf.try_divide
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
  obtain ⟨r,room,hro⟩ := spec_imp_exists (operands_room_spec a b)
  rw [room,bind_ok]
  rcases r with u | s
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    exact ⟨hro,room⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hla : a.magnitude.limbs.val.length + 1 < Usize.max := by
    have := hro.1; have : 16 ≤ Usize.max := by scalar_tac
    omega
  obtain ⟨dv,events,hq,hr,hqv,hrv,_,checked⟩ := divide_checked hwfa hwfb hk hla
  have invoked := checked.direct
  simp only [invoked,uncurry,bind_ok]
  split_ifs with hneg
  · step with Lemma.Proofs.is_zero_spec hr as ⟨b2, hb2⟩
    split_ifs with hb2'
    · have hR : Natural.value a.magnitude % Natural.value b.magnitude = 0 := by
        rw [← hrv]; exact hb2.mp hb2'
      step with opposite_spec as ⟨s, hs⟩
      step with signed_spec s hq as ⟨i, hi, _⟩
      step with signed_spec false hr as ⟨i1, hi1, _⟩
      show _ ∧ _
      rw [hed.1, hed.2, ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hR)),
        ite_eq_left_of_eq_true _ _ (eq_true (Or.inr hR))]
      refine ⟨by rw [hs] at hi; rw [← hqv]; exact hi, ?_⟩
      convert hi1 using 1
      rw [hrv]
      simp [signedVal]
    · have hR : Natural.value a.magnitude % Natural.value b.magnitude ≠ 0 := by
        rw [← hrv]; exact fun h => hb2' (hb2.mpr h)
      obtain ⟨one,hone,hvalue,checked⟩ := small_checked 1#u32
      have honev : Natural.value one = 1 := by simpa using hvalue
      have invoked := checked.direct
      simp only [invoked,uncurry,bind_ok]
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
      obtain ⟨q1,hq1,hq1v,_,checked⟩ := add_checked dv.quotient one hql hol
      have invoked := checked.direct
      simp only [invoked,uncurry,bind_ok]
      have hle : Natural.value dv.remainder ≤ Natural.value b.magnitude := by
        rw [hrv]; exact (Nat.mod_lt _ hk).le
      obtain ⟨n1,hn1,hn1v,_,checked⟩ := subtract_checked hr hle
      have invoked := checked.direct
      simp only [invoked,uncurry,bind_ok]
      step with signed_spec (¬ b.negative) hq1 as ⟨i, hi, _⟩
      step with signed_spec false hn1 as ⟨i1, hi1, _⟩
      have hc : ¬ (a.negative = false ∨
          Natural.value a.magnitude % Natural.value b.magnitude = 0) := by
        simp [hneg, hR]
      show _ ∧ _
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
    show _ ∧ _
    rw [hed.1, hed.2, ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hneg')),
      ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hneg'))]
    refine ⟨by rw [hs] at hi; rw [← hqv]; exact hi, ?_⟩
    convert hi1 using 1
    rw [hrv]
    simp [signedVal]


theorem try_divide_spec {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z)
    (hb : IntRep b w) (hw0 : w ≠ 0) :
    eval.query.hnf.try_divide (Lemma_irPlanPremisesTableBuffer _) () a b ⦃ r => IndexOr (fun d =>
      IntRep d.quotient (z / w) ∧ IntRep d.remainder (z % w)) r.1 ⦄ := by
  refine spec_mono (try_divide_operands ha hb hw0) ?_
  exact fun _ h => OperandOr.index h

theorem divide_spec {a b : eval.query.hnf.Integer} {z w : Int} (ha : IntRep a z)
    (hb : IntRep b w) (hw0 : w ≠ 0) :
    eval.query.hnf.divide a b ⦃ r => IndexOr (fun d =>
      IntRep d.quotient (z / w) ∧ IntRep d.remainder (z % w)) r ⦄ := by
  obtain ⟨⟨r,⟨⟩⟩,call,post⟩ := spec_imp_exists (try_divide_spec ha hb hw0)
  simpa only [eval.query.hnf.divide,call,uncurry,bind_ok,spec_ok] using post

/-! ## Rows -/

open Lemma.Ir.Hnf Lemma.Link.HeapSpec

/-- A row of `Integer`s stands for a row of integers, entry by entry. -/
def RowRep (v : List eval.query.hnf.Integer) (r : List Int) : Prop := List.Forall₂ IntRep v r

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

/-! ## The loops of rows -/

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
      obtain ⟨o1, ho1, ho1v⟩ := Lemma.Link.gv_push_ok o z hol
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

theorem zeros_spec (width : Usize) :
    eval.query.hnf.zeros (Lemma_irPlanPremisesTableBuffer _) () width ⦃ r =>
      ∃ out, r.1 = .Ok out ∧ RowRep out.val (zeros width.val) ⦄ := by
  obtain ⟨o,call,h⟩ := spec_imp_exists (zeros_loop_spec width (alloc.vec.Vec.new _) 0#usize
    (by simp) (by simp [RowRep,alloc.vec.Vec.new]))
  simp only [eval.query.hnf.zeros, Lemma_irPlanPremisesTableBuffer.fresh, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,call,spec_ok]
  exact ⟨o,rfl,h⟩

/-- The loop of `copied`. -/
theorem copied_loop_spec (a : Slice eval.query.hnf.Integer) (width : Usize) {ra : List Int}
    (ha : RowRep a.val ra) (hw : width.val ≤ ra.length)
    (out : alloc.vec.Vec eval.query.hnf.Integer) (i : Usize) (hi : i.val ≤ width.val)
    (h : RowRep out.val ((List.range i.val).map fun j => entry ra j)) :
    eval.query.hnf.copied_loop (Lemma_irPlanPremisesTableBuffer _) () a width out i ⦃ r => ∃ out, r.1 = .Ok out ∧ RowRep out.val (copied width.val ra) ⦄ := by
  unfold eval.query.hnf.copied_loop
  apply loop.spec_decr_nat
    (measure := fun q : plan.occurrences.Direct × alloc.vec.Vec eval.query.hnf.Integer × Usize => width.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ width.val ∧
      RowRep q.2.1.val ((List.range q.2.2.val).map fun j => entry ra j))
  · rintro ⟨⟨⟩, o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho ⊢
    unfold eval.query.hnf.copied_loop.body
    split_ifs with hlt
    · have hlt' : j.val < width.val := hlt
      obtain ⟨x, hx, hxv⟩ := rowRep_get ha (i := j.val) (by omega)
      rw [slice_index_ok hx, bind_ok]
      have copy := LimbCall.direct (copy_checked x.magnitude)
      simp only [copy,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      have hol : o.val.length < Usize.max := by
        rw [rowRep_length ho]; simp; scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := Lemma.Link.gv_push_ok o x hol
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
      exact ⟨o,rfl,ho⟩
  · exact ⟨hi, h⟩

theorem copied_spec (a : Slice eval.query.hnf.Integer) (width : Usize) {ra : List Int}
    (ha : RowRep a.val ra) (hw : width.val ≤ ra.length) :
    eval.query.hnf.copied (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () a width ⦃ r => ∃ out, r.1 = .Ok out ∧ RowRep out.val (copied width.val ra) ⦄ := by
  simp only [eval.query.hnf.copied, Lemma_irPlanPremisesTableBuffer, Lemma_irPlanPremisesTableBuffer.fresh, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  exact copied_loop_spec a width ha hw _ _ (by simp) (by simp [RowRep, alloc.vec.Vec.new])

/-- The loop of `negated`. -/
theorem negated_loop_spec (a : Slice eval.query.hnf.Integer) (width : Usize) {ra : List Int}
    (ha : RowRep a.val ra) (hw : width.val ≤ ra.length)
    (out : alloc.vec.Vec eval.query.hnf.Integer) (i : Usize) (hi : i.val ≤ width.val)
    (h : RowRep out.val ((List.range i.val).map fun j => -entry ra j)) :
    eval.query.hnf.negated_loop (Lemma_irPlanPremisesTableBuffer _) () a width out i ⦃ r => ∃ out, r.1 = .Ok out ∧ RowRep out.val (negated width.val ra) ⦄ := by
  unfold eval.query.hnf.negated_loop
  apply loop.spec_decr_nat
    (measure := fun q : plan.occurrences.Direct × alloc.vec.Vec eval.query.hnf.Integer × Usize => width.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ width.val ∧
      RowRep q.2.1.val ((List.range q.2.2.val).map fun j => -entry ra j))
  · rintro ⟨⟨⟩, o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho ⊢
    unfold eval.query.hnf.negated_loop.body
    split_ifs with hlt
    · have hlt' : j.val < width.val := hlt
      obtain ⟨x, hx, hxv⟩ := rowRep_get ha (i := j.val) (by omega)
      rw [slice_index_ok hx, bind_ok]
      obtain ⟨⟨v,⟨⟩⟩,call,y,eq,hyv,-⟩ := spec_imp_exists (try_negate_spec hxv)
      dsimp only at eq
      subst v
      simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
      have hol : o.val.length < Usize.max := by
        rw [rowRep_length ho]; simp; scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := Lemma.Link.gv_push_ok o y hol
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
      exact ⟨o,rfl,ho⟩
  · exact ⟨hi, h⟩

theorem negated_spec (a : Slice eval.query.hnf.Integer) (width : Usize) {ra : List Int}
    (ha : RowRep a.val ra) (hw : width.val ≤ ra.length) :
    eval.query.hnf.negated (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () a width ⦃ r => ∃ out, r.1 = .Ok out ∧ RowRep out.val (negated width.val ra) ⦄ := by
  simp only [eval.query.hnf.negated, Lemma_irPlanPremisesTableBuffer, Lemma_irPlanPremisesTableBuffer.fresh, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  exact negated_loop_spec a width ha hw _ _ (by simp) (by simp [RowRep, alloc.vec.Vec.new])

theorem difference_at_spec {a q b : eval.query.hnf.Integer} {x z y : Int}
    (ha : IntRep a x) (hq : IntRep q z) (hb : IntRep b y) :
    eval.query.hnf.difference_at (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () a q b ⦃ r =>
      IndexOr (fun v => IntRep v (x - z * y)) r.1 ⦄ := by
  unfold eval.query.hnf.difference_at
  refine spec_bind (try_multiply_spec hq hb) ?_
  rintro ⟨p | s,⟨⟩⟩ hp
  · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact try_subtract_spec ha hp
  · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      Lemma.Link.WorldId.from_err, spec_ok]
    exact hp

/-- The loop of `minus_multiple`. -/
theorem minus_multiple_loop_spec (a : Slice eval.query.hnf.Integer) (q : eval.query.hnf.Integer)
    (b : Slice eval.query.hnf.Integer) (width : Usize) {ra rb : List Int} {z : Int}
    (ha : RowRep a.val ra) (hq : IntRep q z) (hb : RowRep b.val rb) (hwa : width.val ≤ ra.length)
    (hwb : width.val ≤ rb.length)
    (out : alloc.vec.Vec eval.query.hnf.Integer) (i : Usize) (hi : i.val ≤ width.val)
    (h : RowRep out.val ((List.range i.val).map fun j => entry ra j - z * entry rb j)) :
    eval.query.hnf.minus_multiple_loop (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () a q b width out i ⦃ r =>
      IndexOr (fun v => RowRep v.val (minusMultiple width.val ra z rb)) r.1 ⦄ := by
  unfold eval.query.hnf.minus_multiple_loop
  apply loop.spec_decr_nat
    (measure := fun p : plan.occurrences.Direct × alloc.vec.Vec eval.query.hnf.Integer × Usize => width.val - p.2.2.val)
    (inv := fun p => p.2.2.val ≤ width.val ∧
      RowRep p.2.1.val ((List.range p.2.2.val).map fun j => entry ra j - z * entry rb j))
  · rintro ⟨⟨⟩, o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho ⊢
    unfold eval.query.hnf.minus_multiple_loop.body
    split_ifs with hlt
    · have hlt' : j.val < width.val := hlt
      obtain ⟨x, hx, hxv⟩ := rowRep_get ha (i := j.val) (by omega)
      obtain ⟨y, hy, hyv⟩ := rowRep_get hb (i := j.val) (by omega)
      rw [slice_index_ok hx, bind_ok, slice_index_ok hy, bind_ok]
      refine spec_bind (difference_at_spec hxv hq hyv) ?_
      rintro ⟨r | s,⟨⟩⟩ hr
      · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        have hol : o.val.length < Usize.max := by
          rw [rowRep_length ho]; simp; scalar_tac
        obtain ⟨o1, ho1, ho1v⟩ := Lemma.Link.gv_push_ok o r hol
        rw [ho1, bind_ok]
        obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
        rw [hj1, bind_ok, spec_ok]
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
        simp only
        rw [ho1v, hj1', range_map_succ]
        exact rowRep_append ho hr
      · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
          Lemma.Link.WorldId.from_err,spec_ok]
        exact hr
    · rw [spec_ok]
      have hj' : j.val = width.val := by scalar_tac
      rw [hj'] at ho
      exact ho
  · exact ⟨hi, h⟩

theorem minus_multiple_spec (a : Slice eval.query.hnf.Integer) (q : eval.query.hnf.Integer)
    (b : Slice eval.query.hnf.Integer) (width : Usize) {ra rb : List Int} {z : Int}
    (ha : RowRep a.val ra) (hq : IntRep q z) (hb : RowRep b.val rb) (hwa : width.val ≤ ra.length)
    (hwb : width.val ≤ rb.length) :
    eval.query.hnf.minus_multiple (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () a q b width ⦃ r =>
      IndexOr (fun v => RowRep v.val (minusMultiple width.val ra z rb)) r.1 ⦄ := by
  unfold eval.query.hnf.minus_multiple
  step with is_zero_spec hq as ⟨zero, hzq⟩
  split
  · rename_i h
    rw [hzq.mp h]
    refine spec_mono (copied_spec a width ha hwa) ?_
    rintro ⟨r,t⟩ ⟨v,eq,hv⟩
    dsimp only at eq
    subst r
    simpa [IndexOr, minusMultiple, copied] using hv
  · simp only [Lemma_irPlanPremisesTableBuffer, Lemma_irPlanPremisesTableBuffer.fresh, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    exact minus_multiple_loop_spec a q b width ha hq hb hwa hwb _ _ (by simp)
      (by simp [RowRep, alloc.vec.Vec.new])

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


/-- `euclid`: the pair of rows that the Lean `euclid` gives, or it stops for the indices. -/
theorem euclid_rust_spec (a b : alloc.vec.Vec eval.query.hnf.Integer) (column width : Usize)
    {ra rb : List Int} (ha : RowRep a.val ra) (hb : RowRep b.val rb)
    (hla : ra.length = width.val) (hlb : rb.length = width.val) (hc : column.val < width.val) :
    eval.query.hnf.euclid (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () a b column width ⦃ r => IndexOr (fun p =>
      RowRep p.1.val (euclid width.val column.val ra rb).1 ∧
        RowRep p.2.val (euclid width.val column.val ra rb).2) r.1 ⦄ := by
  unfold eval.query.hnf.euclid eval.query.hnf.euclid_loop
  apply loop.spec_decr_nat (measure := fun q => euclidMeasure column.val q.2)
    (inv := fun q => let p := q.2; ∃ xa xb, RowRep p.1.val xa ∧ RowRep p.2.val xb ∧ xa.length = width.val ∧
      xb.length = width.val ∧ euclid width.val column.val xa xb = euclid width.val column.val ra rb)
  · rintro ⟨⟨⟩, A, B⟩ ⟨xa, xb, hA, hB, hxa, hxb, he⟩
    dsimp only at hA hB ⊢
    unfold eval.query.hnf.euclid_loop.body
    obtain ⟨y, hy, hyv⟩ := rowRep_get hB (i := column.val) (by omega)
    rw [vec_index_ok hy, bind_ok]
    obtain ⟨b1, hb1, hb1v⟩ := spec_imp_exists (is_zero_spec hyv)
    rw [hb1, bind_ok]
    split_ifs with hz
    · rw [spec_ok]
      have h0 := hb1v.mp hz
      show _ ∧ _
      rw [← he, euclid_zero h0]
      exact ⟨hA, hB⟩
    · have h0 : entry xb column.val ≠ 0 := fun h => hz (hb1v.mpr h)
      obtain ⟨x, hx, hxv⟩ := rowRep_get hA (i := column.val) (by omega)
      rw [vec_index_ok hx, bind_ok]
      refine spec_bind (try_divide_spec hxv hyv h0) ?_
      rintro ⟨d | s,⟨⟩⟩ hd
      · simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        refine spec_bind (minus_multiple_spec (alloc.vec.Vec.deref A)
          d.quotient (alloc.vec.Vec.deref B) width (ra := xa) (rb := xb) (by simpa using hA) hd.1
          (by simpa using hB) (by omega) (by omega)) ?_
        rintro ⟨r | s,⟨⟩⟩ hr
        · simp only [uncurry, bind_ok, spec_ok]
          refine ⟨⟨xb, _, hB, hr, hxb, minusMultiple_length _ _ _ _, ?_⟩, ?_⟩
          · rw [← he, euclid_step h0]
          · have hm : euclidMeasure column.val (A, B) = (entry xb column.val).natAbs := by
              simp [euclidMeasure, hy, hyv.2.2]
            obtain ⟨y', hy', hyv'⟩ := rowRep_get hr (i := column.val)
              (by rw [minusMultiple_length]; exact hc)
            have hm' : euclidMeasure column.val (B, r) =
                (entry (minusMultiple width.val xa (entry xa column.val / entry xb column.val) xb)
                  column.val).natAbs := by
              simp [euclidMeasure, hy', hyv'.2.2]
            rw [hm, hm']
            exact natAbs_remainder_lt _ _ _ _ h0
        · simp only [uncurry, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
          exact hr
      · simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
        exact hd
  · exact ⟨ra, rb, ha, hb, hla, hlb, rfl⟩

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

theorem reduce_pivot_spec {p : eval.query.hnf.Pivot} {P : Pivot}
    {row : Slice eval.query.hnf.Integer} {column width : Usize} {rr : List Int}
    (hP : PivotRep p P) (hPl : P.row.length = width.val)
    (hr : RowRep row.val rr) (hrl : rr.length = width.val)
    (hc : column.val < width.val) (h0 : entry rr column.val ≠ 0) :
    eval.query.hnf.reduce_pivot (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () p row column width ⦃ r =>
      IndexOr (fun v => PivotRep v ⟨P.column,
        minusMultiple width.val P.row (entry P.row column.val / entry rr column.val) rr⟩) r.1 ⦄ := by
  unfold eval.query.hnf.reduce_pivot
  obtain ⟨hpc, hpr⟩ := hP
  obtain ⟨x, hx, hxv⟩ := rowRep_get hpr (i := column.val) (by omega)
  rw [vec_index_ok hx, bind_ok]
  obtain ⟨y, hy, hyv⟩ := rowRep_get hr (i := column.val) (by omega)
  rw [slice_index_ok hy, bind_ok]
  refine spec_bind (try_divide_spec hxv hyv h0) ?_
  rintro ⟨d | s,⟨⟩⟩ hd
  · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine spec_bind (minus_multiple_spec (alloc.vec.Vec.deref p.row)
      d.quotient row width (ra := P.row) (rb := rr) (by simpa using hpr) hd.1 hr (by omega)
      (by omega)) ?_
    rintro ⟨v | s,⟨⟩⟩ hvv
    · simp only [uncurry,bind_ok,spec_ok]
      exact ⟨hpc,hvv⟩
    · simp only [uncurry,bind_ok,Lemma.Link.WorldId.from_err,spec_ok]
      exact hvv
  · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Lemma.Link.WorldId.from_err,spec_ok]
    exact hd

/-- The loop of `reduced_above`. -/
theorem reduced_above_loop_spec (done : Slice eval.query.hnf.Pivot)
    (row : Slice eval.query.hnf.Integer) (column width : Usize) {D : List Pivot} {rr : List Int}
    (hD : List.Forall₂ PivotRep done.val D) (hr : RowRep row.val rr) (hrl : rr.length = width.val)
    (hDl : ∀ P ∈ D, P.row.length = width.val) (hc : column.val < width.val)
    (h0 : entry rr column.val ≠ 0)
    (out : alloc.vec.Vec eval.query.hnf.Pivot) (i : Usize) (hi : i.val ≤ D.length)
    (h : List.Forall₂ PivotRep out.val ((reducedAbove width.val column.val D rr).take i.val)) :
    eval.query.hnf.reduced_above_loop (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () done row column width out i ⦃ r => IndexOr (fun v =>
      List.Forall₂ PivotRep v.val (reducedAbove width.val column.val D rr)) r.1 ⦄ := by
  unfold eval.query.hnf.reduced_above_loop
  have hlen := hD.length_eq
  apply loop.spec_decr_nat
    (measure := fun p : plan.occurrences.Direct × alloc.vec.Vec eval.query.hnf.Pivot × Usize => D.length - p.2.2.val)
    (inv := fun p => p.2.2.val ≤ D.length ∧
      List.Forall₂ PivotRep p.2.1.val ((reducedAbove width.val column.val D rr).take p.2.2.val))
  · rintro ⟨⟨⟩, o, j⟩ ⟨hj, ho⟩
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
      refine spec_bind (reduce_pivot_spec hP hPl hr hrl hc h0) ?_
      rintro ⟨v | s,⟨⟩⟩ hv
      · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        have hol : o.val.length < Usize.max := by
          have := done.property
          have := ho.length_eq
          simp only [List.length_take, reducedAbove, List.length_map] at this
          scalar_tac
        obtain ⟨o1, ho1, ho1v⟩ := Lemma.Link.gv_push_ok o v hol
        rw [ho1, bind_ok]
        obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; scalar_tac)
        rw [hj1, bind_ok, spec_ok]
        have hj1' : j1.val = j.val + 1 := by simpa using hj1v
        refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
        simp only
        rw [ho1v, hj1', List.take_add_one, List.getElem?_eq_getElem (by simp [reducedAbove]; omega)]
        simp only [IndexOr] at hv
        refine List.rel_append ho (List.Forall₂.cons ?_ List.Forall₂.nil)
        simpa [reducedAbove,P] using hv
      · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Lemma.Link.WorldId.from_err,spec_ok]
        exact hv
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

theorem reduced_above_spec (done : Slice eval.query.hnf.Pivot)
    (row : Slice eval.query.hnf.Integer) (column width : Usize) {D : List Pivot} {rr : List Int}
    (hD : List.Forall₂ PivotRep done.val D) (hr : RowRep row.val rr) (hrl : rr.length = width.val)
    (hDl : ∀ P ∈ D, P.row.length = width.val) (hc : column.val < width.val)
    (h0 : entry rr column.val ≠ 0) (short : D.length < Usize.max) :
    eval.query.hnf.reduced_above (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () done row column width ⦃ r => IndexOr (fun v =>
      List.Forall₂ PivotRep v.val (reducedAbove width.val column.val D rr)) r.1 ⦄ := by
  obtain ⟨k,hk,-⟩ := usize_add_ok (x := Slice.len done) (y := 1#usize)
    (by simp [hD.length_eq]; omega)
  simp only [eval.query.hnf.reduced_above,hk,Lemma_irPlanPremisesTableBuffer, Lemma_irPlanPremisesTableBuffer.fresh, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  exact reduced_above_loop_spec done row column width hD hr hrl hDl hc h0 _ _ (by simp)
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

/-- What `gather` gives at a column: the Lean `gather` of the rows, with rows of the width. -/
def GatherOut (width column : Nat) (xa : List Int) (xo R : List (List Int))
    (p : alloc.vec.Vec eval.query.hnf.Integer × alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer)) :
    Prop :=
  RowRep p.1.val (gather width column xa xo R).1 ∧
    RowsRep p.2.val (gather width column xa xo R).2 ∧
    (gather width column xa xo R).1.length = width ∧
    ∀ r ∈ (gather width column xa xo R).2, r.length = width

theorem copied_eq {a : List Int} {n : Nat} (h : a.length = n) : copied n a = a := by
  apply List.ext_getElem
  · rw [copied_length,h]
  · intro i hi hj
    simp [copied,entry_eq hj]

theorem gather_row_spec {acc : alloc.vec.Vec eval.query.hnf.Integer}
    {source : Slice eval.query.hnf.Integer} {column width : Usize} {a b : List Int}
    (ha : RowRep acc.val a) (hb : RowRep source.val b)
    (hla : a.length = width.val) (hlb : b.length = width.val) (hc : column.val < width.val) :
    eval.query.hnf.gather_row (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () acc source column width ⦃ r => IndexOr (fun p =>
      RowRep p.1.val (euclid width.val column.val a b).1 ∧
        RowRep p.2.val (euclid width.val column.val a b).2) r.1 ⦄ := by
  unfold eval.query.hnf.gather_row
  obtain ⟨⟨r,⟨⟩⟩,call,v,eq,hv⟩ := spec_imp_exists (copied_spec source width hb hlb.ge)
  dsimp only at eq
  subst r
  rw [copied_eq hlb] at hv
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact euclid_rust_spec acc v column width ha hv hla hlb hc

/-- The loop of `gather`: the Lean `gather`. -/
theorem gather_loop_spec (width : Usize) (rest : Slice (alloc.vec.Vec eval.query.hnf.Integer))
    (column : Usize) {R : List (List Int)} (hR : RowsRep rest.val R)
    (hRl : ∀ r ∈ R, r.length = width.val) (hc : column.val < width.val)
    (acc : alloc.vec.Vec eval.query.hnf.Integer)
    (others : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer)) (j : Usize)
    {xa : List Int} {xo : List (List Int)} (hj : j.val ≤ R.length) (hA : RowRep acc.val xa)
    (hO : RowsRep others.val xo) (hxa : xa.length = width.val)
    (hxo : ∀ r ∈ xo, r.length = width.val)
    (hoth : others.val.length + R.length ≤ Usize.max) :
    eval.query.hnf.gather_loop (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () rest column width acc others j ⦃ r =>
      IndexOr (GatherOut width.val column.val xa xo (R.drop j.val)) r.1 ⦄ := by
  unfold eval.query.hnf.gather_loop
  have hlen := hR.length_eq
  set G := gather width.val column.val xa xo (R.drop j.val)
  have hG0 : GatherOut width.val column.val xa xo (R.drop j.val) =
      fun p => RowRep p.1.val G.1 ∧ RowsRep p.2.val G.2 ∧ G.1.length = width.val ∧
        ∀ r ∈ G.2, r.length = width.val := rfl
  rw [hG0]
  apply loop.spec_decr_nat
    (measure := fun p : plan.occurrences.Direct × alloc.vec.Vec eval.query.hnf.Integer ×
      alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer) × Usize => R.length - p.2.2.2.val)
    (inv := fun q => let p := q.2; p.2.2.val ≤ R.length ∧ j.val ≤ p.2.2.val ∧
      p.2.1.val.length + j.val = others.val.length + p.2.2.val ∧
      ∃ ya yo, RowRep p.1.val ya ∧ RowsRep p.2.1.val yo ∧
      ya.length = width.val ∧ (∀ r ∈ yo, r.length = width.val) ∧
      gather width.val column.val ya yo (R.drop p.2.2.val) = G)
  · rintro ⟨⟨⟩, A, O, k⟩ ⟨hk, hjk, hOl, ya, yo, hA', hO', hya, hyo, hG⟩
    dsimp only at hk hjk hOl hA' hO' hG ⊢
    unfold eval.query.hnf.gather_loop.body
    dsimp only
    split_ifs with hlt
    · have hlt' : k.val < R.length := by
        have : k.val < rest.val.length := by scalar_tac
        omega
      have hv : RowRep (rest.val[k.val]'(by omega)).val R[k.val] :=
        (List.forall₂_iff_get.mp hR).2 k.val (by omega) hlt'
      rw [slice_index_ok (x := rest.val[k.val]'(by omega)) (List.getElem?_eq_getElem _), bind_ok]
      have hRk := hRl _ (List.getElem_mem hlt')
      refine spec_bind (gather_row_spec (source := alloc.vec.Vec.deref (rest.val[k.val]'(by omega)))
        (by exact hA') (by simpa using hv) hya hRk hc) ?_
      rintro ⟨⟨e1,e2⟩ | s,⟨⟩⟩ he
      · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨he1, he2⟩ := he
        have hel := euclid_length (col := column.val) hya hRk
        have hol : O.val.length < Usize.max := by omega
        obtain ⟨o1, ho1, ho1v⟩ := Lemma.Link.gv_push_ok O e2 hol
        rw [ho1, bind_ok]
        obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
        rw [hk1, bind_ok, spec_ok]
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        refine ⟨⟨?_, ?_, ?_, _, yo ++ [(euclid width.val column.val ya R[k.val]).2], he1, ?_,
          hel.1, ?_, ?_⟩, ?_⟩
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
        · show R.length - k1.val < R.length - k.val
          omega
      · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
        exact he
    · rw [spec_ok]
      have hk' : k.val = R.length := by
        have : rest.val.length ≤ k.val := by scalar_tac
        omega
      rw [hk', List.drop_length] at hG
      rw [← hG]
      exact ⟨hA', hO', hya, hyo⟩
  · exact ⟨hj, le_rfl, rfl, xa, xo, hA, hO, hxa, hxo, rfl⟩

/-- `gather`: the Lean `gather` of the rows from a row of zeros, or it stops for the indices. -/
theorem gather_spec (rest : Slice (alloc.vec.Vec eval.query.hnf.Integer)) (column width : Usize)
    {R : List (List Int)} (hR : RowsRep rest.val R) (hRl : ∀ r ∈ R, r.length = width.val)
    (hc : column.val < width.val) :
    eval.query.hnf.gather (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () rest column width ⦃ r =>
      IndexOr (GatherOut width.val column.val (zeros width.val) [] R) r.1 ⦄ := by
  unfold eval.query.hnf.gather
  obtain ⟨⟨r,⟨⟩⟩,call,acc,eq,hacc⟩ := spec_imp_exists (zeros_spec width)
  dsimp only at eq
  subst r
  simp only [call,Lemma_irPlanPremisesTableBuffer, Lemma_irPlanPremisesTableBuffer.fresh, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have h00 : (0#usize : Usize).val = 0 := by simp
  have hRRl : rest.val.length ≤ Usize.max := rest.property
  have := gather_loop_spec width rest column hR hRl hc acc
    (alloc.vec.Vec.new (alloc.vec.Vec eval.query.hnf.Integer)) 0#usize
    (xa := zeros width.val) (xo := []) (by simp) hacc
    (by simp [RowsRep, alloc.vec.Vec.new]) (zeros_length _) (by simp)
    (by simp [alloc.vec.Vec.new]; rw [← hR.length_eq]; exact hRRl)
  rw [h00, List.drop_zero] at this
  exact this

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

/-- What the column loop of `hnf` gives: the Lean `columns`, with rows of the width. -/
def ColumnsOut (width start : Nat) (D : List Pivot) (R : List (List Int))
    (v : alloc.vec.Vec eval.query.hnf.Pivot) : Prop :=
  List.Forall₂ PivotRep v.val (columns width start D R) ∧
    ∀ P ∈ columns width start D R, P.row.length = width

def ColumnOut (n i : Nat) (D : List Pivot) (R : List (List Int))
    (v : alloc.vec.Vec eval.query.hnf.Pivot × alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer)) : Prop :=
  let step := column n i D R
  List.Forall₂ PivotRep v.1.val step.1 ∧ RowsRep v.2.val step.2 ∧
  (∀ r ∈ step.2, r.length = n) ∧ (∀ p ∈ step.1, p.row.length = n) ∧ step.1.length ≤ i+1

theorem reduce_column_spec {width c : Usize} {RR : Slice (alloc.vec.Vec eval.query.hnf.Integer)}
    {DD : alloc.vec.Vec eval.query.hnf.Pivot} {R' : List (List Int)} {D' : List Pivot}
    (hR' : RowsRep RR.val R') (hD' : List.Forall₂ PivotRep DD.val D')
    (hRl' : ∀ r ∈ R', r.length = width.val) (hDl' : ∀ P ∈ D', P.row.length = width.val)
    (hDc' : D'.length ≤ c.val) (hlt' : c.val < width.val) :
    eval.query.hnf.reduce_column (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () RR DD c width ⦃ r =>
      IndexOr (ColumnOut width.val c.val D' R') r.1 ⦄ := by
  unfold eval.query.hnf.reduce_column
  set g := gather width.val c.val (zeros width.val) [] R' with hg
  have hgl := gather_length width.val c.val R' (zeros width.val) [] (zeros_length _)
    (by simp) hRl'
  refine spec_bind (gather_spec RR c width (R := R')
    hR' hRl' hlt') ?_
  rintro ⟨⟨acc1, others⟩ | s,⟨⟩⟩ hga
  swap
  · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
    exact hga
  simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨ha1, ho1, -, -⟩ := hga
  obtain ⟨y, hy, hyv⟩ := rowRep_get ha1 (i := c.val) (by rw [hgl.1]; exact hlt')
  rw [vec_index_ok hy, bind_ok]
  obtain ⟨b, hb, hbv⟩ := spec_imp_exists (is_zero_spec hyv)
  rw [hb, bind_ok]
  by_cases hbz : b = true
  · simp only [hbz, ↓reduceIte,spec_ok,IndexOr,ColumnOut,column_zero (hbv.mp hbz)]
    exact ⟨hD',ho1,hgl.2,hDl',by omega⟩
  have hnz : entry g.1 c.val ≠ 0 := fun h => hbz (hbv.mpr h)
  simp only [hbz,Bool.false_eq_true,↓reduceIte]
  obtain ⟨b1,hb1,hb1v⟩ := spec_imp_exists (is_negative_spec hyv)
  rw [hb1,bind_ok]
  have finish (row : alloc.vec.Vec eval.query.hnf.Integer)
      (hrowv : RowRep row.val (pivotRow width.val c.val g.1)) :
      (do
        let (r,t) ← eval.query.hnf.reduced_above (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () (alloc.vec.Vec.deref DD) (alloc.vec.Vec.deref row) c width
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val =>
          let next ← alloc.vec.Vec.push val ({column := c,row := row} : eval.query.hnf.Pivot)
          ok (core.result.Result.Ok (next,others),t)
        | .Break residual =>
          let r' ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (alloc.vec.Vec eval.query.hnf.Pivot × alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer))
            (core.convert.FromSame eval.storage.Stop) residual
          ok (r',t)) ⦃ r => IndexOr (ColumnOut width.val c.val D' R') r.1 ⦄ := by
    have short : D'.length < Usize.max := by have := width.hBounds; scalar_tac
    have hprl : (pivotRow width.val c.val g.1).length = width.val := by
      unfold pivotRow; split
      · exact negated_length _ _
      · exact hgl.1
    have hpr0 : entry (pivotRow width.val c.val g.1) c.val ≠ 0 := by
      unfold pivotRow; split
      · rw [Lemma.Ir.Hnf.negated, entry_map_range]
        simp [hlt', hnz]
      · exact hnz
    refine spec_bind (reduced_above_spec (alloc.vec.Vec.deref DD)
      (alloc.vec.Vec.deref row) c width (D := D') (by simpa using hD') (by simpa using hrowv)
      hprl hDl' hlt' hpr0 short) ?_
    rintro ⟨d3 | s,⟨⟩⟩ hd3v
    swap
    · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok, Lemma.Link.WorldId.from_err, spec_ok]
      exact hd3v
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    have hd3l : d3.val.length < Usize.max := by
      have := hd3v.length_eq
      simp only [reducedAbove,List.length_map] at this
      omega
    obtain ⟨d4, hd4, hd4v⟩ := Lemma.Link.gv_push_ok d3 ({ column := c, row := row } : eval.query.hnf.Pivot) hd3l
    rw [hd4,bind_ok,spec_ok]
    simp only [IndexOr,ColumnOut,column_pivot (done := D') hnz]
    refine ⟨?_,ho1,hgl.2,?_,?_⟩
    · rw [hd4v]
      exact List.rel_append hd3v (List.Forall₂.cons ⟨rfl,hrowv⟩ List.Forall₂.nil)
    · intro P hP
      rcases List.mem_append.mp hP with h | h
      · simp only [reducedAbove, List.mem_map] at h
        obtain ⟨Q,-,rfl⟩ := h
        exact minusMultiple_length _ _ _ _
      · rw [List.mem_singleton.mp h]; exact hprl
    · simp [reducedAbove,hDc']
  split_ifs with h
  · obtain ⟨⟨v,⟨⟩⟩,call,row,eq,hrow⟩ := spec_imp_exists (negated_spec (alloc.vec.Vec.deref acc1)
      width (ra := g.1) (by simpa using ha1) (by rw [hgl.1]))
    dsimp only at eq
    subst v
    simp only [call,uncurry,bind_ok]
    apply finish row
    rw [pivotRow, ite_eq_left (hb1v.mp h)]
    exact hrow
  · apply finish acc1
    rw [pivotRow, ite_eq_right (fun neg => h (hb1v.mpr neg))]
    exact ha1

theorem columns_loop_spec (width : Usize)
    (rest : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer))
    (done : alloc.vec.Vec eval.query.hnf.Pivot) (start : Usize) {R : List (List Int)}
    {D : List Pivot} (hc : start.val ≤ width.val) (hR : RowsRep rest.val R)
    (hD : List.Forall₂ PivotRep done.val D) (hRl : ∀ r ∈ R, r.length = width.val)
    (hDl : ∀ P ∈ D, P.row.length = width.val) (hDc : D.length ≤ start.val) :
    eval.query.hnf.try_hnf_loop (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) () width rest done start ⦃ r =>
      IndexOr (ColumnsOut width.val start.val D R) r.1 ⦄ := by
  unfold eval.query.hnf.try_hnf_loop
  set H := columns width.val start.val D R
  have hH0 : ColumnsOut width.val start.val D R =
      fun v => List.Forall₂ PivotRep v.val H ∧ ∀ P ∈ H, P.row.length = width.val := rfl
  rw [hH0]
  apply loop.spec_decr_nat
    (measure := fun p : plan.occurrences.Direct × alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer) ×
      alloc.vec.Vec eval.query.hnf.Pivot × Usize => width.val - p.2.2.2.val)
    (inv := fun q => let p := q.2; p.2.2.val ≤ width.val ∧ ∃ R' D', RowsRep p.1.val R' ∧
      List.Forall₂ PivotRep p.2.1.val D' ∧ (∀ r ∈ R', r.length = width.val) ∧
      (∀ P ∈ D', P.row.length = width.val) ∧ D'.length ≤ p.2.2.val ∧
      columns width.val p.2.2.val D' R' = H)
  · rintro ⟨⟨⟩, RR, DD, c⟩ ⟨hcw, R', D', hR', hD', hRl', hDl', hDc', hH⟩
    dsimp only at hcw hR' hD' hDc' hH ⊢
    unfold eval.query.hnf.try_hnf_loop.body
    split_ifs with hlt
    · have hlt' : c.val < width.val := hlt
      refine spec_bind (reduce_column_spec (RR := alloc.vec.Vec.deref RR) (R' := R')
        (by simpa using hR') hD' hRl' hDl' hDc' hlt') ?_
      rintro ⟨⟨basis,others⟩ | stop,⟨⟩⟩ post
      · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        obtain ⟨c1,hc1,hc1v⟩ := usize_add_ok (x := c) (y := 1#usize) (by simp; scalar_tac)
        rw [hc1,bind_ok,spec_ok]
        have eq : c1.val = c.val + 1 := by simpa using hc1v
        obtain ⟨bd,rs,rl,dl,bound⟩ := post
        refine ⟨⟨?_,_,_,rs,bd,rl,dl,?_,?_⟩,?_⟩
        · show c1.val ≤ width.val; omega
        · simpa only [eq] using bound
        · simp only [eq,← hH,columns_succ _ _ _ _ hlt']
        · show width.val - c1.val < width.val - c.val; omega
      · simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Lemma.Link.WorldId.from_err,spec_ok]
        exact post
    · rw [spec_ok]
      have hcw' : c.val = width.val := by scalar_tac
      rw [hcw', columns_stop _ _ _ _ (Nat.lt_irrefl _)] at hH
      rw [← hH]
      exact ⟨hD', hDl'⟩
  · exact ⟨hc, R, D, hR, hD, hRl, hDl, hDc, rfl⟩

end Lemma.Link.QueryHnf
