module
public import Proofs.Math.ApproximateNaturals

/-! Observe calls that own temporary digit vectors. The numerical proofs work for
any observer agreeing with the generated operation on the stated inputs. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP
namespace Lemma.Proofs.Approximate

open math.naturals (Natural)

/-- Each request records the concrete operands and indexes the return type. -/
inductive Request : Type → Type where
  | multiply (a : Natural) (b : Natural) : Request Natural
  | add (a : Natural) (b : Natural) : Request Natural
  | divide (a : Natural) (b : Natural) : Request math.naturals.Division
  | double (a : Natural) : Request Natural
  | difference (a : Natural) (b : Natural) : Request Natural
  | without (a : Natural) (count : Usize) : Request Natural
  | unit (count : Usize) : Request Natural
  | powerOfTwo (bits : Usize) : Request Natural
  | clone (a : Natural) : Request Natural
  | power (b : Natural) (e : Natural) : Request (Option Natural)
  | zero : Request Natural
  | one : Request Natural
  | small (x : U32) : Request Natural
  | from_u64 (x : U64) : Request Natural
  | ratio (s : Bool) (n : Natural) (d : Natural) : Request math.rationals.Rational
  | parts (a : math.rationals.Rational) : Request math.rationals.Parts
  | ratPower (a : math.rationals.Rational) (e : math.rationals.Rational) : Request math.rationals.Exact
  | whole (s : Bool) (n : Natural) : Request math.rationals.Rational

def Request.run {α} : Request α → Result α
  | .multiply a b => math.naturals.multiply a b
  | .add a b => math.naturals.add a b
  | .divide a b => math.naturals.divide a b
  | .double a => math.naturals.double a
  | .difference a b => math.naturals.difference a b
  | .without a count => math.naturals.without a count
  | .unit count => math.naturals.unit count
  | .powerOfTwo bits => math.naturals.power_of_two bits
  | .clone a => math.naturals.Natural.Insts.CoreCloneClone.clone a
  | .power b e => math.naturals.power b e
  | .zero => math.naturals.zero
  | .one => math.naturals.one
  | .small x => math.naturals.small x
  | .from_u64 x => math.naturals.from_u64 x
  | .ratio s n d => math.rationals.ratio s n d
  | .parts a => math.rationals.parts a
  | .ratPower a e => math.rationals.power a e
  | .whole s n => math.rationals.whole s n

/-- Sufficient input bounds for the allocation made by each request. Fixed-size
constructors need no numerical hypothesis. -/
def Request.Sized {α} : Request α → Prop
  | .multiply a b => ∃ k l, LimbsWithin k a ∧ LimbsWithin l b ∧ k + l ≤ 65536
  | .add a b => a.limbs.val.length < 65536 ∧ b.limbs.val.length < 65536
  | .divide a b => LimbsWithin 65000 a ∧ Natural.Wf b ∧ 0 < Natural.value b
  | .double a => a.limbs.val.length < 65536
  | .difference a b => Natural.Wf a ∧ Natural.Wf b ∧ a.limbs.val.length ≤ 65536
  | .without a _ => a.limbs.val.length ≤ 65536
  | .unit count => count.val < 65536
  | .powerOfTwo bits => bits.val < 65536
  | .clone a => LimbsWithin 65000 a
  | .power b e => LimbsWithin 1024 b ∧ LimbsWithin 1024 e
  | .zero => True
  | .one => True
  | .small _ => True
  | .from_u64 _ => True
  | .ratio _ n d => LimbsWithin 65000 n ∧ LimbsWithin 65000 d ∧ 0 < Natural.value d
  | .parts a => Operand a
  | .ratPower a e => Operand a ∧ Operand e ∧
      ∃ k : ℤ, Rational.value e = k ∧ (Rational.value a ≠ 0 ∨ 0 ≤ k)
  | .whole _ n => Natural.Wf n

/-- Any observation must preserve calls whose inputs meet the bounds. Choosing
the identity interpretation recovers the original numerical results. -/
structure Monitor where
  visit : {α : Type} → Request α → Result α
  pass : ∀ {α} (e : Request α), e.Sized → visit e = e.run
  guard : {α : Type} → Prop → Result α → Result α
  checked : ∀ {α : Type} {P : Prop} (x : Result α), P → guard P x = x

def plain : Monitor := ⟨Request.run, fun _ _ => rfl, fun _ x => x, fun _ _ => rfl⟩

namespace Watch

variable (watch : Monitor)

def multiply (a : Natural) (b : Natural) : Result Natural :=
  watch.visit (.multiply a b)

theorem multiply_spec {a b : Natural} {k l : ℕ} (ha : LimbsWithin k a) (hb : LimbsWithin l b)
    (h : k + l ≤ 65536) : multiply watch a b ⦃ r => LimbsWithin (k + l) r ∧
      Natural.value r = Natural.value a * Natural.value b ⦄ := by
  unfold multiply
  rw [watch.pass (.multiply a b) ⟨k,l,ha,hb,h⟩]
  exact Lemma.Proofs.multiply_sized ha hb h

def add (a : Natural) (b : Natural) : Result Natural :=
  watch.visit (.add a b)

theorem add_spec {a b : Natural} {k : ℕ} (ha : LimbsWithin k a) (hb : LimbsWithin k b)
    (h : k + 1 ≤ 65536) : add watch a b ⦃ r => LimbsWithin (k + 1) r ∧
      Natural.value r = Natural.value a + Natural.value b ⦄ := by
  unfold add
  rw [watch.pass (.add a b) (by have := ha.length; have := hb.length; constructor <;> omega)]
  exact Lemma.Proofs.add_sized ha hb h

def divide (a : Natural) (b : Natural) : Result math.naturals.Division :=
  watch.visit (.divide a b)

theorem divide_spec {a b : Natural} {k : ℕ} (ha : LimbsWithin k a) (hb : Natural.Wf b)
    (h0 : 0 < Natural.value b) (h : k ≤ 65000) : divide watch a b ⦃ d =>
      LimbsWithin k d.quotient ∧ LimbsWithin k d.remainder ∧
      Natural.value d.quotient = Natural.value a / Natural.value b ∧
      Natural.value d.remainder = Natural.value a % Natural.value b ⦄ := by
  unfold divide
  rw [watch.pass (.divide a b) ⟨ha.mono h,hb,h0⟩]
  exact Lemma.Proofs.divide_sized ha hb h0 h

def double (a : Natural) : Result Natural :=
  watch.visit (.double a)

theorem double_spec {a : Natural} {k : ℕ} (ha : LimbsWithin k a) (h : k + 1 ≤ 65536) :
    double watch a ⦃ r => LimbsWithin (k + 1) r ∧
      Natural.value r = 2 * Natural.value a ⦄ := by
  unfold double
  rw [watch.pass (.double a) (ha.length.trans_lt h)]
  exact Approximate.double_sized ha h

def difference (a : Natural) (b : Natural) : Result Natural :=
  watch.visit (.difference a b)

theorem difference_spec {a b : Natural} (ha : Natural.Wf a) (hb : Natural.Wf b)
    (bound : a.limbs.val.length ≤ 65536) :
    difference watch a b ⦃ r => Natural.Wf r ∧
      Natural.value r = Natural.value a - Natural.value b ⦄ := by
  unfold difference
  rw [watch.pass (.difference a b) ⟨ha,hb,bound⟩]
  exact Approximate.difference_spec ha hb

def without (a : Natural) (count : Usize) : Result Natural :=
  watch.visit (.without a count)

theorem without_spec (a : Natural) (count : Usize)
    (bound : a.limbs.val.length ≤ 65536) :
    without watch a count ⦃ r => Natural.Wf r ∧
      Natural.value r = Natural.value a / base ^ count.val ⦄ := by
  unfold without
  rw [watch.pass (.without a count) bound]
  exact Approximate.without_spec a count

def unit (count : Usize) : Result Natural :=
  watch.visit (.unit count)

@[step]
theorem unit_spec (count : Usize) (h : count.val < 65536) :
    unit watch count ⦃ r => Natural.Wf r ∧ Natural.value r = base ^ count.val ⦄ := by
  unfold unit
  rw [watch.pass (.unit count) h]
  exact Lemma.Proofs.unit_spec count h

def naturals.power_of_two (e : Usize) : Result Natural :=
  watch.visit (.powerOfTwo e)

def clone (a : Natural) : Result Natural :=
  watch.visit (.clone a)

theorem clone_spec {a : Natural} {k : ℕ} (ha : LimbsWithin k a) (cap : k ≤ 65000) :
    clone watch a ⦃ r => r = a ⦄ := by
  unfold clone
  rw [watch.pass (.clone a) (ha.mono cap)]
  exact Lemma.Proofs.natural_clone a

def power (b : Natural) (e : Natural) : Result (Option Natural) :=
  watch.visit (.power b e)

theorem power_spec {b e : Natural} (hb : Natural.Wf b) (he : Natural.Wf e)
    (hbl : Natural.value b < limit) (hel : Natural.value e < limit) :
    power watch b e ⦃ r => Limited (Natural.value b ^ Natural.value e) r ⦄ := by
  unfold power
  rw [watch.pass (.power b e) ⟨⟨hb,(Natural.lt_limit hb).mpr hbl⟩,he,(Natural.lt_limit he).mpr hel⟩]
  exact Lemma.Proofs.power_natural_spec hb he hbl hel

def zero : Result Natural :=
  watch.visit .zero

@[step]
theorem zero_spec : zero watch ⦃ r => Natural.Wf r ∧ Natural.value r = 0 ⦄ := by
  unfold zero
  rw [watch.pass .zero trivial]
  exact Lemma.Proofs.zero_spec

def one : Result Natural :=
  watch.visit .one

@[step]
theorem one_spec : one watch ⦃ r => Natural.Wf r ∧ Natural.value r = 1 ⦄ := by
  unfold one
  rw [watch.pass .one trivial]
  exact Lemma.Proofs.one_natural_spec

def small (x : U32) : Result Natural :=
  watch.visit (.small x)

@[step]
theorem small_spec (x : U32) :
    small watch x ⦃ r => Natural.Wf r ∧ Natural.value r = x.val ⦄ := by
  unfold small
  rw [watch.pass (.small x) trivial]
  exact Lemma.Proofs.small_spec x

def from_u64 (x : U64) : Result Natural :=
  watch.visit (.from_u64 x)

@[step]
theorem from_u64_spec (x : U64) :
    from_u64 watch x ⦃ r => Natural.Wf r ∧ Natural.value r = x.val ⦄ := by
  unfold from_u64
  rw [watch.pass (.from_u64 x) trivial]
  exact Lemma.Proofs.from_u64_spec x

def ratio (s : Bool) (n : Natural) (d : Natural) : Result math.rationals.Rational :=
  watch.visit (.ratio s n d)

theorem ratio_spec (s : Bool) {n d : Natural} {k : ℕ} (hn : LimbsWithin k n) (hd : LimbsWithin k d)
    (h0 : 0 < Natural.value d) (hk : k ≤ 65000) :
    ratio watch s n d ⦃ r => Rational.Wf r ∧
      Rational.value r = signed s ((Natural.value n : ℚ) / Natural.value d) ⦄ := by
  unfold ratio
  rw [watch.pass (.ratio s n d) ⟨hn.mono hk,hd.mono hk,h0⟩]
  exact Lemma.Proofs.ratio_spec s hn hd h0 hk

def parts (a : math.rationals.Rational) : Result math.rationals.Parts :=
  watch.visit (.parts a)

theorem parts_spec {a : math.rationals.Rational} (ha : Operand a) :
    parts watch a ⦃ p => Parts.Operand p ∧ PartsOf a p ∧
      Parts.value p = Rational.value a ⦄ := by
  unfold parts
  rw [watch.pass (.parts a) ha]
  exact Lemma.Proofs.parts_operand ha

def ratPower (a : math.rationals.Rational) (e : math.rationals.Rational) : Result math.rationals.Exact :=
  watch.visit (.ratPower a e)

theorem ratPower_spec {a e : math.rationals.Rational} (ha : Operand a) (he : Operand e) {k : ℤ}
    (hk : Rational.value e = k) (hz : Rational.value a ≠ 0 ∨ 0 ≤ k) :
    ratPower watch a e ⦃ x => Exactly (Rational.value a ^ k) x ⦄ := by
  unfold ratPower
  rw [watch.pass (.ratPower a e) ⟨ha,he,k,hk,hz⟩]
  exact Lemma.Proofs.power_spec ha he hk hz

def whole (s : Bool) (n : Natural) : Result math.rationals.Rational :=
  watch.visit (.whole s n)

theorem whole_spec (s : Bool) {n : Natural} (hn : Natural.Wf n)
    (hl : Natural.value n < limit) : whole watch s n ⦃ r => Operand r ∧
      Rational.value r = signed s (Natural.value n : ℚ) ⦄ := by
  unfold whole
  rw [watch.pass (.whole s n) hn]
  exact Lemma.Proofs.whole_operand s hn hl

theorem sum_spec (a b : Natural) (ha : a.limbs.val.length < 65536)
    (hb : b.limbs.val.length < 65536) : add watch a b ⦃ r => Natural.Wf r ∧
      Natural.value r = Natural.value a + Natural.value b ⦄ := by
  have := usize_large
  unfold add
  rw [watch.pass (.add a b) ⟨ha,hb⟩]
  exact add_natural_spec a b (by omega) (by omega)

end Watch
end Lemma.Proofs.Approximate
