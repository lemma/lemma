module
public import Proofs.Math.Naturals
public import Proofs.Reasons.BinderHost

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Ir.Execution

namespace Lemma.Proofs

/-- The arithmetic call inherits the actual allocation history, including
earlier reservations made by the operator that requested this number. -/
theorem LimbResult.host {α : Type} {run : ArithmeticRun α} {out events} (h : LimbResult run out events)
    {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} (physical : FreshHost U32 host m live 4#usize)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior) :
    (CopyTrace.checked m live).Returns (prior ++ events)
      (run (plan.premises.TableBuffer.Blanket U32 host) state) out :=
  h (CopyTrace.checked_fresh physical width) ⟨here,passed⟩

theorem LimbCall.host {run : NaturalRun} {out events} (h : LimbCall run out events)
    {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} (physical : FreshHost U32 host m live 4#usize)
    (width : m.bits = Usize.numBits) (here : live state prior) (passed : Passed m prior) :
    (CopyTrace.checked m live).Returns (prior ++ events)
      (run (plan.premises.TableBuffer.Blanket U32 host) state) out :=
  LimbResult.host h physical width here passed

/-- Both the working buffer and any shorter copy are addressable when
the working buffer fits. The capacity includes the carry limb. -/
theorem limb_addressable {bits working significant : Nat} (shorter : significant ≤ working)
    (fits : working * 4 < 2 ^ (bits - 1)) : Addressable bits (limbEvents working significant) := by
  have one : ∀ n ≤ working, Addressable bits (freshEvents n 4) := by
    intro n bound
    unfold freshEvents
    split <;> simp [Addressable]
    omega
  apply Addressable.append (one working le_rfl)
  split
  · simp [Addressable]
  · exact one significant shorter

private theorem capacity_exhausted {x y : Usize} {m : Machine} {prior : List Event}
    (width : m.bits = Usize.numBits) (passed : Passed m prior)
    (over : Usize.max < x.val + y.val) :
    x.checked_add y = none ∧ ∀ rest, ResourceFailureAt m
      (prior ++ .index (x.val + y.val) :: rest) (.index (x.val + y.val)) := by
  have check := passed.checked_add width x y
  have bound := Usize.checked_add_bv_spec x y
  cases eq : x.checked_add y <;> rw [eq] at check bound
  · exact ⟨rfl,check⟩
  · exact (Nat.not_le_of_lt over bound.1).elim

variable {M : Type} (slot : plan.premises.TableBuffer M U32) (s : M)
  {m : Machine} {prior : List Event}

theorem shifted_index_stop (count : Usize) (digit : U32)
    (width : m.bits = Usize.numBits) (passed : Passed m prior)
    (over : Usize.max < count.val + 1) :
    math.naturals.shifted_digit slot s count digit = ok (.Err eval.storage.Stop.Index,s) ∧
    ∀ rest, ResourceFailureAt m (prior ++ .index (count.val + 1) :: rest)
      (.index (count.val + 1)) := by
  obtain ⟨none,failure⟩ := capacity_exhausted (x := count) (y := 1#usize) width passed over
  exact ⟨by simp [math.naturals.shifted_digit,none,lift],failure⟩

theorem product_index_stop (a b : math.naturals.Natural)
    (width : m.bits = Usize.numBits) (passed : Passed m prior)
    (over : Usize.max < a.limbs.len.val + b.limbs.len.val) :
    math.naturals.try_multiply slot s a b = ok (.Err eval.storage.Stop.Index,s) ∧
    ∀ rest, ResourceFailureAt m (prior ++ .index (a.limbs.len.val + b.limbs.len.val) :: rest)
      (.index (a.limbs.len.val + b.limbs.len.val)) := by
  obtain ⟨none,failure⟩ := capacity_exhausted width passed over
  exact ⟨by simp [math.naturals.try_multiply,none,lift],failure⟩

theorem scale_index_stop (a : Slice U32) (factor more : U32)
    (width : m.bits = Usize.numBits) (passed : Passed m prior)
    (over : Usize.max < a.len.val + 1) :
    math.naturals.try_scale slot s a factor more = ok (.Err eval.storage.Stop.Index,s) ∧
    ∀ rest, ResourceFailureAt m (prior ++ .index (a.len.val + 1) :: rest)
      (.index (a.len.val + 1)) := by
  obtain ⟨none,failure⟩ := capacity_exhausted (x := a.len) (y := 1#usize) width passed over
  exact ⟨by simp [math.naturals.try_scale,none,lift],failure⟩

theorem division_index_stop (a b : math.naturals.Natural)
    (hb : Natural.Wf b) (h0 : 0 < Natural.value b)
    (width : m.bits = Usize.numBits) (passed : Passed m prior)
    (over : Usize.max < a.limbs.len.val + 2) :
    math.naturals.try_divide_long slot s a b = ok (.Err eval.storage.Stop.Index,s) ∧
    ∀ rest, ResourceFailureAt m (prior ++ .index (a.limbs.len.val + 2) :: rest)
      (.index (a.limbs.len.val + 2)) := by
  have pos := Natural.length_pos h0
  obtain ⟨f,norm,_⟩ := spec_imp_exists (normalizer_spec b.limbs.deref
    (by rw [deref_val]; exact pos) (by rw [deref_val]; exact hb.top pos))
  obtain ⟨none,failure⟩ := capacity_exhausted (x := a.limbs.len) (y := 2#usize) width passed over
  exact ⟨by simp [math.naturals.try_divide_long,norm,none,lift],failure⟩

theorem addition_index_stop (a b : math.naturals.Natural)
    (width : m.bits = Usize.numBits) (passed : Passed m prior)
    (over : Usize.max < max a.limbs.len.val b.limbs.len.val + 1) :
    let n := max a.limbs.len.val b.limbs.len.val + 1
    math.naturals.try_add slot s a b = ok (.Err eval.storage.Stop.Index,s) ∧
    ∀ rest, ResourceFailureAt m (prior ++ .index n :: rest) (.index n) := by
  dsimp only
  simp only [math.naturals.try_add]
  split
  · rw [max_eq_right (by scalar_tac : a.limbs.len.val ≤ b.limbs.len.val)] at over ⊢
    obtain ⟨none,failure⟩ := capacity_exhausted (x := b.limbs.len) (y := 1#usize) width passed over
    exact ⟨by simp [math.naturals.add_shorter,none,lift],failure⟩
  · rw [max_eq_left (by scalar_tac : b.limbs.len.val ≤ a.limbs.len.val)] at over ⊢
    obtain ⟨none,failure⟩ := capacity_exhausted (x := a.limbs.len) (y := 1#usize) width passed over
    exact ⟨by simp [math.naturals.add_shorter,none,lift],failure⟩

end Lemma.Proofs
