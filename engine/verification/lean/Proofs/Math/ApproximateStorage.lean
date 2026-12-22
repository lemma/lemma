module
public import Proofs.Math.ApproximateMonitor
public import Proofs.Math.NaturalStorage

/-! A monitor request represents one call of the arithmetic used for
enclosures. Each call consumes the caller's current history. If a
reservation fails, no subsequent request is issued. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Link Lemma.Ir.Execution
namespace Lemma.Proofs.Approximate

def Request.checked {α : Type} (q : Request α) : ArithmeticRun α :=
  fun slot s => match q with
    | .multiply a b => math.naturals.try_multiply slot s a b
    | .add a b => math.naturals.try_add slot s a b
    | .divide a b => math.naturals.try_divide slot s a b
    | .double a => math.naturals.try_scale slot s a.limbs.deref 2#u32 0#u32
    | .difference a b => math.naturals.try_difference slot s a b
    | .without a count => math.naturals.try_without slot s a count
    | .unit count => math.naturals.try_unit slot s count
    | .powerOfTwo bits => math.naturals.try_power_of_two slot s bits
    | .clone a => math.naturals.try_copy slot s a.limbs.deref
    | .power b e => math.naturals.try_power slot s b e
    | .zero => ok (.Ok {limbs := alloc.vec.Vec.new U32},s)
    | .one => math.naturals.try_small slot s 1#u32
    | .small x => math.naturals.try_small slot s x
    | .from_u64 x => math.naturals.try_from_u64 slot s x
    | .ratio sign n d => math.rationals.try_ratio slot s sign n d
    | .parts a => math.rationals.try_parts slot s a
    | .ratPower a e => math.rationals.try_power slot s a e
    | .whole sign n => math.rationals.try_whole slot s sign n

def Request.count {α : Type} : Request α → Nat
  | .zero => 0
  | .unit _ | .powerOfTwo _ | .clone _ | .one | .small _ | .whole _ _ => 1
  | .divide _ _ => 7
  | .parts _ => 4
  | .ratio _ n d => 16 + 14 * (32 * max n.limbs.val.length d.limbs.val.length)
  | .power _ e => 1 + 4 * (Natural.value e).size
  | .ratPower _ e => 8 + 2 * (1 + 4 * (Rational.value e).num.natAbs.size)
  | _ => 2

def Request.Stored {α : Type} (q : Request α) : Prop :=
  ∃ x events, q.run = ok x ∧ LimbWrites 65536 events ∧ events.length ≤ q.count ∧
    LimbResult q.checked x events

private theorem digit_stored (x : U32) : (Request.small x).Stored := by
  obtain ⟨z,_,_,run⟩ := small_checked x
  have call := run.direct
  refine ⟨z,_,?_,?_,fresh_length _ ,run⟩
  · simp only [Request.run,math.naturals.small,call,bind_ok,uncurry,math.naturals.direct]
  · exact .copy (by split <;> decide)

theorem Request.stored {α : Type} {q : Request α} (size : q.Sized) : q.Stored := by
  have room := usize_large
  cases q with
  | zero =>
    refine ⟨_,[],rfl,.empty,le_rfl,?_⟩
    intro M trace slot state prior fresh live
    rw [List.append_nil]
    exact CopyTrace.done _ live
  | one => exact digit_stored 1#u32
  | small x => exact digit_stored x
  | from_u64 x =>
    obtain ⟨r,_,_,len,run⟩ := from_u64_checked x
    have call := run.direct
    refine ⟨r,_,?_,.work len (by decide),limb_length _ _,run⟩
    simp only [Request.run,math.naturals.from_u64,call,bind_ok,uncurry,math.naturals.direct]
  | clone a =>
    change LimbsWithin 65000 a at size
    refine ⟨a,_,?_,.copy (size.length.trans (by decide)),fresh_length _,copy_checked a⟩
    obtain ⟨r,call,rfl⟩ := spec_imp_exists (natural_clone a)
    exact call
  | unit count =>
    obtain ⟨r,_,_,run⟩ := unit_checked count size
    have call := run.direct
    change count.val < 65536 at size
    refine ⟨r,_,?_,.copy size,fresh_length _,run⟩
    simp only [Request.run,math.naturals.unit,call,bind_ok,uncurry,math.naturals.direct]
  | powerOfTwo bits =>
    obtain ⟨r,_,_,run⟩ := power_of_two_checked bits size
    have call := run.direct
    change bits.val < 65536 at size
    refine ⟨r,_,?_,.copy (show bits.val / 32 + 1 ≤ 65536 by omega),fresh_length _,run⟩
    simp only [Request.run,math.naturals.power_of_two,call,bind_ok,uncurry,math.naturals.direct]
  | without a n =>
    obtain ⟨r,_,_,len,run⟩ := without_checked a n
    have call := run.direct
    change a.limbs.val.length ≤ 65536 at size
    refine ⟨r,_,?_,.work len (by omega),limb_length _ _,run⟩
    simp only [Request.run,math.naturals.without,call,bind_ok,uncurry,math.naturals.direct]
  | difference a b =>
    obtain ⟨ha,hb,len⟩ := size
    obtain ⟨r,_,_,_,writes,few,run⟩ := difference_checked ha hb
    have call := run.direct
    refine ⟨r,_,?_,wider_limbs len writes,few,run⟩
    simp only [Request.run,math.naturals.difference,call,bind_ok,uncurry,math.naturals.direct]
  | add a b =>
    obtain ⟨ha,hb⟩ := size
    obtain ⟨r,_,_,len,run⟩ := add_checked a b (by omega) (by omega)
    have call := run.direct
    refine ⟨r,_,?_,.work len (by omega),limb_length _ _,run⟩
    simp only [Request.run,math.naturals.add,call,bind_ok,uncurry,math.naturals.direct]
  | double a =>
    change a.limbs.val.length < 65536 at size
    obtain ⟨r,_,_,len,run⟩ := scale_checked a.limbs.deref 2#u32 0#u32 (by rw [deref_val]; omega)
    have call := run.direct
    refine ⟨r,_,?_,.work len (by rw [deref_val]; omega),limb_length _ _,run⟩
    simp only [Request.run,math.naturals.double,math.naturals.scale,call,bind_ok,uncurry,math.naturals.direct]
  | multiply a b =>
    obtain ⟨k,l,ha,hb,len⟩ := size
    have bound := Nat.add_le_add ha.length hb.length
    obtain ⟨r,_,_,few,run⟩ := multiply_checked a b (by omega)
    have call := run.direct
    refine ⟨r,_,?_,.work few (bound.trans len),limb_length _ _,run⟩
    simp only [Request.run,math.naturals.multiply,call,bind_ok,uncurry,math.naturals.direct]
  | divide a b =>
    obtain ⟨ha,hb,h0⟩ := size
    have len := ha.length
    obtain ⟨r,_,_,_,_,_,⟨writes,few⟩,run⟩ := divide_checked ha.wf hb h0 (by omega)
    have call := run.direct
    refine ⟨r,_,?_,wider_limbs (by omega) writes,few,run⟩
    simp only [Request.run,math.naturals.divide,call,bind_ok,uncurry]
  | power b e =>
    obtain ⟨hb,he⟩ := size
    obtain ⟨r,_,_,⟨writes,few⟩,run⟩ := power_natural_checked hb.wf he.wf
      ((Natural.lt_limit hb.wf).mp hb.length) ((Natural.lt_limit he.wf).mp he.length)
    have call := run.direct
    refine ⟨r,_,?_,wider_limbs (by decide) writes,few,run⟩
    simp only [Request.run,math.naturals.power,call,bind_ok,uncurry]
  | parts a =>
    change Operand a at size
    obtain ⟨p,_,_,few,run,store⟩ := parts_checked size.wf
    have call := run.direct
    refine ⟨p,_,?_,wider_limbs (by decide) (store size),few,run⟩
    simp only [Request.run,math.rationals.parts,call,bind_ok,uncurry]
  | ratio sign n d =>
    obtain ⟨hn,hd,h0⟩ := size
    obtain ⟨r,_,_,_,⟨writes,few⟩,run⟩ := ratio_checked sign
      (k := max n.limbs.val.length d.limbs.val.length)
      ⟨hn.wf,le_max_left ..⟩ ⟨hd.wf,le_max_right ..⟩ h0 (max_le hn.length hd.length)
    have call := run.direct
    refine ⟨r,_,?_,wider_limbs (by have := hn.length; have := hd.length; omega) writes,few,run⟩
    simp only [Request.run,math.rationals.ratio,call,bind_ok,uncurry,math.rationals.direct_ratio]
  | ratPower a e =>
    obtain ⟨ha,he,k,hk,hz⟩ := size
    obtain ⟨r,_,_,⟨writes,few⟩,run⟩ := power_checked ha he hk hz
    have call := run.direct
    refine ⟨r,_,?_,wider_limbs (by decide) writes,?_,run⟩
    · simp only [Request.run,math.rationals.power,call,bind_ok,uncurry,math.rationals.direct_exact]
    · simpa [Request.count,hk] using few
  | whole sign n =>
    obtain ⟨r,_,_,run⟩ := whole_checked sign size
    have call := run.direct
    refine ⟨r,_,?_,.copy (show 1 ≤ 65536 by decide),fresh_length _,run⟩
    simp only [Request.run,math.rationals.whole,call,bind_ok,uncurry,math.rationals.direct_ratio]

end Lemma.Proofs.Approximate
