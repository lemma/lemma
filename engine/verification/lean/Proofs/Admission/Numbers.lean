module
public import Proofs.Math.RationalsMake
public import Proofs.Heap.Bind

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.Admission

theorem checked_small {x : math.rationals.Small}
    (checked : math.rationals.is_small_exact x = ok true) : Small.Wf x := by
  unfold math.rationals.is_small_exact at checked
  split at checked
  · rename_i pos
    obtain ⟨minimum,sub,eq⟩ := spec_imp_exists (IScalar.sub_spec
      (x := (-170141183460469231731687303715884105727)#i128) (y := 1#i128) (by scalar_tac) (by scalar_tac))
    rw [sub,bind_ok] at checked
    split at checked
    · have num : x.numerator.val.natAbs < smallBound := by rw [smallBound_eq]; scalar_tac
      have den : x.denominator.val.natAbs < smallBound := by rw [smallBound_eq]; scalar_tac
      have positive : 0 < x.denominator.val := by scalar_tac
      obtain ⟨i,mag,hi⟩ := spec_imp_exists (magnitude_of_spec x.numerator num)
      obtain ⟨n,first,hn⟩ := spec_imp_exists (wide_from_u128_spec i)
      obtain ⟨d,second,hd⟩ := spec_imp_exists (wide_from_u128_spec (IScalar.hcast .U128 x.denominator))
      obtain ⟨g,common,hg⟩ := spec_imp_exists (wide_gcd_spec n d)
      simp only [mag,first,second,common,bind_ok,lift] at checked
      have test := wide_is_one_spec g
      rw [checked,spec_ok,hg,hn,hi,hd] at test
      have cast := hcast_u128 x.denominator (by omega)
      have val : (IScalar.hcast .U128 x.denominator).val = x.denominator.val.natAbs := by omega
      rw [val] at test
      exact ⟨positive,num,den,test.mp rfl⟩
    · cases ok_injective checked
  · cases ok_injective checked

open HeapSpec

theorem trimmed (a : math.naturals.Natural) :
    math.naturals.is_trimmed a ⦃ r => r = true → Natural.Wf a ⦄ := by
  unfold math.naturals.is_trimmed
  step as ⟨b,hb⟩
  split
  · rw [spec_ok]
    intro _ h
    simp_all
  · have ne : a.limbs.val ≠ [] := by simp_all
    have length := List.length_pos_of_ne_nil ne
    step as ⟨i,hi⟩
    have lt : i.val < a.limbs.val.length := by scalar_tac
    step as ⟨x,hx⟩
    subst x
    intro nonzero h
    rw [List.getLast_eq_getElem]
    have pos : i.val = a.limbs.val.length - 1 := by scalar_tac
    simp at nonzero
    have eq := List.getElem?_eq_getElem lt
    rw [show a.limbs.val[a.limbs.val.length - 1] = a.limbs.val[i.val] from by
      apply Option.some.inj
      rw [← eq, pos, List.getElem?_eq_getElem (by omega)]]
    scalar_tac

theorem large_tag (a : math.rationals.Parts)
    (n : Natural.Wf a.numerator) (d : Natural.Wf a.denominator)
    (call : math.rationals.is_large a = ok true) :
    ¬ (Natural.value a.numerator < smallBound ∧ Natural.value a.denominator < smallBound) := by
  obtain ⟨x,first,hx⟩ := spec_imp_exists (below_top_spec n)
  obtain ⟨y,second,hy⟩ := spec_imp_exists (below_top_spec d)
  rintro ⟨num,den⟩
  unfold math.rationals.is_large at call
  simp [first,second,hx.mpr num,hy.mpr den,bind_ok,ok.injEq] at call


theorem valid_large {a : math.rationals.Parts}
    (call : plan.admission.number (.Large a) = ok true) :
    Natural.Wf a.numerator ∧ Natural.Wf a.denominator ∧ 0 < Natural.value a.denominator ∧
    (a.negative = true → Natural.value a.numerator ≠ 0) ∧
    (¬ (Natural.value a.numerator < smallBound ∧ Natural.value a.denominator < smallBound)) ∧
    plan.admission.fits (alloc.vec.Vec.deref a.numerator.limbs) = ok true ∧
    plan.admission.fits (alloc.vec.Vec.deref a.denominator.limbs) = ok true := by
  simp only [plan.admission.number] at call
  obtain ⟨b,zero,rest⟩ := (bind_eq_ok ..).mp call
  cases b with
  | true => cases ok_injective rest
  | false =>
    simp only [Bool.false_eq_true,ite_false] at rest
    obtain ⟨n,nt,hn⟩ := spec_imp_exists (trimmed a.numerator)
    obtain ⟨d,dt,hd⟩ := spec_imp_exists (trimmed a.denominator)
    rw [nt,bind_ok] at rest
    cases n with
    | false => cases ok_injective rest
    | true =>
      simp only [ite_true,dt,bind_ok] at rest
      cases d with
      | false => cases ok_injective rest
      | true =>
        have num := hn rfl
        have den := hd rfl
        have pos := is_zero_spec den
        rw [zero,spec_ok] at pos
        refine ⟨num,den,Nat.pos_of_ne_zero (fun h => Bool.false_ne_true (pos.mpr h)),?_⟩
        obtain ⟨neg,sign,hs⟩ := spec_imp_exists (is_zero_spec num)
        simp only [ite_true,sign,bind_ok] at rest
        split at rest
        · cases neg with
          | true => cases ok_injective rest
          | false =>
            simp only [Bool.false_eq_true,ite_false] at rest
            obtain ⟨x,tag,endCheck⟩ := (bind_eq_ok ..).mp rest
            cases x with
            | false => cases ok_injective endCheck
            | true =>
              refine ⟨fun _ h => Bool.false_ne_true (hs.mpr h),large_tag a num den tag,?_⟩
              obtain ⟨b,first,last⟩ := (bind_eq_ok ..).mp endCheck
              cases b with
              | false => cases ok_injective last
              | true => exact ⟨first,last⟩
        · rename_i h
          obtain ⟨x,tag,endCheck⟩ := (bind_eq_ok ..).mp rest
          cases x with
          | false => cases ok_injective endCheck
          | true =>
            refine ⟨fun yes => (h yes).elim,large_tag a num den tag,?_⟩
            obtain ⟨b,first,last⟩ := (bind_eq_ok ..).mp endCheck
            cases b with
            | false => cases ok_injective last
            | true => exact ⟨first,last⟩

end Lemma.Link.Admission
