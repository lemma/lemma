module
public import Proofs.Plan.MeasuresWide2
public import Proofs.Plan.MeasuresWide7

/-! Package PM-B: the wide arithmetic of `engine/src/core/plan/measures.rs` (`Wide`, `wide_of`,
`wide_is_zero`, `wide_dim_same`, `narrow_dim`, `wide_dim_axpy`). The proofs live in
`Proofs/Plan/MeasuresWide1.lean` to `MeasuresWide7.lean`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Meas

@[step]
theorem wide_of_spec (x : I64) :
    plan.measures.wide_of x ⦃ w => Natural.Wf w.magnitude ∧ wint w = x.val ⦄ :=
  wide_of_proof x

@[step]
theorem wide_is_zero_spec (a : plan.measures.Wide) (ha : Natural.Wf a.magnitude) :
    plan.measures.wide_is_zero a ⦃ b => b = true ↔ wint a = 0 ⦄ :=
  wide_is_zero_proof a ha

/-- `wide_dim_same` is true only for lists with the same measures and the same exponents. -/
@[step]
theorem wide_dim_same_spec (a b : Slice (Usize × plan.measures.Wide))
    (ha : ∀ p ∈ a.val, Natural.Wf p.2.magnitude) (hb : ∀ p ∈ b.val, Natural.Wf p.2.magnitude) :
    plan.measures.wide_dim_same a b ⦃ r => r = true →
      a.val.map (fun p => (p.1.val, wint p.2)) = b.val.map (fun p => (p.1.val, wint p.2)) ⦄ :=
  wide_dim_same_proof a b ha hb

/-- `narrow_dim` gives the same entries as `i64` when every exponent is one, and otherwise some
exponent is not. Every exponent is below `2^(2^39)` so that its limbs fit the platform. -/
@[step]
theorem narrow_dim_spec (hp : Lemma.Ir.Platform64) (a : Slice (Usize × plan.measures.Wide))
    (ha : ∀ p ∈ a.val, Natural.Wf p.2.magnitude)
    (hs : ∀ p ∈ a.val, Small (Natural.value p.2.magnitude)) :
    plan.measures.narrow_dim a ⦃ o => match o with
      | some v => List.Forall₂ (fun (p : Usize × plan.measures.Wide) (q : Usize × I64) =>
          q.1 = p.1 ∧ q.2.val = wint p.2) a.val v.val
      | none => ∃ p ∈ a.val, ¬ (-(2 ^ 63 : Int) ≤ wint p.2 ∧ wint p.2 < 2 ^ 63) ⦄ :=
  narrow_dim_proof hp a ha hs

/-- `d + k • e` of two well formed lists (`n < 2^32` measures, entries within the bounds). -/
@[step]
theorem wide_dim_axpy_spec (d e : Slice (Usize × plan.measures.Wide)) (k : plan.measures.Wide)
    (hp : Lemma.Ir.Platform64) (n Bd Be K : Nat) (hn : n ≤ 2 ^ 32) (hd : WDimOk n Bd d.val) (he : WDimOk n Be e.val)
    (hk : Natural.Wf k.magnitude) (hK : (wint k).natAbs ≤ K) (hsd : Small Bd) (hsk : Small K)
    (hse : Small Be) (hs : Small (Bd + K * Be)) :
    plan.measures.wide_dim_axpy d k e ⦃ out =>
      WDimOk n (Bd + K * Be) out.val ∧ ∀ m, wval out.val m = wval d.val m + wint k * wval e.val m ⦄ :=
  wide_dim_axpy_proof d e k hp n Bd Be K hn hd he hk hK hsd hsk hse hs

end Lemma.Link.Meas
