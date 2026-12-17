module
public import Proofs.TypeSound.Main5

/-! The order of ranges (`RangeOrder`): every range that a
reachable place yields, and every ready range that a list it yields holds, has its ends in order.
It follows from type soundness: the ends of a range of a type are in order. -/

@[expose] public section

namespace Lemma.Ir

/-- A value that is a range and has a type within `n` has its ends in order. -/
theorem rangeOrder_of_valTy {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T : Ty}
    {n : Nat} (h : ValTy P A Φ v T n) {lo hi : Value} (hv : v = .range lo hi) :
    ∃ a b, scOf lo = some a ∧ scOf hi = some b ∧ (a.cmp b = some .lt ∨ a.cmp b = some .eq) := by
  cases h with
  | scalar hE =>
    subst hv
    rename_i E
    cases E <;> simp only [Value.OfElem] at hE
    case range r => exact hE.2.2
  | list => cases hv
  | keyed => cases hv
  | keyedList => cases hv
  | inst => cases hv
  | row => cases hv

/-- **The order of ranges**: the ends of every range that a reachable place yields, and of every
ready range in a list that it yields, are in order. -/
theorem rangeOrder (c : Ctx) (A : Annotations) (L : Limits) (es : List Entry) (hS : Setup c A L)
    (hL : SweepLaw c (c.prog.bound A L.rows) es) : RangeOrder es := by
  intro e he v hv
  have hA := hL.1
  have hsnd : SoundIn c A (Memo.ofEntries es) := by
    have := soundIn_take infra families hS hA es.length
    rwa [List.take_length] at this
  rcases framed_all hS hL e he with ⟨d, Γ, a, ns, hF, hocc, T0, ht0⟩ | ⟨m, u, j, hp, hj⟩
  swap
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hstep := hA.2 i es[i] (List.getElem?_eq_getElem hi)
    rw [hp] at hstep
    generalize es[i].reads = rs at hstep
    generalize es[i].outcome = o at hstep hv
    cases hstep with
    | sizeOf hΦ hD hsz h ho =>
      subst hv
      obtain ⟨q, hq, -⟩ := sizeOut_val ho
      refine ⟨fun lo hi' h => ?_, fun ts t lo hi' hl => ?_⟩
      · subst h
        simp [Value.magnitude, Value.countMagnitude] at hq
      · subst hl
        simp [Value.magnitude, Value.countMagnitude] at hq
  have hty : ValTy c.prog A e.place.frame v T0 a.length := by
    have := hsnd _ _ (Memo.ofEntries_of_mem hA.1 he) d Γ a ns T0 hF hocc ht0
    rw [hv] at this
    exact this
  refine ⟨fun lo hi h => rangeOrder_of_valTy hty h, ?_⟩
  intro ts t lo hi hl ht htr
  subst hl htr
  cases hty with
  | list _ hts =>
    cases hts _ ht with
    | ready h => exact rangeOrder_of_valTy h rfl
  | scalar h => simp [Value.OfElem] at h

end Lemma.Ir
