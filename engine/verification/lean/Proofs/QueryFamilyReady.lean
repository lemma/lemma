module
public import Proofs.QueryFamilyElems
public import Proofs.QuerySimGiven3

/-! A ready element of a good
place is rigid or an instance, so it is consumed only through its forced value.

- `fam_ready_kind`: `ElemFrom ρ (.ready x)` at a good `ρ` gives `x.Rigid ∨ ∃ r, x = .inst r`.
- `element_ready_rigid`: `MayOut.element` of a ready rigid element is `MayOut.unknown`.
- `pick_ready_rigid`: `MayOut.pick` of a ready rigid element is `MayOut.pickFree`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Family

open QueryTwo Rank

variable {w : Late.World} {A : Annotations}

/-- A ready element of a good place is rigid or an instance (the last row). -/
theorem fam_ready_kind (F : FamWorld w A) {ρ : Place} (hg : Late.GoodP w A ρ) {x : Value}
    (h : Late.ElemFrom w ρ (.ready x)) : x.Rigid ∨ ∃ r, x = .inst r := by
  by_cases hs : ρ.expr.IsSizeOf
  · obtain ⟨m, u, he⟩ := RKA.sizeOf_of hs
    obtain ⟨Φ, e⟩ := ρ
    simp only at he
    subst he
    cases h with
    | list hm hv ht =>
      exact absurd hv (by
        rw [(QuerySimGiven.mayOut_sizeOf_scalar (hm.sound F.sound) _ rfl : Value.Rigid _).asList_none]
        simp)
    | pass _ hf _ => simp [Place.Flows] at hf
    | picked hx => simp [Expr.picksFrom?] at hx
    | latePicked _ hx => simp [Expr.picksFrom?] at hx
  · obtain ⟨d, Γ, a, hP⟩ := good_placeTyW hg
    obtain ⟨T, hTy⟩ := infra.occTyped w.ctx A d Γ ρ.expr a F.hyp.setup hP.1 hs
    have hE := TS.elemFrom_ok F.hyp (h.sound F.sound) d Γ a hP T hTy
    cases T with
    | elem E => exact hE.elim
    | list E =>
      cases hE with
      | ready hv =>
        cases hv with
        | scalar ho => exact Or.inl (TS.ofElem_rigid _ _ ho)
        | inst => exact Or.inr ⟨_, rfl⟩
        | row => exact Or.inr ⟨_, rfl⟩
    | keyed S ps =>
      cases hE with
      | ready hv =>
        cases hv with
        | scalar ho => exact Or.inl (TS.ofElem_rigid _ _ ho)
        | inst => exact Or.inr ⟨_, rfl⟩

/-- `MayOut.element` of a ready rigid element gives what `MayOut.unknown` gives. -/
theorem element_ready_rigid {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr} {x : Value}
    {o : Outcome} (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) (hx : x.Rigid)
    (ho : Late.ForceOut w (.ready x) o) :
    Place.IsElement ⟨Φ, .binder k⟩ ∧ ∀ v, o = .val v → v.Rigid := by
  refine ⟨⟨k, rfl, ?_⟩, ?_⟩
  · simp [Frame.positions, List.getElem?_map, hk]
  · cases ho
    intro v hv
    cases hv
    exact hx

/-- `MayOut.pick` of a ready rigid element gives what `MayOut.pickFree` gives. -/
theorem pick_ready_rigid {x : Value} {o : Outcome} (hx : x.Rigid) (ho : Late.ForceOut w (.ready x) o) :
    ∀ v, o = .val v → v.Rigid := by
  cases ho
  intro v hv
  cases hv
  exact hx

end Family

end QueryDepthW

end Lemma.Ir
