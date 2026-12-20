module
public import Proofs.QueryFamilyElems
public import Proofs.QuerySimGiven3

/-! A ready element of a good
place is rigid or an instance (`fam_ready_kind`: `ElemFrom ρ (.ready x)` at a good `ρ` gives
`x.Rigid ∨ ∃ r, x = .inst r`), so it is consumed only through its forced value. -/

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

end Family

end QueryDepthW

end Lemma.Ir
