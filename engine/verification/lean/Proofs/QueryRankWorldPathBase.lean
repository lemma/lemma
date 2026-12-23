module
public import Proofs.QueryRankWorldBase
public import Proofs.QueryStepFacts
public import Proofs.RankFields2
public import Proofs.Steps.GivenPathReadSite
public import Proofs.SiteInv

/-! The `given` and path group (prefix `RKP`),
the facts it starts from: the arguments of a good instance, the fallback and the size of a unit
below a `given`, the sites of the prefixes of a path, the units that a supplied value names, and
the places of applications. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-! ## Arguments -/

theorem RKP.argument_mem {i : Instance} {l : Nat} {t : Thunk} (h : i.argument l = some t) :
    (l, t) ∈ i.arguments := by
  unfold Instance.argument at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have hxm := List.mem_of_find?_eq_some hx
  have hxl : x.1 = l := by simpa using List.find?_some hx
  rw [← hxl]
  exact hxm

/-- The argument that binds a member of a good instance is a good place below the member. -/
theorem RKP.goodI_arg {i : Instance} {l : Nat} {t : Thunk} (hi : GoodI w A i)
    (h : i.argument l = some t) :
    ∃ e Ψ, t = .pending e Ψ ∧ GoodP w A ⟨Ψ, e⟩ ∧ w.argumentBelow A ⟨Ψ, e⟩ i.definition i.path (A.member i.definition l).rank := by
  have hm := RKP.argument_mem h
  cases hi with
  | mk hr _ _ ha =>
    have hx := ha _ hm
    cases hx with
    | mk hg hrk => exact ⟨_, _, rfl, hg, hrk⟩

/-! ## Below a `given` -/

/-- A place tied below every tied occurrence of a `given`'s member rank is below the `given`. -/
theorem RKP.lt_given (H : TS.Hyp w A) {Φ : Frame} {l : Nat} {fb : Option Expr} {ρ : Place}
    (hg : GoodP w A ⟨Φ, .given l fb⟩) (hnl : ¬ LeafW w ⟨Φ, .given l fb⟩) {r' l' : Nat}
    (ht : TiedW w A ρ r' l') (hlt : r' < (A.member Φ.instance.definition l).rank) :
    μ w A ρ < μ w A ⟨Φ, .given l fb⟩ := by
  refine mu_lt hg.inv.1 hnl fun r l0 h => ?_
  obtain ⟨h1, -⟩ := tiedW_given H h
  exact ⟨r', l', ht, Or.inl (by rw [h1]; exact hlt)⟩

/-- A good place whose rank is below the member of a `given` is below it. -/
theorem RKP.good_lt_given (H : TS.Hyp w A) {Φ : Frame} {l : Nat} {fb : Option Expr} {ρ : Place}
    (hg : GoodP w A ⟨Φ, .given l fb⟩) (hnl : ¬ LeafW w ⟨Φ, .given l fb⟩) (hρ : GoodP w A ρ)
    (hlt : w.argumentBelow A ρ Φ.instance.definition Φ.instance.path (A.member Φ.instance.definition l).rank) :
    μ w A ρ < μ w A ⟨Φ, .given l fb⟩ := by
  refine mu_lt hg.inv.1 hnl fun r l0 h => ?_
  obtain ⟨h1, -⟩ := tiedW_given H h
  refine ⟨_, _, tiedW_least hρ.inv.1, ?_⟩
  rw [h1]
  exact hlt.imp_right Or.inl

/-- The fallback of a good `given` is good and below it, when the `given` is no leaf. -/
theorem RKP.fallback_lt (H : TS.Hyp w A) {Φ : Frame} {l : Nat} {f : Expr}
    (hg : GoodP w A ⟨Φ, .given l (some f)⟩) (hnl : ¬ LeafW w ⟨Φ, .given l (some f)⟩) :
    GoodP w A ⟨Φ, f⟩ ∧ μ w A ⟨Φ, f⟩ < μ w A ⟨Φ, .given l (some f)⟩ := by
  have hR := H.setup.planned.hranked
  have key : ∀ r l0, TiedW w A ⟨Φ, .given l (some f)⟩ r l0 →
      ∃ pa : Ann, TiedW w A ⟨Φ, f⟩ pa.rank pa.layer ∧ pa.rank < r := by
    intro r l0 h
    obtain ⟨d, Γ, ops, a, hd, hocc, hF, h1, -⟩ := tiedW_inv (fun m u h => by cases h) h
    have hrk := hocc.ranked hR
    cases hrk with
    | plain hpl => exact absurd hpl (by simp [Expr.Plain])
    | body ho => simp [Expr.bodyOp?] at ho
    | keyed hx => rcases hx with h | h <;> cases h
    | given hT hl hfb hfr =>
      obtain ⟨pa, hpa⟩ : ∃ pa, a.parts = [pa] := by
        simp only [Option.toList_some, List.length_singleton] at hl
        obtain ⟨pa, hpa⟩ := List.length_eq_one_iff.mp hl
        exact ⟨pa, hpa⟩
      have hmem : (f, pa) ∈ (some f).toList.zip a.parts := by simp [hpa]
      refine ⟨pa, tiedW_of (hocc.fallback_not_sizeOf H.setup.structural rfl) hd (OccR.fallback hocc hmem) hF, ?_⟩
      rw [← h1]
      exact hfb _ hmem
  obtain ⟨r, l0, h⟩ := hg.inv.1
  obtain ⟨pa, hpa, -⟩ := key r l0 h
  refine ⟨GoodP.mk ⟨_, _, hpa⟩ hg.inv.2, mu_lt ⟨r, l0, h⟩ hnl fun r l0 h => ?_⟩
  obtain ⟨pa, hpa, hlt⟩ := key r l0 h
  exact ⟨_, _, hpa, Or.inl hlt⟩

/-! ## Places of instances -/

/-- The place of the size of a unit of a good, well-typed instance whose definition has the unit is
good, tied at the rank of the unit. -/
theorem RKP.size_good {j : Instance} {m u : Nat} {D : Definition} {e : Expr} (hj : GoodI w A j)
    (hT : InstTyW w.ctx.prog A j) (hD : w.ctx.prog.definitions[j.definition]? = some D)
    (he : D.size m u = some e) :
    GoodP w A ⟨j.sizeFrame, .sizeOf m u⟩ ∧
      TiedW w A ⟨j.sizeFrame, .sizeOf m u⟩ (A.unitRank j.definition m u) 0 := by
  obtain ⟨t, htb, row, hr, h1, h2, -⟩ := Definition.size_mem he
  have hocc : OccR w.ctx.prog A j.definition ⟨j.definition, []⟩ []
      j.sizeFrame.operators j.sizeFrame.owner (.sizeOf m u) (.node 0 0 []) := by
    rw [← h1, ← h2]
    exact OccR.sizeOf hD htb hr
  have ht : TiedW w A ⟨j.sizeFrame, .sizeOf m u⟩ (A.unitRank j.definition m u) 0 :=
    ⟨j.definition, _, [], _, rfl, hocc, TS.frameW_size hT, ⟨rfl, rfl⟩⟩
  refine ⟨GoodP.mk ⟨_, _, ht⟩ ?_, ht⟩
  rcases j with ⟨d, p, args⟩
  exact GoodF.mk hj (fun k t jj op hk => by simp at hk)

/-- The place of an application of a good, well-typed instance is a good leaf. -/
theorem RKP.app_good (H : TS.Hyp w A) {i : Instance} {n : Nat} {l : Option Nat} {e : Expr}
    (hi : GoodI w A i) (hT : InstTyW w.ctx.prog A i)
    (he : w.ctx.evidence.application i.definition n = some (l, e)) :
    GoodP w A ⟨i.frameOf l, e⟩ ∧ LeafW w ⟨i.frameOf l, e⟩ := by
  obtain ⟨D, hD, r, hr, hrl, o, ho, hfl, hoe, f', args', hfa⟩ :=
    (H.setup.agrees.2.2 i.definition n l e).mp he
  have hocc := occR_of_occ H.setup.structural hD hr ho hfl
  rw [hoe, hrl] at hocc
  have ht := tiedW_of (π := ⟨i.frameOf l, e⟩) (fun m u h => by rw [hfa] at h; cases h) rfl
    hocc (TS.frameW_of hT l)
  refine ⟨GoodP.mk ⟨_, _, ht⟩ ?_, Or.inl ⟨f', n, args', hfa⟩⟩
  rcases i with ⟨d, p, args⟩
  exact GoodF.mk hi (fun k t jj op hk => by simp at hk)

end Rank

end QueryDepthW

end Lemma.Ir
