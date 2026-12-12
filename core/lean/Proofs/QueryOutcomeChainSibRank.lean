module
public import Proofs.QueryOutcomeChainSib
public import Proofs.QueryRank

/-! Part OE of goal 5, run 27, step (3): **the rank part of the check of a place** (`OutcomeSib.Rk`).

The owner pair `(i, some Y)` is read from above `κ` by rank when `κ` is not a leaf and the member `Y`
of the definition of `i`, with the rows left on the path of `i`, is below `κ` in the order of `μ`
without its binders: of a lower rank (annotation of the member), or of that rank with fewer rows left,
or with as many and a lower layer (`LtT`). It is stated on the annotation of the member, not on `μ` of
the place of the member, so that two instances with one skeleton (one definition, one path up to the
positions) have one rank part.

The rank part goes up along `μ` (`rk_up`). The reads of a name, a projection, and the key of an
element of a `unique` or `index` give it (`rk_name`, `rk_project`, `rk_key`), from `Ranked.name`,
`Ranked.project` (a row of the same rank has fewer rows left) and `Ranked.keyed`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeSib

open QueryDepthW QueryDepthW.Rank

/-- `(a, b, c)` is below `(a', b', c')` in the order of the three parts. -/
def LtT (a b c a' b' c' : Nat) : Prop :=
  a < a' ∨ (a = a' ∧ b < b') ∨ (a = a' ∧ b = b' ∧ c < c')

/-- The rows left on the path of an instance. -/
def rowsI (w : World) (i : Instance) : Nat := w.rowLimit - Key.rows i.path

/-- **The rank part**: the member `Y` of `i`, with the rows left on the path of `i`, is below the
non-leaf place `κ` in `μ` without its binders. No owner member: never. -/
def Rk (w : World) (A : Annotations) : Place → Instance → Option Nat → Prop
  | _, _, none => False
  | κ, i, some Y => ¬ LeafW w κ ∧ LtT (A.member i.definition Y).rank (rowsI w i)
      (A.member i.definition Y).layer (rankW w A κ) (rowsL w κ) (layerW w A κ)

variable {w : World} {A : Annotations} {L : Limits}

/-- **The rank part goes up along `μ`.** -/
theorem rk_up {r κ : Place} {i : Instance} {o : Option Nat} (hlt : μ w A r < μ w A κ)
    (h : Rk w A r i o) : Rk w A κ i o := by
  cases o with
  | none => exact h
  | some Y =>
    obtain ⟨hnl, hT⟩ := h
    unfold μ at hlt
    by_cases hk : LeafW w κ
    · simp [hnl, hk, Prod.Lex.toLex_lt_toLex] at hlt
    refine ⟨hk, ?_⟩
    simp only [hnl, hk, ite_false, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or,
      true_and] at hlt
    unfold LtT at hT ⊢
    unfold rowsL at hT ⊢
    omega

/-- The rank part from the tied occurrences of `κ`. -/
theorem rk_of_ties {κ : Place} {i : Instance} {Y : Nat} (hne : ∃ r l, TiedW w A κ r l)
    (hnl : ¬ LeafW w κ)
    (hb : ∀ r l, TiedW w A κ r l → LtT (A.member i.definition Y).rank (rowsI w i)
      (A.member i.definition Y).layer r (rowsL w κ) l) :
    Rk w A κ i (some Y) :=
  ⟨hnl, hb _ _ (tiedW_least hne)⟩

/-- **A name reads its member from above** (`Ranked.name`). -/
theorem rk_name (H : TS.Hyp w A L) {Φ : Frame} {l : Nat} (hg : GoodP w A ⟨Φ, .name l⟩) :
    Rk w A ⟨Φ, .name l⟩ Φ.instance (some l) := by
  have hR := H.setup.planned.haccepted.hranked
  obtain ⟨ht, -⟩ := hg.inv
  refine rk_of_ties ht (not_leaf (by simp) (by simp [Expr.IsGiven])) fun r l' h => ?_
  obtain ⟨_, _, _, _, a, hd, hocc, _, h1, h2⟩ := tiedW_inv (by simp) h
  have hb := (hocc.ranked hR).name_inv
  rw [hocc.definition, hd] at hb
  subst h1 h2
  rcases hb with hb | ⟨hb1, hb2⟩
  · exact Or.inl hb
  · exact Or.inr (Or.inr ⟨hb1, rfl, hb2⟩)

/-- **A projection reads its member from above** (`Ranked.project`; a row of the same rank has
fewer rows left). -/
theorem rk_project (H : TS.Hyp w A L) {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat}
    {ty : Ty} {j : Instance} (hg : GoodP w A ⟨Φ, .project e l ds ty⟩)
    (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j))) :
    Rk w A ⟨Φ, .project e l ds ty⟩ j (some l) := by
  have hR := H.setup.planned.haccepted.hranked
  have hpe := RKR.project_operand H hg
  have hjI : GoodI w A j := RKR.goodI_of (mayOutR H hj hpe.1 _ rfl)
  obtain ⟨ht, -⟩ := hg.inv
  have hO := TS.mayOut_ok H hj
  have hrig : ¬ (Value.inst j).Rigid := fun h0 => TS.rigid_not_inst h0 j rfl
  refine rk_of_ties ht (not_leaf (by simp) (by simp [Expr.IsGiven])) fun r l' h => ?_
  obtain ⟨d, Γ, ns, ops, a, -, hocc, hF, h1, h2⟩ := tiedW_inv (by simp) h
  have hP : PlaceTyW w.ctx.prog A ⟨Φ, .project e l ds ty⟩ d Γ ns a := ⟨hocc.toOcc, hF⟩
  obtain ⟨pa, hpa⟩ := TS.occ_part H hP.1 rfl (by simp [Expr.IsGiven])
    (show e ∈ (Expr.project e l ds ty).parts by simp [Expr.parts])
  have hPe : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns pa := ⟨hpa, hF⟩
  obtain ⟨T0, hT0⟩ := TS.typedP_of H hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | project hT1 _ _ =>
    obtain ⟨j', hj', -, S, hS, hjS⟩ := TS.outOK_elem_val hO hrig hPe hT1
    cases hj'
    simp only [Elem.instDefs, Option.some.injEq] at hS
    subst hS h1 h2
    rcases (hocc.ranked hR).project_inv _ hjS with h' | ⟨hty, h'⟩
    · exact Or.inl h'
    · have hv := hO _ rfl hrig d Γ ns pa hPe _ hty
      cases hv with
      | row _ _ hr' =>
        rcases Nat.lt_or_ge (A.member j.definition l).rank a.rank with h'' | h''
        · exact Or.inl h''
        · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
          obtain ⟨D', m', jj, -, -, -, hjeq⟩ := hr'
          have hpath : j.path = Φ.instance.path ++ [.label m'.label, .position jj] := by
            rw [hjeq]; rfl
          have hrj := RKR.goodI_rows hjI
          rw [hpath, RKR.rows_row] at hrj
          show w.rowLimit - Key.rows j.path < w.rowLimit - Key.rows Φ.instance.path
          rw [hpath, RKR.rows_row]
          omega
      | scalar h0 => exact absurd (TS.ofElem_rigid _ _ h0) hrig

/-- **A `unique` or `index` reads the key of an instance of an element of its list from above**
(`Ranked.keyed`). -/
theorem rk_key (H : TS.Hyp w A L) {Φ : Frame} {x l : Expr} {v : Value} {ts : List Thunk}
    {t : Thunk} {j : Instance} {D : Definition} {k : Nat} (hg : GoodP w A ⟨Φ, x⟩)
    (hx : x = .unique l ∨ x = .index l) (hm : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
    (ht : t ∈ ts) (hj : ForceOut w t (.val (.inst j)))
    (hD : w.ctx.prog.definitions[j.definition]? = some D) (hk : k ∈ D.key) :
    Rk w A ⟨Φ, x⟩ j (some k) := by
  have hR := H.setup.planned.haccepted.hranked
  have hte : ElemFrom w ⟨Φ, l⟩ t := .list hm hv ht
  have hop := ranked_operand H hg (Or.inr (Or.inr hx))
  have hjI : GoodI w A j := RKR.goodI_of (forceR H hj _ (elemR H hte hop.1) _ rfl)
  obtain ⟨ht0, -⟩ := hg.inv
  have hse : ∀ m u, x ≠ .sizeOf m u := by rcases hx with rfl | rfl <;> simp
  have hn : x.bodyOp? = none := by rcases hx with rfl | rfl <;> rfl
  have hgv : ¬ x.IsGiven := by rcases hx with rfl | rfl <;> simp [Expr.IsGiven]
  have hmemp : l ∈ x.parts := by rcases hx with rfl | rfl <;> simp [Expr.parts]
  refine rk_of_ties ht0 (not_leaf (by rcases hx with rfl | rfl <;> simp) hgv) fun r l' h => ?_
  obtain ⟨d, Γ, ns, ops, a, -, hocc, hF, h1, -⟩ := tiedW_inv hse h
  obtain ⟨E, s, hT, hs, hkr⟩ := (hocc.ranked hR).keyed_inv hx
  obtain ⟨pa, hpa⟩ := TS.occ_part H hocc.toOcc hn hgv hmemp
  have hel : ThunkTyW w.ctx.prog A Φ t (.elem E) 0 :=
    TS.elemFrom_ok H hte d Γ ns pa ⟨hpa, hF⟩ _ hT.1
  obtain ⟨-, hjs'⟩ :=
    TS.inst_fact (TS.forceOut_ok H hj _ rfl (fun h0 => Value.Rigid.ne_inst h0 j rfl) Φ _ 0 hel)
  subst h1
  exact Or.inl (hkr j.definition (hjs' s hs) D hD k hk)

end OutcomeSib

end Lemma.Ir
