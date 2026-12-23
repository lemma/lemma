module
public import Proofs.QueryRankStepGivenSup
public import Proofs.Common

/-! The `given` and path group (prefix `RKP`): the rule of a `given` (`Step.givenBound`,
`givenSupplied`, `givenFallback`, `givenPresent`), the rules `AStep.supplied` and
`AStep.openReads`, and `MayRead'.supplied`. What a good `given` reads is good and below it: the
argument has a lower rank or row measure and the fallback has a lower rank, the places read on the way to a unit
are leaves, and the `given` that reads them is none, as its type names a unit; the size of a unit has
the rank of the unit, below the member (`Shape.amount`). Its values are below it: rigid values,
lists of them, and rows with owner arguments. The instances at paths and the
units that the world reads are in `QueryRankWorldPath`. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations}

/-! ## Helpers -/

/-- A path below the path of a good instance is at the rows that a request may yet give only in a
world whose requests may give rows, when what follows the path of the instance does not start
there. -/
theorem RKP.goodI_zero_append {i : Instance} (h : GoodI w A i) {q : Key}
    (hq : q.head? ≠ some (.position 0)) :
    (i.path ++ q).head? = some (.position 0) → w.Rows := by
  cases h with
  | @mk d p args _ hz _ _ =>
    cases p with
    | nil => intro h0; exact absurd (by simpa [Instance.path] using h0) hq
    | cons a t => intro h0; exact hz (by simpa [Instance.path] using h0)

/-- A `given` that is a leaf: no argument binds it, its type is a list of rows or instances, and the
request gives its rows or it has no fallback. -/
theorem RKP.leaf_given {Φ : Frame} {l : Nat} {fb : Option Expr} (h : LeafW w ⟨Φ, .given l fb⟩) :
    Φ.instance.argument l = none ∧ ∃ (D : Definition) (m : MemberDecl) (dd : Nat),
      w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
      (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧
      ((∃ n, w.ctx.req (Φ.keyOf l) = some (.rows n)) ∨ fb = none) := by
  rcases h with ⟨f, n, args, h0⟩ | ⟨l', fb', D, m, dd, h0, hb, hD, hm, hty, hrq⟩
  · cases h0
  · simp only [Expr.given.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    exact ⟨hb, D, m, dd, hD, hm, hty, hrq⟩

/-- Every tied occurrence of the size of a unit has the rank of the unit. -/
theorem RKP.tiedW_sizeOf {Φ : Frame} {m u r l : Nat} (h : TiedW w A ⟨Φ, .sizeOf m u⟩ r l) :
    r = A.unitRank Φ.instance.definition m u := by
  obtain ⟨d, Γ, ops, a, -, -, -, hm⟩ := h
  exact hm.1

/-- What reading a unit that a value of the shape of a good `given` names reads is good and below it. -/
theorem RKP.unit_lt (H : TS.Hyp w A) {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
    {m : MemberDecl} {rv : ReqVal} {f : Key × Nat × Nat × Int} {rs : List Place}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hsh : Shape w.ctx Φ.instance.definition l m.ty rv) (hf : rv.Names f)
    (huR : RKP.Unit w A f rs) (hg : GoodP w A ⟨Φ, .given l fb⟩) {r : Place} (hr : r ∈ rs) :
    GoodP w A r ∧ μ w A r < μ w A ⟨Φ, .given l fb⟩ := by
  obtain ⟨⟨dd, e, hs, he, hlt⟩, hnt⟩ := RKP.shape_names hsh hf
  have hnl : ¬ LeafW w ⟨Φ, .given l fb⟩ := by
    intro hL
    obtain ⟨-, D', m', dd', hD', hm', hty, -⟩ := RKP.leaf_given hL
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    rcases hty with h0 | h0
    · exact (hnt dd').1 h0
    · exact (hnt dd').2 h0
  obtain ⟨hgr, hk⟩ := huR dd e hs he r hr
  refine ⟨hgr, ?_⟩
  rcases hk with hL | ⟨i, hi, rfl⟩
  · exact mu_lt_leaf hL hnl
  · obtain ⟨r', l', ht⟩ := hgr.inv.1
    refine RKP.lt_given H hg hnl ht ?_
    rw [RKP.tiedW_sizeOf ht]
    have hag := H.setup.agrees
    rw [hag.1, hag.2.1] at hlt
    show A.unitRank i.definition _ _ < _
    rw [hi]
    exact hlt

/-! ## The rules of the world -/

/-- A good `given` whose value may still change, in a world that `μ` orders, has only the violation
`shape` besides the outcomes of its rule: its instance is at the site of its path, so a member of it
that a request may yet supply has no fallback and is no list (`Ren.ms_no_list`), and a value of the
shape of a list of rows or instances names no unit. -/
theorem RKP.aStep_supplied (H : RHyp w A) {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr}
    {D : Definition} {m : MemberDecl} {o : Outcome}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hs : w.Unsettled Φ l m.ty) (ho : Supplied w Φ l m.ty o) :
    RKStep w A M ⟨Φ, .given l fb⟩ [] o := by
  intro hg _
  refine ⟨fun r hr => by simp at hr, fun v hv => ?_⟩
  cases ho with
  | shape => simp [Ctx.raise] at hv
  | @rows dd hT =>
    exfalso
    rcases hs with hs | ⟨rv, f, -, hsh, hf, -⟩
    · obtain ⟨k, hk, hn, hko⟩ := H.sup Φ l hs
      have hnl := Ren.ms_no_list H.setup (Lemma.Ir.QueryDepthW.Rank.RKR.goodF_inst hg.inv.2).atSite hk hn hko D m hD hm
      rcases hT with h | h
      · exact hnl _ h
      · exact hnl _ h
    · have hnt := (RKP.shape_names hsh hf).2 dd
      rcases hT with h | h
      · exact hnt.1 h
      · exact hnt.2 h

theorem RKP.aStep_openReads (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {l : Nat}
    {fb : Option Expr} {D : Definition} {m : MemberDecl} {rv : ReqVal}
    {f : Key × Nat × Nat × Int} {rs : List Place}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hsh : Shape w.ctx Φ.instance.definition l m.ty rv) (hf : rv.Names f)
    (huR : RKP.Unit w A f rs) :
    RKStep w A M ⟨Φ, .given l fb⟩ rs (w.ctx.raise Φ (.shape m.ty)) := by
  intro hg _
  refine ⟨fun r hr => RKP.unit_lt H hD hm hsh hf huR hg hr, fun v hv => ?_⟩
  simp [Ctx.raise] at hv

theorem RKP.mayRead_supplied (H : TS.Hyp w A) {Φ : Frame} {l : Nat} {fb : Option Expr}
    {D : Definition} {m : MemberDecl} {rv : ReqVal} {f : Key × Nat × Nat × Int}
    {rs : List Place} {ρ : Place}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hsh : Shape w.ctx Φ.instance.definition l m.ty rv) (hf : rv.Names f)
    (huR : RKP.Unit w A f rs) (hρ : ρ ∈ rs) : RKRead w A ⟨Φ, .given l fb⟩ ρ :=
  fun hg => RKP.unit_lt H hD hm hsh hf huR hg hρ

/-! ## The rule of a `given` -/

theorem RKP.stepR_given (H : TS.Hyp w A) {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr}
    {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .given l fb⟩ rs o) :
    RKStep w A M ⟨Φ, .given l fb⟩ rs o := by
  intro hg hM
  cases h with
  | givenBound hb hf =>
    obtain ⟨e, Ψ, rfl, hgA, hrk⟩ := RKP.goodI_arg (Lemma.Ir.QueryDepthW.Rank.RKR.goodF_inst hg.inv.2) hb
    have hnl : ¬ LeafW w ⟨Φ, .given l fb⟩ := fun hL => by
      rw [(RKP.leaf_given hL).1] at hb
      cases hb
    have hlt := RKP.good_lt_given H hg hnl hgA hrk
    cases hf with
    | pending hMo =>
      refine ⟨fun r hr => ?_, ?_⟩
      · simp only [List.mem_singleton] at hr
        subst hr
        exact ⟨hgA, hlt⟩
      · exact ((hM _ List.mem_cons_self _ hMo).2 hgA).mono (le_of_lt hlt)
  | givenSupplied hb hD hm hreq hRS =>
    refine ⟨fun r hr => ?_, fun v hv => ?_⟩
    · have hnl : ¬ LeafW w ⟨Φ, .given l fb⟩ := fun hL => by
        obtain ⟨-, D', m', dd, hD', hm', hty, -⟩ := RKP.leaf_given hL
        rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        rw [RKP.readsSup_rowlist_nil hRS hty] at hr
        cases hr
      obtain ⟨hgr, hk⟩ := RKP.readsSup_good H hRS hM r hr
      refine ⟨hgr, ?_⟩
      rcases hk with hL | ⟨j, m', u, rfl, hlt⟩
      · exact mu_lt_leaf hL hnl
      · obtain ⟨r', l', ht⟩ := hgr.inv.1
        refine RKP.lt_given H hg hnl ht ?_
        rw [RKP.tiedW_sizeOf ht]
        exact hlt
    · rcases QuerySimGiven.ReadsSup.out_cases hRS hv with hs0 | ⟨ts, rfl, hts⟩ |
        ⟨n, dd, rfl, hT, rfl⟩
      · exact goodV_rigid hs0
      · refine GoodV.list fun t ht => ?_
        obtain ⟨x, rfl, hx⟩ := hts t ht
        exact GoodT.ready (goodV_rigid hx)
      · refine GoodV.list fun t ht => ?_
        simp only [QuerySimGiven.rowsOf, List.mem_map, List.mem_range] at ht
        obtain ⟨k, hk, rfl⟩ := ht
        have hi := RKR.goodF_inst hg.inv.2
        rw [RecursiveRows.row_instance_eq hD hm]
        refine GoodT.ready (GoodV.inst (GoodI.mk ?_
          (RKP.goodI_zero_append hi (by simp))
          (Ren.ms_row hi.atSite hD hm hT (k + 1)) ?_))
        · exact (Ctx.Intake.rows_le H.setup.intake hreq).trans (Nat.le_add_right _ _)
        intro a ha
        obtain ⟨⟨x, y⟩, mem, eq⟩ := List.mem_filterMap.mp ha
        obtain ⟨_, _, valid⟩ := RecursiveRows.assignments_of_capture H.setup.structural hD hm hT mem
        obtain ⟨_, _, src, _, _, hs, _, _, jump⟩ := valid.2 _ mem
        simp only [hs, Option.map_some, Option.some.injEq] at eq
        subst a
        obtain ⟨_, _, ht⟩ := hg.inv.1
        obtain ⟨_, _, _, _, _, _, hFT, _⟩ := tiedW_inv (by simp) ht
        obtain ⟨-, hiT, -, -⟩ := TS.frameW_inv hFT
        obtain ⟨hgm, htm⟩ := member_good H hi hiT hD hs
        refine GoodA.mk hgm ?_
        have le := rankW_le htm
        rcases jump with strict | ⟨same, _, eq, up⟩
        · exact Or.inl (lt_of_le_of_lt le strict)
        · subst dd
          change (A.member Φ.instance.definition y).rank = (A.member Φ.instance.definition x).rank at eq
          rcases le.eq_or_lt with same | lower
          · refine Or.inr ⟨same.trans eq, ?_⟩
            have nd := RecursiveRows.no_descent hD up
            change ¬ w.ctx.Descends A Φ.instance.definition (A.member Φ.instance.definition y).rank at nd
            change w.rowsAt A (A.member Φ.instance.definition x).rank Φ.instance.definition Φ.instance.path <
              w.rowsAt A (A.member Φ.instance.definition x).rank Φ.instance.definition
                (Φ.instance.path ++ [.label l, .position (k + 1)])
            simp only [← eq, World.rowsAt, nd, ↓reduceIte, QueryFinitePattern.finP_rows_row]
            omega
          · exact Or.inl (lower.trans_eq eq)
  | @givenFallback _ _ e o hb hreq hM' =>
    have hnl : ¬ LeafW w ⟨Φ, .given l (some e)⟩ := fun hL => by
      obtain ⟨-, -, -, -, -, -, -, hrq⟩ := RKP.leaf_given hL
      rcases hrq with ⟨n, hn⟩ | h0
      · have h1 : w.ctx.req (Φ.keyOf l) = none := hreq
        rw [hn] at h1
        cases h1
      · cases h0
    obtain ⟨hgf, hlt⟩ := RKP.fallback_lt H hg hnl
    refine ⟨fun r hr => ?_, ?_⟩
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨hgf, hlt⟩
    · exact ((hM _ List.mem_cons_self _ hM').2 hgf).mono (le_of_lt hlt)
  | givenPresent hb hreq =>
    refine ⟨fun r hr => by simp at hr, fun v hv => ?_⟩
    simp [Ctx.raise] at hv

end Rank

end QueryDepthW

end Lemma.Ir
