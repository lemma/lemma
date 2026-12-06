module
public import Proofs.Query.RustSearchTotalBase

/-! Part C7a of goal 5 (`SearchTotal`), continued: the step over a memo that has an outcome at every
place (`Total`) for `and`, `or`, `choose`, `append`, `top`, the size of a unit and a `given`.

`and` and `or` read any outcomes; `choose` needs only that its conditions hold booleans (`hB`), which
a memo of witnesses of the mode `cond` has; a `given` needs of the memo the outcomes of the walk to the
instance at a path (`WalkRules`) and positive sizes (`SizeMemo`). -/

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open Classical Lemma.Link

variable {w : World} {A : Annotations} {L : Limits}

/-! ## `and`, `or`, `choose` and `append` -/

theorem total_andOr {M : Memo} (htot : Total M) {Φ : Frame} {e : Expr}
    (he : (∃ es, e = .and es) ∨ ∃ es, e = .or es) : ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  have hout : ∀ es : List Expr, ∃ out : Expr → Outcome, ∀ p ∈ es, M ⟨Φ, p⟩ = some (out p) :=
    fun _ => ⟨fun p => Classical.choose (htot ⟨Φ, p⟩), fun p _ => Classical.choose_spec (htot ⟨Φ, p⟩)⟩
  rcases he with ⟨es, rfl⟩ | ⟨es, rfl⟩
  · obtain ⟨out, hout⟩ := hout es
    obtain ⟨rs, os, hG⟩ := getJunction_exists (b := false) (out := out) es hout
    obtain ⟨o, ho⟩ := junction_isSome false os
    exact ⟨rs, o, Step.and hG ho⟩
  · obtain ⟨out, hout⟩ := hout es
    obtain ⟨rs, os, hG⟩ := getJunction_exists (b := true) (out := out) es hout
    obtain ⟨o, ho⟩ := junction_isSome true os
    exact ⟨rs, o, Step.or hG ho⟩

/-- `choose`: its conditions hold booleans in the memo (`hB`); its branches and default may hold
anything. -/
theorem total_choose {M : Memo} (htot : Total M) {Φ : Frame} {dd : Expr} {bs : List (Expr × Expr)}
    {ty : Ty} (hB : ∀ b ∈ bs, ∀ v, M ⟨Φ, b.1⟩ = some (.val v) → ∃ x : Bool, v = .bool x) :
    ∃ rs o, Step w.ctx M ⟨Φ, .choose dd bs ty⟩ rs o := by
  let out : Expr → Outcome := fun p => Classical.choose (htot ⟨Φ, p⟩)
  have hout : ∀ p, M ⟨Φ, p⟩ = some (out p) := fun p => Classical.choose_spec (htot ⟨Φ, p⟩)
  obtain ⟨rs, o, hC⟩ := chooses_exists (out := out) (hout dd) bs.reverse (by
    intro b hb'
    have hb'' := List.mem_reverse.mp hb'
    exact ⟨hout _, hout _, fun v hv => hB b hb'' v (by rw [hout, hv])⟩)
  exact ⟨rs, o, Step.choose hC⟩

/-- `hB` of `total_choose` from a memo typed at its conditions. -/
theorem choose_conds (H : Hyp w A L) {M : Memo} {Φ : Frame} {dd : Expr} {bs : List (Expr × Expr)}
    {ty : Ty} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .choose dd bs ty⟩ d Γ ns a)
    (hM : ∀ b ∈ bs, ∀ v, M ⟨Φ, b.1⟩ = some (.val v) → ∀ d' Γ' ns' a',
      PlaceTyW w.ctx.prog A ⟨Φ, b.1⟩ d' Γ' ns' a' →
      ∀ T, Typed w.ctx.prog Γ' b.1 T → ValTyW w.ctx.prog A Φ v T a'.length) :
    ∀ b ∈ bs, ∀ v, M ⟨Φ, b.1⟩ = some (.val v) → ∃ x : Bool, v = .bool x := by
  intro b hb v hv
  obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | choose hd hc hbb hw =>
    have hp : b.1 ∈ (Expr.choose dd bs ty).parts := by
      simp only [Expr.parts, List.mem_cons, List.mem_flatMap]
      exact Or.inr ⟨b, hb, Or.inl rfl⟩
    obtain ⟨pa, hpa⟩ := occ_part H hP.1 rfl (by simp [Expr.IsGiven]) hp
    have h := valTyW_ofElem (hM b hb v hv d Γ ns pa ⟨hpa, hP.2⟩ _ (hc b hb))
      (by simp [Elem.NoInstance])
    cases v <;> simp [Value.OfElem] at h
    exact ⟨_, rfl⟩

theorem total_append (H : Hyp w A L) {M : Memo} (htot : Total M) (hM : MemoTyW w.ctx.prog A M)
    {Φ : Frame} {x y : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .append x y⟩ d Γ ns a) :
    ∃ rs o, Step w.ctx M ⟨Φ, .append x y⟩ rs o := by
  obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | append ha hb hw =>
    obtain ⟨ox, hox⟩ := htot ⟨Φ, x⟩
    obtain ⟨oy, hoy⟩ := htot ⟨Φ, y⟩
    have hl : ∀ p ∈ (Expr.append x y).parts, ∀ v (E : Elem), M ⟨Φ, p⟩ = some (.val v) →
        Typed w.ctx.prog Γ p (.list E) → ∃ ts, v.asList? = some ts := by
      intro p hp v E hv hT
      obtain ⟨n, h⟩ := part_valTyW H hM hP rfl (by simp [Expr.IsGiven]) hp hv hT
      cases h with
      | list => exact ⟨_, rfl⟩
      | keyedList => exact ⟨_, rfl⟩
    obtain ⟨o, ho⟩ := strict_exists (os := [ox, oy]) (f := appendOut) (by
      intro vs hvs
      obtain ⟨va, vb, h1, h2, rfl⟩ := mapM_value_two hvs
      subst h1 h2
      obtain ⟨tx, htx⟩ := hl x (by simp [Expr.parts]) va _ hox ha
      obtain ⟨ty, hty⟩ := hl y (by simp [Expr.parts]) vb _ hoy hb
      exact ⟨.val (.list (tx ++ ty)), by simp [appendOut, htx, hty]⟩)
    exact ⟨_, o, Step.append (Gets.cons hox (Gets.cons hoy Gets.nil)) ho⟩

/-! ## `top` -/

theorem total_top (H : Hyp w A L) {M : Memo} (htot : Total M) (hM : MemoTyW w.ctx.prog A M)
    {Φ : Frame} {l n : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .top l n⟩ d Γ ns a) :
    ∃ rs o, Step w.ctx M ⟨Φ, .top l n⟩ rs o := by
  obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | top hlT hnT =>
    obtain ⟨o1, ho1⟩ := htot ⟨Φ, l⟩
    obtain ⟨o2, ho2⟩ := htot ⟨Φ, n⟩
    obtain ⟨o, ho⟩ : ∃ o, strict [o1, o2] (topOut w.ctx Φ) = some o := by
      refine strict_exists fun vs hvs => ?_
      obtain ⟨va, vb, h1, h2, rfl⟩ := mapM_value_two hvs
      subst h1 h2
      obtain ⟨k, h⟩ := part_valTyW H hM hP rfl (by simp [Expr.IsGiven])
        (by simp [Expr.parts]) ho1 hlT
      have hv := part_ofElem H hM hP rfl (by simp [Expr.IsGiven]) (by simp [Expr.parts]) ho2 hnT
        (by simp [Elem.NoInstance])
      obtain ⟨ts, hts⟩ : ∃ ts, va.asList? = some ts := by
        cases h with
        | list => exact ⟨_, rfl⟩
        | keyedList => exact ⟨_, rfl⟩
      cases vb <;> simp only [Value.OfElem] at hv
      simp only [topOut, hts, Option.map_some]
      exact ⟨_, rfl⟩
    exact ⟨_, o, Step.top (Gets.cons ho1 (Gets.cons ho2 Gets.nil)) ho⟩

/-! ## The size of a unit -/

/-- The place of the size of a unit in the frame of sizes of an instance whose table has the unit: the
memo holds numbers at the expressions of sizes (`hnum`). -/
theorem total_sizeOf {M : Memo} (htot : Total M) {j : Instance} {m u : Nat}
    (hsz : ∃ (D : Definition) (e : Expr), w.ctx.prog.definitions[j.definition]? = some D ∧
      D.size m u = some e)
    (hnum : ∀ (D : Definition) (e : Expr), w.ctx.prog.definitions[j.definition]? = some D →
      D.size m u = some e → ∀ v, M ⟨j.sizeFrame, e⟩ = some (.val v) → ∃ q, numOf v = some q) :
    ∃ rs o, Step w.ctx M ⟨j.sizeFrame, .sizeOf m u⟩ rs o := by
  obtain ⟨D, e, hD, he⟩ := hsz
  obtain ⟨oe, hoe⟩ := htot ⟨j.sizeFrame, e⟩
  obtain ⟨o, ho⟩ := sizeOut_isSome (c := w.ctx) (Φ := j.sizeFrame) (m := m) (u := u) (oe := oe)
    (fun v hv => hnum D e hD he v (by rw [hoe, hv]))
  exact ⟨_, o, Step.sizeOf rfl hD he hoe ho⟩

/-! ## A `given` -/

theorem total_given (H : Hyp w A L) {M : Memo} (htot : Total M) (hsize : SizeMemo M)
    (hW : WalkRules w.ctx M) {Φ : Frame} {l : Nat} {fb : Option Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, .given l fb⟩ d Γ ns a) :
    ∃ rs o, Step w.ctx M ⟨Φ, .given l fb⟩ rs o := by
  obtain ⟨-, -, -, hd, D, m, hD, hmem, -, -⟩ := GivenP.given_ctx H hP
  subst hd
  cases harg : Φ.instance.argument l with
  | some t =>
    cases t with
    | ready v => exact ⟨[], _, Step.givenBound harg Forces.ready⟩
    | pending e' Φ' =>
      obtain ⟨o, ho⟩ := htot ⟨Φ', e'⟩
      exact ⟨_, o, Step.givenBound harg (Forces.pending ho)⟩
  | none =>
    cases hr : w.ctx.req (Φ.instance.path ++ [.label l]) with
    | none =>
      cases fb with
      | none => exact ⟨[], _, Step.givenPresent harg hr⟩
      | some e1 =>
        obtain ⟨o, ho⟩ := htot ⟨Φ, e1⟩
        exact ⟨_, o, Step.givenFallback harg hr ho⟩
    | some rv =>
      let Pf : Key → Prop := fun _ => True
      let SzD : Key → Nat → Nat → Prop := fun _ _ _ => True
      have hsz : SizesDefinedOn w.ctx M Φ.instance.definition l SzD := by
        intro q j rs m' u dd e' _ _ _ _ _
        obtain ⟨o, ho⟩ := htot ⟨j.sizeFrame, .sizeOf m' u⟩
        exact ⟨o, ho, fun v hv => hsize _ _ _ _ (by rw [ho, hv])⟩
      obtain ⟨rr, o, hrs⟩ := readsSup_exists' H.setup hW Pf (fun _ _ _ => trivial) SzD
        (fun _ _ _ _ _ _ _ _ _ _ => htot _) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => htot _) Φ Φ.instance l
        m.ty hsz (sizeOf rv + 1) rv m.ty (Nat.lt_succ_self _) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)
      exact ⟨rr, o, Step.givenSupplied harg hD hmem hr hrs⟩

end Lemma.Ir.QueryDepthW.TS
