module
public import Proofs.Query.RustSearchTotalBase

/-! Part C7a of goal 5 (`SearchTotal`), continued: the step over a memo that has an outcome at every
place (`Total`) for `and`, `or`, `choose`, `append`, `top`, the size of a unit, a `given`, `first`
and `last`.

`and` and `or` read any outcomes; `choose` needs only that its conditions hold booleans (`hB`), which
a memo of witnesses of the mode `cond` has; a `given` needs of the memo the outcomes of the walk to the
instance at a path (`WalkRules`) and positive sizes (`SizeMemo`). Each is the step of `Progress*.lean`
(`stepG_*`) over what a total memo gives it. -/

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open Classical Lemma.Link

variable {w : World} {A : Annotations} {L : Limits}

/-! ## `and`, `or`, `choose` and `append` -/

theorem total_andOr {M : Memo} (htot : Total M) {Φ : Frame} {e : Expr}
    (he : (∃ es, e = .and es) ∨ ∃ es, e = .or es) : ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  obtain ⟨rs, o, h, -⟩ := stepG_andOr (c := w.ctx) (Rd := fun _ => True) he fun p _ =>
    ⟨trivial, htot ⟨Φ, p⟩⟩
  exact ⟨rs, o, h⟩

/-- `choose`: its conditions hold booleans in the memo (`hB`); its branches and default may hold
anything. -/
theorem total_choose {M : Memo} (htot : Total M) {Φ : Frame} {dd : Expr} {bs : List (Expr × Expr)}
    {ty : Ty} (hB : ∀ b ∈ bs, ∀ v, M ⟨Φ, b.1⟩ = some (.val v) → ∃ x : Bool, v = .bool x) :
    ∃ rs o, Step w.ctx M ⟨Φ, .choose dd bs ty⟩ rs o := by
  obtain ⟨rs, o, h, -⟩ := stepG_choose (c := w.ctx) (Rd := fun _ => True) (ty := ty)
    (fun p _ => ⟨trivial, htot ⟨Φ, p⟩⟩) hB
  exact ⟨rs, o, h⟩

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
  have G := worldReads H htot hM (fun _ _ he => by cases he) (fun _ he => by cases he) hP
    (by simp [Expr.IsSizeOf])
  obtain ⟨rs, o, h, -⟩ := stepG_logic G trivial
  exact ⟨rs, o, h⟩

/-! ## `top` -/

theorem total_top (H : Hyp w A L) {M : Memo} (htot : Total M) (hM : MemoTyW w.ctx.prog A M)
    {Φ : Frame} {l n : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .top l n⟩ d Γ ns a) :
    ∃ rs o, Step w.ctx M ⟨Φ, .top l n⟩ rs o := by
  have G := worldReads H htot hM (fun _ _ he => by cases he) (fun _ he => by cases he) hP
    (by simp [Expr.IsSizeOf])
  obtain ⟨rs, o, h, -⟩ := stepG_seek G trivial
  exact ⟨rs, o, h⟩

/-! ## The size of a unit -/

/-- The place of the size of a unit in the frame of sizes of an instance whose table has the unit: the
memo holds numbers at the expressions of sizes (`hnum`). -/
theorem total_sizeOf {M : Memo} (htot : Total M) {j : Instance} {m u : Nat}
    (hsz : ∃ (D : Definition) (e : Expr), w.ctx.prog.definitions[j.definition]? = some D ∧
      D.size m u = some e)
    (hnum : ∀ (D : Definition) (e : Expr), w.ctx.prog.definitions[j.definition]? = some D →
      D.size m u = some e → ∀ v, M ⟨j.sizeFrame, e⟩ = some (.val v) → ∃ q, numOf v = some q) :
    ∃ rs o, Step w.ctx M ⟨j.sizeFrame, .sizeOf m u⟩ rs o := by
  obtain ⟨rs, o, h, -⟩ := stepG_sizeOf (Rd := fun _ => True) hsz fun D e hD he => by
    obtain ⟨oe, hoe⟩ := htot ⟨j.sizeFrame, e⟩
    exact ⟨trivial, oe, hoe, fun v hv => hnum D e hD he v (by rw [hoe, hv])⟩
  exact ⟨rs, o, h⟩

/-! ## A `given` -/

/-- **A total memo with positive sizes and the walk gives the step of a well-typed `given` what it
reads.** -/
theorem worldGivenReads (H : Hyp w A L) {M : Memo} (htot : Total M) (hsize : SizeMemo M)
    (hW : WalkRules w.ctx M) {Φ : Frame} {l : Nat} {fb : Option Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, .given l fb⟩ d Γ ns a) :
    GivenReads w.ctx M (fun _ => True) Φ l fb := by
  obtain ⟨-, -, -, hd, D, m, hD, hmem, -, -⟩ := GivenP.given_ctx H hP
  subst hd
  refine ⟨⟨D, m, hD, hmem⟩, fun _ _ _ => ⟨trivial, htot _⟩, fun _ _ _ _ => ⟨trivial, htot _⟩, ?_⟩
  intro rv D' m' _ _ _ _
  let Pf : Key → Prop := fun _ => True
  let SzD : Key → Nat → Nat → Prop := fun _ _ _ => True
  have hsz : SizesDefinedOn w.ctx M Φ.instance.definition l SzD := by
    intro q j rs m'' u dd e' _ _ _ _ _
    obtain ⟨o, ho⟩ := htot ⟨j.sizeFrame, .sizeOf m'' u⟩
    exact ⟨o, ho, fun v hv => hsize _ _ _ _ (by rw [ho, hv])⟩
  obtain ⟨rr, o, hrs⟩ := readsSup_exists' H.setup hW Pf (fun _ _ _ => trivial) SzD
    (fun _ _ _ _ _ _ _ _ _ _ => htot _) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => htot _) Φ Φ.instance l
    m'.ty hsz (sizeOf rv + 1) rv m'.ty (Nat.lt_succ_self _) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)
  exact ⟨rr, o, hrs, fun _ _ => trivial⟩

theorem total_given (H : Hyp w A L) {M : Memo} (htot : Total M) (hsize : SizeMemo M)
    (hW : WalkRules w.ctx M) {Φ : Frame} {l : Nat} {fb : Option Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, .given l fb⟩ d Γ ns a) :
    ∃ rs o, Step w.ctx M ⟨Φ, .given l fb⟩ rs o := by
  obtain ⟨rs, o, h, -⟩ := stepG_given (worldGivenReads H htot hsize hW hP)
  exact ⟨rs, o, h⟩

/-! ## `first` and `last` -/

theorem total_end (H : Hyp w A L) {M : Memo} (htot : Total M) (hM : MemoTyW w.ctx.prog A M)
    {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a) (he : (∃ l, e = .first l) ∨ ∃ l, e = .last l) :
    ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  have G := worldReads H htot hM
    (fun _ _ h' => by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h')
    (fun _ h' => by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases h') hP
    (by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Expr.IsSizeOf])
  obtain ⟨rs, o, h, -⟩ := stepG_seek G (by rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial)
  exact ⟨rs, o, h⟩

end Lemma.Ir.QueryDepthW.TS
