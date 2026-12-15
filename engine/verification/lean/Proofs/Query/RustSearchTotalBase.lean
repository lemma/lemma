module
public import Proofs.Steps.WorldSideMemo
public import Proofs.Progress

/-! Part C7a of goal 5 (`SearchTotal`): the rule of a place that is well typed in the world has a step
over a memo that has an outcome at every place and whose values are typed in the world.

Progress (`step_exists`, theorem 2) is stated for the typing of an answer (`FrameTy`, `OkO`). A place
of the world may be at the position `0`, where its frame is typed only in the world (`FrameTyW`). The
step of each family is proven once (`stepG_*` of `Proofs/Progress*.lean`), over what it reads
(`StepReads`, `GivenReads`); here a total memo typed in the world gives them (`worldReads`,
`worldGivenReads`), and the steps of the world (`total_*`) are those proofs.

This file: the world's `StepReads`, the forms that read nothing, a member, a binder, a projection, a
unit and the primitives. -/

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open Classical Lemma.Link

variable {w : World} {A : Annotations} {L : Limits}

/-- A value typed in the world by a well-formed type is of bounded dimension. -/
theorem valTyW_dimBounded {P : Program} {Φ : Frame} {v : Value} {T : Ty} {n D : Nat}
    (h : ValTyW P A Φ v T n) (hw : T.WF P D) : v.DimBounded := by
  by_cases hv : ∃ q m, v = .amt q m
  · obtain ⟨q, m, rfl⟩ := hv
    cases h with
    | scalar ho =>
      exact F1.f1_dimBounded_of_valty (A := A) (Φ := Φ) (n := 0) (ValTy.scalar ho) hw
  · cases v <;> simp_all [Value.DimBounded]

/-- A memo that has an outcome at every place. -/
def Total (M : Memo) : Prop := ∀ ρ, ∃ o, M ρ = some o

/-- The sizes of a memo are numbers greater than zero. -/
def SizeMemo (M : Memo) : Prop :=
  ∀ (Φ : Frame) (m u : Nat) (v : Value), M ⟨Φ, .sizeOf m u⟩ = some (.val v) →
    ∃ q, numOf v = some q ∧ 0 < q

/-! ## What a total memo typed in the world gives the step -/

theorem VSh.of_valTyW {P : Program} {Φ : Frame} {v : Value} {T : Ty} {n : Nat}
    (h : ValTyW P A Φ v T n) : VSh v T := by
  cases h with
  | scalar h =>
    refine ⟨fun _ => h, fun S hS => ?_⟩
    subst hS
    cases v <;> simp [Value.OfElem] at h
  | list => exact ⟨_, rfl⟩
  | keyed => exact ⟨_, rfl⟩
  | keyedList => exact ⟨_, rfl⟩
  | inst _ hs => exact ⟨fun h => absurd h (by simp [Elem.NoInstance]), fun S hS => by cases hS; exact ⟨_, rfl, hs⟩⟩
  | row => exact ⟨fun h => absurd h (by simp [Elem.NoInstance]), fun S hS => by cases hS⟩

/-- **A total memo typed in the world gives the step of a well-typed place what it reads**, every
place read obeying `True`. Literals have their numbers where a primitive reads them (`hlit`), sizes
are numbers greater than zero where a unit reads them (`hsize`). -/
theorem worldReads (H : Hyp w A L) {M : Memo} (htot : Total M) (hM : MemoTyW w.ctx.prog A M)
    {Φ : Frame} {e : Expr} (hlit : ∀ op es, e = .prim op es → LitMemo M)
    (hsize : ∀ fs, e = .unit fs → SizeMemo M) {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a) (hs : ¬ e.IsSizeOf) :
    StepReads w.ctx M (fun _ => True) Φ e Γ := by
  obtain ⟨-, -, hd, hlen, -⟩ := frameW_inv hP.2
  refine
    { typed := infra.occTyped w.ctx A L d Γ ns e a H.setup hP.1 hs
      defn := hd
      blen := by simpa [Frame.binders] using hlen
      lit := hlit
      part := ?_
      operand := ?_
      body := ?_
      «name» := fun _ _ _ _ _ _ => ⟨trivial, htot _⟩
      binder := fun _ _ _ _ _ _ => ⟨trivial, htot _⟩
      project := fun _ _ _ _ _ _ _ _ _ _ _ => ⟨trivial, htot _⟩
      element := fun _ _ _ _ _ _ _ _ _ => ⟨trivial, htot _⟩
      unitSize := ?_ }
  · intro hn hg _ p hp
    obtain ⟨o, ho⟩ := htot ⟨Φ, p⟩
    refine ⟨trivial, o, ho, fun v hv T hT => ?_⟩
    subst hv
    obtain ⟨n, h⟩ := part_valTyW H hM hP hn hg hp ho hT
    exact VSh.of_valTyW h
  · intro l b hb
    obtain ⟨o, ho⟩ := htot ⟨Φ, l⟩
    obtain ⟨al, ab, -, hocc⟩ := occ_operand H hP.1 hb
    refine ⟨trivial, o, ho, fun v hv T hT => ?_⟩
    subst hv
    exact VSh.of_valTyW (hM _ v ho d Γ ns al ⟨hocc, hP.2⟩ T hT)
  · intro l b v ts j t E0 hb hl hlT hva hj
    obtain ⟨o, ho⟩ := htot ⟨Φ.extend e t (j + 1), b⟩
    refine ⟨trivial, o, ho, fun u hu T hT => ?_⟩
    subst hu
    obtain ⟨al, ab, -, hocc⟩ := occ_operand H hP.1 hb
    have hth : ∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem E0) 0 :=
      (valTyW_elems (hM _ v hl d Γ ns al ⟨hocc, hP.2⟩ _ hlT) hva).2
    obtain ⟨ab', hpl⟩ := placed_body H hP hb hlT hT (hth t (List.mem_of_getElem? hj))
      (Nat.succ_ne_zero j)
    exact VSh.of_valTyW (hM _ u ho _ _ _ _ hpl T hT)
  · intro fs f j he _ _ _
    obtain ⟨o, ho⟩ := htot ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩
    exact ⟨trivial, o, ho, fun v hv => hsize fs he _ _ _ _ (by rw [ho, hv])⟩

/-! ## The forms that read nothing, and `violate` -/

theorem total_leaf {M : Memo} (htot : Total M) {Φ : Frame} {e : Expr} (hf : Fam.leaf e) :
    ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  obtain ⟨rs, o, h, -⟩ := stepG_leaf (Rd := fun _ => True) (Φ := Φ) hf fun p _ => ⟨trivial, htot _⟩
  exact ⟨rs, o, h⟩

theorem total_apply {M : Memo} {Φ : Frame} {e : Expr} (hf : Fam.apply e) :
    ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  obtain ⟨rs, o, h, -⟩ := stepG_apply (c := w.ctx) (M := M) (Rd := fun _ => True) (Φ := Φ) hf
  exact ⟨rs, o, h⟩

/-! ## A member, a binder, a projection -/

theorem total_read (H : Hyp w A L) {M : Memo} (htot : Total M) (hM : MemoTyW w.ctx.prog A M)
    {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a) (hf : Fam.read e) :
    ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  have G := worldReads H htot hM (fun op es he => by subst he; exact hf.elim)
    (fun fs he => by subst he; exact hf.elim) hP (by cases e <;> simp_all [Fam.read, Expr.IsSizeOf])
  obtain ⟨rs, o, h, -⟩ := stepG_read G hf
  exact ⟨rs, o, h⟩

/-! ## The primitives -/

theorem total_prim (H : Hyp w A L) {M : Memo} (htot : Total M) (hM : MemoTyW w.ctx.prog A M)
    (hlit : LitMemo M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a) (hf : Fam.prim e) :
    ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  have G := worldReads H htot hM (fun _ _ _ => hlit) (fun fs he => by subst he; exact hf.elim) hP
    (by cases e <;> simp_all [Fam.prim, Expr.IsSizeOf])
  obtain ⟨rs, o, h, -⟩ := ProgressUnitPrim.stepG_prim G hf
  exact ⟨rs, o, h⟩

/-! ## A unit -/

theorem total_unit (H : Hyp w A L) {M : Memo} (htot : Total M) (hM : MemoTyW w.ctx.prog A M)
    (hsize : SizeMemo M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a) (hf : Fam.unit e) :
    ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  have G := worldReads H htot hM (fun op es he => by subst he; exact hf.elim) (fun _ _ => hsize) hP
    (by cases e <;> simp_all [Fam.unit, Expr.IsSizeOf])
  obtain ⟨rs, o, h, -⟩ := ProgressUnitPrim.stepG_unit G hf
  exact ⟨rs, o, h⟩

end Lemma.Ir.QueryDepthW.TS
