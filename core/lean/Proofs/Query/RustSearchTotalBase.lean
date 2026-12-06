module
public import Proofs.Steps.WorldSideMemo
public import Proofs.Progress

/-! Part C7a of goal 5 (`SearchTotal`): the rule of a place that is well typed in the world has a step
over a memo that has an outcome at every place and whose values are typed in the world.

Progress (`step_exists`, theorem 2) is stated for the typing of an answer (`FrameTy`, `OkO`). A place
of the world may be at the position `0`, where its frame is typed only in the world (`FrameTyW`), so
the step is proven here in the typing of the world, from the same facts about the values
(`strict_exists`, `primitiveSound`, `unitOut_isSome`, `chooses_exists`, `getJunction_exists'`,
`finds_exists`, `foldOut_isSome`, `readsSup_exists'`).

This file: the forms that read nothing, a member, a binder, a projection, a unit and the primitives. -/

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

/-! ## The forms that read nothing, and `violate` -/

theorem total_leaf {M : Memo} (htot : Total M) {Φ : Frame} {e : Expr} (hf : Fam.leaf e) :
    ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  cases e with
  | boolean b => exact ⟨[], _, Step.boolean⟩
  | number q => exact ⟨[], _, Step.number⟩
  | text s => exact ⟨[], _, Step.text⟩
  | self => exact ⟨[], _, Step.self⟩
  | list es ty => exact ⟨[], _, Step.list⟩
  | violate g es ty =>
    obtain ⟨os, hg⟩ := gets_exists (M := M) (ps := es.map fun e => (⟨Φ, e⟩ : Place))
      fun p _ => htot p
    obtain ⟨o, ho⟩ : ∃ o, strict os (fun vs => some (w.ctx.raise Φ (.stated g vs))) = some o :=
      strict_exists fun vs _ => ⟨_, rfl⟩
    exact ⟨_, o, Step.violate hg ho⟩
  | _ => exact hf.elim

theorem total_apply {M : Memo} {Φ : Frame} {e : Expr} (hf : Fam.apply e) :
    ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  cases e with
  | apply f n args => exact ⟨[], _, Step.apply⟩
  | _ => exact hf.elim

/-! ## A member, a binder, a projection -/

theorem total_read (H : Hyp w A L) {M : Memo} (htot : Total M) (hM : MemoTyW w.ctx.prog A M)
    {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a) (hf : Fam.read e) :
    ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  obtain ⟨hw, hi, hd, hlen, hn⟩ := frameW_inv hP.2
  cases e with
  | «name» l =>
    obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
    cases hT0 with
    | «name» hT =>
      obtain ⟨D, m, hD, hm, -⟩ := memberTy_some hT
      rw [← hd] at hD
      obtain ⟨o, ho⟩ := htot ⟨Φ.instance.frame l, m.expr⟩
      exact ⟨_, o, Step.name hD hm ho⟩
  | binder k =>
    obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
    cases hT0 with
    | binder hT =>
      have hk : k < Φ.binders.length := by
        simp only [Frame.binders, List.length_map]
        rw [hlen]
        exact (List.getElem?_eq_some_iff.mp hT).1
      have ht0 : Φ.binders[k]? = some Φ.binders[k] := List.getElem?_eq_getElem hk
      cases hbk : Φ.binders[k] with
      | ready v => exact ⟨[], _, Step.binder ht0 (by rw [hbk]; exact Forces.ready)⟩
      | pending e' Φ' =>
        obtain ⟨o, ho⟩ := htot ⟨Φ', e'⟩
        exact ⟨_, o, Step.binder ht0 (by rw [hbk]; exact Forces.pending ho)⟩
  | project e1 l ss ty =>
    obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
    cases hT0 with
    | project he hm hw' =>
      obtain ⟨o1, ho1⟩ := htot ⟨Φ, e1⟩
      cases o1 with
      | violation S hS => exact ⟨_, _, Step.projectNone ho1 (by intro v hv; cases hv)⟩
      | val v =>
        obtain ⟨n, hv⟩ := part_valTyW H hM hP (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
          (by simp [Expr.parts]) ho1 he
        cases hv with
        | scalar h' => exact absurd h' (by cases v <;> simp [Value.OfElem])
        | inst hij hs =>
          obtain ⟨T1, hT1, -⟩ := hm _ hs
          obtain ⟨D, mm, hD, hmm, -⟩ := memberTy_some hT1
          obtain ⟨o, ho⟩ := htot ⟨_, mm.expr⟩
          exact ⟨_, o, Step.project ho1 hD hmm ho⟩
  | _ => exact hf.elim

/-! ## The primitives -/

open ProgressUnitPrim in
theorem total_prim (H : Hyp w A L) {M : Memo} (htot : Total M) (hM : MemoTyW w.ctx.prog A M)
    (hlit : LitMemo M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a) (hf : Fam.prim e) :
    ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  cases e with
  | prim op es =>
    obtain ⟨os, hg⟩ := gets_exists (M := M) (ps := es.map fun e => (⟨Φ, e⟩ : Place))
      fun p _ => htot p
    obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
    cases hT0 with
    | @prim _ _ ts E hlen hts hop hw =>
      obtain ⟨o, ho⟩ : ∃ o, strict os (primOut w.ctx Φ op) = some o := by
        refine strict_exists fun vals hvals => ?_
        have hF := FPrim.Gets.values hg hvals
        have hlv : vals.length = ts.length := by have := hF.length_eq; simp at this; omega
        have hpz : ∀ i (hi : i < es.length) (hit : i < ts.length), (es[i], ts[i]) ∈ es.zip ts := by
          intro i hi hit
          rw [List.mem_iff_getElem]
          exact ⟨i, by simp; omega, by simp⟩
        have hv : ∀ i (hi : i < vals.length) (hit : i < ts.length), vals[i].OfElem ts[i] := by
          intro i hi hit
          have hix : i < es.length := by omega
          have hmi : M ⟨Φ, es[i]⟩ = some (.val vals[i]) := by
            simpa using (List.forall₂_iff_get.mp hF).2 i (by simp; omega) hi
          have hni : ts[i].NoInstance := by
            refine FPrim.opType_noinst hop (ts[i], (es.map Expr.lit?)[i]'(by simp; omega)) ?_
            rw [List.mem_iff_getElem]
            exact ⟨i, by simp; omega, by simp⟩
          obtain ⟨n, hvt⟩ := part_valTyW H hM hP rfl (by simp [Expr.IsGiven])
            (by simp only [Expr.parts]; exact List.getElem_mem hix) hmi (hts _ (hpz i hix hit))
          exact valTyW_ofElem hvt hni
        have hops := FPrim.operands_of hlit hlen hF hlv hv
        obtain ⟨r, hr, -⟩ := primitiveSound w.ctx.δ op vals ts (es.map Expr.lit?) E hops hop
        unfold primOut
        rw [hr]
        exact ⟨_, rfl⟩
      exact ⟨_, o, Step.prim hg ho⟩
  | range lo hi =>
    obtain ⟨o1, ho1⟩ := htot ⟨Φ, lo⟩
    obtain ⟨o2, ho2⟩ := htot ⟨Φ, hi⟩
    obtain ⟨o, hso⟩ : ∃ o, strict [o1, o2] rangeOut = some o := by
      refine strict_exists fun vs hvs => ?_
      obtain ⟨va, vb, -, -, rfl⟩ := mapM_value_two hvs
      exact ⟨_, rfl⟩
    exact ⟨_, o, Step.range (Gets.cons ho1 (Gets.cons ho2 Gets.nil)) hso⟩
  | lower e' =>
    obtain ⟨o1, ho1⟩ := htot ⟨Φ, e'⟩
    obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
    cases hT0 with
    | lower hty =>
      obtain ⟨o, hso⟩ : ∃ o, strict [o1] (endOut false) = some o := by
        refine strict_exists fun vs hvs => ?_
        obtain ⟨v, hv, rfl⟩ := mapM_one hvs
        subst hv
        obtain ⟨lo, hi, rfl, -, -⟩ := FPrim.ofElem_range (part_ofElem H hM hP rfl
          (by simp [Expr.IsGiven]) (by simp [Expr.parts]) ho1 hty (by simp [Elem.NoInstance]))
        exact ⟨_, rfl⟩
      exact ⟨_, o, Step.lower (Gets.cons ho1 Gets.nil) hso⟩
  | upper e' =>
    obtain ⟨o1, ho1⟩ := htot ⟨Φ, e'⟩
    obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
    cases hT0 with
    | upper hty =>
      obtain ⟨o, hso⟩ : ∃ o, strict [o1] (endOut true) = some o := by
        refine strict_exists fun vs hvs => ?_
        obtain ⟨v, hv, rfl⟩ := mapM_one hvs
        subst hv
        obtain ⟨lo, hi, rfl, -, -⟩ := FPrim.ofElem_range (part_ofElem H hM hP rfl
          (by simp [Expr.IsGiven]) (by simp [Expr.parts]) ho1 hty (by simp [Elem.NoInstance]))
        exact ⟨_, rfl⟩
      exact ⟨_, o, Step.upper (Gets.cons ho1 Gets.nil) hso⟩
  | member x r =>
    obtain ⟨o1, ho1⟩ := htot ⟨Φ, x⟩
    obtain ⟨o2, ho2⟩ := htot ⟨Φ, r⟩
    obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
    cases hT0 with
    | member hx he =>
      rename_i rr
      obtain ⟨o, hso⟩ : ∃ o, strict [o1, o2] memberOut = some o := by
        refine strict_exists fun vs hvs => ?_
        obtain ⟨vx, vr, hvx, hvr, rfl⟩ := mapM_value_two hvs
        subst hvx hvr
        have h1 := part_ofElem H hM hP rfl (by simp [Expr.IsGiven])
          (show x ∈ (Expr.member x r).parts by simp [Expr.parts]) ho1 hx
          (by cases rr <;> simp [RangeOf.elem, Elem.NoInstance])
        have h2 := part_ofElem H hM hP rfl (by simp [Expr.IsGiven])
          (show r ∈ (Expr.member x r).parts by simp [Expr.parts]) ho2 he
          (by simp [Elem.NoInstance])
        obtain ⟨lo, hi, rfl, hlo, hhi⟩ := FPrim.ofElem_range h2
        obtain ⟨c1, h3⟩ := opCmp_some hlo h1
        obtain ⟨c2, h4⟩ := opCmp_some h1 hhi
        simp only [memberOut, h3, h4]
        exact ⟨_, rfl⟩
      exact ⟨_, o, Step.member (Gets.cons ho1 (Gets.cons ho2 Gets.nil)) hso⟩
  | _ => exact hf.elim

/-! ## A unit -/

open ProgressUnitPrim in
theorem total_unit (H : Hyp w A L) {M : Memo} (htot : Total M) (hM : MemoTyW w.ctx.prog A M)
    (hsize : SizeMemo M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a) (hf : Fam.unit e) :
    ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  cases e with
  | unit fs =>
    obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
    cases hT0 with
    | unit hne hfs hss hi ht hone hd hw =>
      rename_i ss
      obtain ⟨os, hGets⟩ := gets_exists (M := M) (ps := fs.map fun f => (⟨Φ, f.1⟩ : Place))
        fun p _ => htot p
      obtain ⟨osS, hG⟩ := gets_exists (M := M)
        (ps := sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) fun p _ => htot p
      have hlen : os.length = fs.length := by
        have := hGets.length_eq
        simp at this
        omega
      have hinst : ∀ o ∈ os, ∀ v, o = .val v → ∃ j, v = .inst j := by
        intro o ho v hv
        subst hv
        obtain ⟨p, hp, hm⟩ := hGets.mem_out _ ho
        obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hp
        obtain ⟨s, hs⟩ := zip_mem' hf' hss.symm
        obtain ⟨n, hty⟩ := part_valTyW H hM hP rfl (by simp [Expr.IsGiven])
          (by simp only [Expr.parts]; exact List.mem_map_of_mem hf') hm (hi _ hs)
        cases hty with
        | scalar h' => exact absurd h' (by cases v <;> simp [Value.OfElem])
        | inst _ _ => exact ⟨_, rfl⟩
      have hnumS : ∀ o ∈ osS, ∀ v, o = .val v → ∃ x, numOf v = some x ∧ 0 < x := by
        intro o ho v hv
        subst hv
        obtain ⟨p, hp, hm⟩ := hG.mem_out _ ho
        obtain ⟨m, u, j, -, rfl⟩ := sizePlaces_mem hp
        exact hsize _ _ _ _ hm
      obtain ⟨o, ho⟩ : ∃ o, strict (os ++ osS) (fun vs => unitOut w.ctx Φ
          (fs.map fun f => (f.2.1, f.2.2.1)) (fs.map fun f => f.2.2.2)
          (w.ctx.prog.factorsDim (fs.map fun f => (([] : Key), f.2.1, f.2.2.1, f.2.2.2)))
          (vs.drop fs.length)) = some o := by
        apply strict_exists
        intro vs hvs
        rw [List.mapM_append] at hvs
        cases h1 : os.mapM Outcome.value? with
        | none => simp [h1] at hvs
        | some vs1 =>
          cases h2 : osS.mapM Outcome.value? with
          | none => simp [h1, h2] at hvs
          | some vs2 =>
            simp [h1, h2] at hvs
            subst hvs
            have hl1 : vs1.length = fs.length := (_root_.Lemma.Ir.mapM_value h1).1.trans hlen
            rw [List.drop_left' hl1]
            have hall : ∀ o ∈ os, ∃ j, o = .val (.inst j) := by
              intro o ho
              obtain ⟨v, rfl⟩ := mapM_value_all h1 o ho
              obtain ⟨j, rfl⟩ := hinst _ ho v rfl
              exact ⟨j, rfl⟩
            refine unitOut_isSome ?_ ?_
            · intro v hv
              exact hnumS _ ((_root_.Lemma.Ir.mapM_value h2).2 v hv) v rfl
            · rw [(_root_.Lemma.Ir.mapM_value h2).1, hG.length_eq]
              simpa using sizePlaces_length (names := fs.map fun f => (f.2.1, f.2.2.1)) (os := os)
                (by simpa using hlen) hall
      exact ⟨_, o, Step.unit hGets hG ho⟩
  | _ => exact hf.elim

end Lemma.Ir.QueryDepthW.TS
