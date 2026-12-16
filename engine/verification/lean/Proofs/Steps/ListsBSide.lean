module
public import Proofs.Steps.ListsBFold
public import Proofs.TypeSound.Main5
public import Proofs.F1.Answer
public import Proofs.Plan.TypingFormsHead

/-! What an answer says of the operands of a `sum` and of a `product`: the values
of the bodies of its elements are of the type `T` of the fold, whose dimensions are within 1,024, so
that every partial result of the fold is (`FoldSide`). Of a `sort`, the keys are of one ordered
type. -/

@[expose] public section

namespace Lemma.Link.Lists

open Lemma.Ir Lemma.Link Lemma.F1

open Classical

/-- A value of a type `T` that is a number or a measure of the program has bounded dimension. -/
theorem ofElem_dimBounded {P : Program} {T : Elem}
    (hT : T = .number ∨ ∃ m, T = .measure m ∧ m.WF P) :
    ∀ w : Value, w.OfElem T → w.DimBounded := by
  intro w hw
  cases w with
  | amt q m' =>
    cases m' with
    | ratio => trivial
    | dimension d =>
      rcases hT with rfl | ⟨m, rfl, hm⟩
      · simp [Value.OfElem] at hw
      · simp only [Value.OfElem] at hw
        obtain ⟨rfl, -⟩ := hw
        intro k
        by_cases hk : k ∈ d.support
        · have := (hm.2 k hk)
          have h1 := this.2.1
          have h2 := this.2.2
          show (d k).natAbs ≤ 2 ^ 40
          omega
        · have : d k = 0 := by simpa using hk
          simp [this]
  | _ => trivial

/-- What a fold reads: the values of the bodies of the elements of a list are values of the type of
the fold. -/
theorem fold_elems_ofElem {c : Ctx} {A : Annotations} {L : Limits} {Mi : Memo} {Φ : Frame}
    {Γ : Scope} {ns : List Nat} {d : Nat} {e l b : Expr} {a : Ann} {E T : Elem}
    (H : LocalHyp c A L Mi Φ Γ ns) (hocc : Occ c.prog A d Γ ns e a)
    (hbo : e.bodyOp? = some (l, b)) (hl2 : a.parts.length = 2)
    (hlT : Typed c.prog Γ l (.list E)) (hbT : Typed c.prog (Γ.push (.elem E)) b (.elem T))
    (hT : T = .number ∨ ∃ m, T = .measure m)
    {ts : List Thunk} {os : List Outcome} {v : Value} {xs : List Value}
    (hl : Mi ⟨Φ, l⟩ = some (.val v)) (hva : v.asList? = some ts)
    (h : Gets Mi (elementPlaces e Φ ts b) os) (hm : os.mapM Outcome.value? = some xs) :
    ∀ x ∈ xs, x.OfElem T := by
  obtain ⟨al, ab, hp⟩ : ∃ al ab, a.parts = [al, ab] := by
    match h : a.parts, hl2 with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  have hbw : ∀ T' ∈ Γ.binders, T'.WF c.prog Γ.definition := by
    cases H.frame with
    | mk hw' _ _ _ _ _ => exact hw'
  have hwE : Ty.WF c.prog Γ.definition (.elem E) :=
    infra.typedWF c A L Γ l (.list E) H.setup hbw hlT
  have hoccl : Occ c.prog A d Γ ns l al := Occ.operand hocc hbo hp
  have hoccb : Occ c.prog A d (Γ.push (.elem E)) (0 :: ns) b ab := Occ.body hocc hbo hp hlT hbT
  have hv := H.sound _ _ hl d Γ al ns (.list E) H.frame hoccl hlT
  have hv' : ValTy c.prog A Φ v (.list E) al.length := hv
  have hth : ∀ t ∈ ts, ThunkTy c.prog A Φ t (.elem E) 0 := by
    obtain ⟨u, hu, -, h⟩ := hv'.asList
    rw [hva] at hu
    cases hu
    exact h
  have hplace : ∀ π ∈ elementPlaces e Φ ts b, ∀ o', Mi π = some o' →
      ∃ Φ', OutcomeTy c.prog A Φ' (.elem T) ab.length o' := by
    intro π hπ o' hm'
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hπ
    have hfr := infra.frameExtend c.prog A Φ Γ ns e ts[i] (.elem E) 0 (i + 1) H.frame
      (hth _ (List.getElem_mem hi)) hwE
    exact ⟨_, H.sound _ _ hm' d _ ab _ (.elem T) hfr hoccb hbT⟩
  have hF := FFold.gets_values h hm
  intro x hx
  obtain ⟨π, hπ, hm'⟩ := FFold.forall₂_right_mem hF hx
  obtain ⟨Φ', hty⟩ := hplace π hπ _ hm'
  exact FFold.valTy_scalar hT hty

/-- The values that the memo `es` of an answer reads for the bodies of the elements of a `sum` are
values of its type, the type of every value of which is of bounded dimension: what `FoldSide` says
for the fold of `add`. -/
theorem sum_side {c : Ctx} {L : Limits} {es E : List Entry} {Φ : Frame} {l b : Expr} {ty : Elem}
    (hS : Setup c c.ann L) (hA : IsAnswer c es) (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hent : HasEntry E ⟨Φ, .sum l b ty⟩) :
    ∀ (x : Value) (ts' : List Thunk) (os' : List Outcome) (xs : List Value),
      Memo.ofEntries es ⟨Φ, l⟩ = some (.val x) → x.asList? = some ts' →
      Gets (Memo.ofEntries es) (elementPlaces (.sum l b ty) Φ ts' b) os' →
      os'.mapM Outcome.value? = some xs → FoldSide .add ty xs := by
  intro x ts' os' xs hx hts hg hm
  obtain ⟨en, hen, hpl⟩ := hent
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hen
  have hfr := framed_all' hS hE hall _ (List.getElem_mem hi)
  have hstep := hE.2 i E[i] (List.getElem?_eq_getElem hi)
  rw [hpl] at hfr hstep
  rcases hfr with ⟨d, Γ, a, ns, hF, hocc, T, hT⟩ | ⟨m, u, j, hp, -⟩
  · generalize E[i].reads = rs at hstep
    generalize E[i].outcome = o at hstep
    cases hstep with
    | sumNone hlm hn =>
      have := gets_agree (determinism c) hA hE (.cons hx .nil) (.cons hlm .nil)
      cases this
      exact absurd rfl (hn _)
    | sum hlm hva h ho =>
      rename_i ts os v
      have hxv := gets_agree (determinism c) hA hE (.cons hx .nil) (.cons hlm .nil)
      cases hxv
      rw [hva] at hts
      cases hts
      have hos := gets_agree (determinism c) hA hE hg h
      subst hos
      obtain ⟨T0, ⟨E', hlT, hbT, hT', hw, -⟩, -⟩ := Typing.Typed.hd hT
      · obtain ⟨F, b', hlong⟩ := infra.occLong c c.ann L d Γ ns _ a hS hocc
        cases hlong with
        | node hl _ _ =>
        have hl2 : a.parts.length = 2 := by
          simp [Expr.parts] at hl ⊢
          omega
        have H : LocalHyp c c.ann L (Memo.ofEntries (E.take i)) Φ Γ ns :=
          ⟨hS, hF, soundIn_take infra families hS hE i, lit_take hE i⟩
        have hxs := fold_elems_ofElem H hocc rfl hl2 hlT hbT hT' hlm hva h hm
        have hwf : ty = .number ∨ ∃ m, ty = .measure m ∧ m.WF c.prog := by
          rcases hT' with rfl | ⟨m, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨m, rfl, by simpa [Ty.WF, Elem.WF] using hw⟩
        exact ⟨FFold.opType_add hwf, ⟨ofElem_dimBounded hwf, c.prog,
          Nat.le_of_not_gt (fun h => hS.planned.hsmall (Or.inr (Or.inl h))), hwf⟩, hxs⟩
  · exact absurd (congrArg Place.expr hp) (by simp)

/-- The same for a `product`: the type of the fold is a number or a ratio. -/
theorem product_side {c : Ctx} {L : Limits} {es E : List Entry} {Φ : Frame} {l b : Expr}
    (hS : Setup c c.ann L) (hA : IsAnswer c es) (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hent : HasEntry E ⟨Φ, .product l b⟩) :
    ∀ (x : Value) (ts' : List Thunk) (os' : List Outcome) (xs : List Value),
      Memo.ofEntries es ⟨Φ, l⟩ = some (.val x) → x.asList? = some ts' →
      Gets (Memo.ofEntries es) (elementPlaces (.product l b) Φ ts' b) os' →
      os'.mapM Outcome.value? = some xs → ∃ T, FoldSide .mul T xs := by
  intro x ts' os' xs hx hts hg hm
  obtain ⟨en, hen, hpl⟩ := hent
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hen
  have hfr := framed_all' hS hE hall _ (List.getElem_mem hi)
  have hstep := hE.2 i E[i] (List.getElem?_eq_getElem hi)
  rw [hpl] at hfr hstep
  rcases hfr with ⟨d, Γ, a, ns, hF, hocc, T, hT⟩ | ⟨m, u, j, hp, -⟩
  · generalize E[i].reads = rs at hstep
    generalize E[i].outcome = o at hstep
    cases hstep with
    | productNone hlm hn =>
      have := gets_agree (determinism c) hA hE (.cons hx .nil) (.cons hlm .nil)
      cases this
      exact absurd rfl (hn _)
    | product hlm hva h ho =>
      rename_i ts os v
      have hxv := gets_agree (determinism c) hA hE (.cons hx .nil) (.cons hlm .nil)
      cases hxv
      rw [hva] at hts
      cases hts
      have hos := gets_agree (determinism c) hA hE hg h
      subst hos
      obtain ⟨T0, ⟨E', T', hlT, hbT, hT', -⟩, -⟩ := Typing.Typed.hd hT
      · obtain ⟨F, b', hlong⟩ := infra.occLong c c.ann L d Γ ns _ a hS hocc
        cases hlong with
        | node hl _ _ =>
        have hl2 : a.parts.length = 2 := by
          simp [Expr.parts] at hl ⊢
          omega
        have H : LocalHyp c c.ann L (Memo.ofEntries (E.take i)) Φ Γ ns :=
          ⟨hS, hF, soundIn_take infra families hS hE i, lit_take hE i⟩
        have hxs := fold_elems_ofElem H hocc rfl hl2 hlT hbT
          (by rcases hT' with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr ⟨_, rfl⟩) hlm hva h hm
        have hwf : T' = .number ∨ ∃ m, T' = .measure m ∧ m.WF c.prog := by
          rcases hT' with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨.ratio, rfl, trivial⟩
        exact ⟨T', FFold.opType_mul hT', ⟨ofElem_dimBounded hwf, c.prog,
          Nat.le_of_not_gt (fun h => hS.planned.hsmall (Or.inr (Or.inl h))), hwf⟩, hxs⟩
  · exact absurd (congrArg Place.expr hp) (by simp)

/-- The keys that the memo `es` of an answer reads for a `sort` are values of one ordered type
(`Typed.sort`): what `Pure.sortThunks` requires. -/
theorem sort_side {c : Ctx} {L : Limits} {es E : List Entry} {Φ : Frame} {l k : Expr}
    {dir : Direction}
    (hS : Setup c c.ann L) (hA : IsAnswer c es) (hE : IsAnswer c E)
    (hall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hent : HasEntry E ⟨Φ, .sort l k dir⟩) :
    ∀ (x : Value) (ts' : List Thunk) (os' : List Outcome) (xs : List Value),
      Memo.ofEntries es ⟨Φ, l⟩ = some (.val x) → x.asList? = some ts' →
      Gets (Memo.ofEntries es) (elementPlaces (.sort l k dir) Φ ts' k) os' →
      os'.mapM Outcome.value? = some xs → ∃ K : Elem, K.Ordered ∧ ∀ x ∈ xs, x.OfElem K := by
  intro x ts' os' xs hx hts hg hm
  obtain ⟨en, hen, hpl⟩ := hent
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hen
  have hfr := framed_all' hS hE hall _ (List.getElem_mem hi)
  have hstep := hE.2 i E[i] (List.getElem?_eq_getElem hi)
  rw [hpl] at hfr hstep
  rcases hfr with ⟨d, Γ, a, ns, hF, hocc, T, hT⟩ | ⟨m, u, j, hp, -⟩
  · generalize E[i].reads = rs at hstep
    generalize E[i].outcome = o at hstep
    cases hstep with
    | sortNone hlm hn =>
      have := gets_agree (determinism c) hA hE (.cons hx .nil) (.cons hlm .nil)
      cases this
      exact absurd rfl (hn _)
    | sort hlm hva h ho =>
      rename_i ts os v
      have hxv := gets_agree (determinism c) hA hE (.cons hx .nil) (.cons hlm .nil)
      cases hxv
      rw [hva] at hts
      cases hts
      have hos := gets_agree (determinism c) hA hE hg h
      subst hos
      obtain ⟨T0, ⟨E', K, hlT, hkT, hK, -⟩, -⟩ := Typing.Typed.hd hT
      · obtain ⟨F, b', hlong⟩ := infra.occLong c c.ann L d Γ ns _ a hS hocc
        cases hlong with
        | node hl _ _ =>
        have hl2 : a.parts.length = 2 := by
          simp [Expr.parts] at hl ⊢
          omega
        have H : LocalHyp c c.ann L (Memo.ofEntries (E.take i)) Φ Γ ns :=
          ⟨hS, hF, soundIn_take infra families hS hE i, lit_take hE i⟩
        have hK' : K = .number ∨ ∃ m, K = .measure m := by
          cases K with
          | number => exact Or.inl rfl
          | measure m => exact Or.inr ⟨m, rfl⟩
          | _ => simp [Elem.Ordered] at hK
        exact ⟨K, hK, fold_elems_ofElem H hocc rfl hl2 hlT hkT hK' hlm hva h hm⟩
  · exact absurd (congrArg Place.expr hp) (by simp)

end Lemma.Link.Lists
