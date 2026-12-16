module
public import Proofs.QueryWorldTS
public import Proofs.Steps.SideAnswer
public import Proofs.RankFamA6
public import Proofs.ReadsSupExists

/-! The fields of `StepSide` that follow from types, for a memo whose
values are typed in the world (`MemoTyW`) and that gives the place of a literal number that number
(`LitMemo`), at a place that is well typed in the world (`PlaceTyW`): the positions of the frame of
an application (`side_positions`), the dimension of a unit (`side_unitFits`), the units of the
instances that a unit reads (`side_unitSizes`), the operands of a primitive and what it gives
(`side_prim`), and the values of the bodies of `sum`, `product` and `sort` (`side_sum`,
`side_product`, `side_sort`). -/

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open Classical Lemma.Link Lemma.Link.Lists Lemma.Link.Apply

variable {w : World} {A : Annotations} {L : Limits}

/-- The values of a memo are typed in the world: at every place that is well typed in the world, by
every type of its expression, within the length of its occurrence. -/
def MemoTyW (P : Program) (A : Annotations) (M : Memo) : Prop :=
  ∀ ρ v, M ρ = some (.val v) → ∀ d Γ ns a, PlaceTyW P A ρ d Γ ns a →
    ∀ T, Typed P Γ ρ.expr T → ValTyW P A ρ.frame v T a.length

/-- A value of a type of an element that holds no instance is of that element. -/
theorem valTyW_ofElem {P : Program} {Φ : Frame} {v : Value} {E : Elem} {n : Nat}
    (h : ValTyW P A Φ v (.elem E) n) (hE : E.NoInstance) : v.OfElem E := by
  cases h with
  | scalar h => exact h
  | inst => exact absurd hE (by simp [Elem.NoInstance])
  | row => exact absurd hE (by simp [Elem.NoInstance])

/-- The value that a typed memo holds for a part of a well-typed place that holds no binder. -/
theorem part_valTyW (H : Hyp w A L) {M : Memo} (hM : MemoTyW w.ctx.prog A M) {Φ : Frame}
    {e p : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a) (hb : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    (hp : p ∈ e.parts) {v : Value} (hv : M ⟨Φ, p⟩ = some (.val v)) {T : Ty}
    (hT : Typed w.ctx.prog Γ p T) : ∃ n, ValTyW w.ctx.prog A Φ v T n := by
  obtain ⟨pa, hpa⟩ := occ_part H hP.1 hb hg hp
  exact ⟨_, hM _ _ hv d Γ ns pa ⟨hpa, hP.2⟩ T hT⟩

/-! ## The frame of an application and the units -/

/-- The binders of the frame of a well-typed place are fewer than `nameLimit`. -/
theorem side_positions (hR : Lemma.Link.StepInput w.ctx) {π : Place} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A π d Γ ns a) :
    π.frame.positions.length ≤ 2 ^ 28 := by
  have h1 := occ_binders_le hP.1 (counted_es hR)
  have hl := (frameW_inv hP.2).2.2.2.1
  have : π.frame.positions.length = π.frame.bound.length := by simp [Frame.positions]
  omega

/-- The dimension of the factors of a well-typed unit fits an `i64`. -/
theorem side_unitFits (H : Hyp w A L) {Φ : Frame} {fl : List (Expr × Nat × Nat × Int)} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, .unit fl⟩ d Γ ns a) :
    (w.ctx.prog.factorsDim (fl.map fun f => ([], f.2.1, f.2.2.1, f.2.2.2))).Fits64 := by
  obtain ⟨T, hT⟩ := infra.occTyped w.ctx A L d Γ ns _ a H.setup hP.1 (by simp [Expr.IsSizeOf])
  exact unit_fits_of_typed hT

/-- The unit of a factor of a well-typed unit whose operand a typed memo holds as an instance is a
unit of a table of the definition of the instance. -/
theorem side_unitSizes (H : Hyp w A L) {M : Memo} (hM : MemoTyW w.ctx.prog A M) {Φ : Frame}
    {fl : List (Expr × Nat × Nat × Int)} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .unit fl⟩ d Γ ns a) {os : List Outcome}
    (hg : Gets M (fl.map fun f => (⟨Φ, f.1⟩ : Place)) os) :
    ∀ (j : Nat) (q : Nat × Nat) (I : Instance), (fl.map fun f => (f.2.1, f.2.2.1))[j]? = some q →
      os[j]? = some (.val (.inst I)) →
      ∃ D ∈ w.ctx.prog.definitions, ∃ t ∈ D.tables, t.measure = q.1 ∧ ∃ r ∈ t.rows,
        r.name = q.2 := by
  intro j q I hq ho
  obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | @unit _ ss hne hf hss hi ht hone hd hw =>
  have hlen := Gets.length_eq hg
  simp only [List.length_map] at hlen
  have hjo : j < os.length := (List.getElem?_eq_some_iff.mp ho).1
  have hjf : j < fl.length := by omega
  have hjs : j < ss.length := by omega
  have hq' : q = (fl[j].2.1, fl[j].2.2.1) := by
    simp only [List.getElem?_map, List.getElem?_eq_getElem hjf, Option.map_some,
      Option.some.injEq] at hq
    exact hq.symm
  have hpz : (fl[j], ss[j]) ∈ fl.zip ss := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp⟩
  have hmj : M ⟨Φ, fl[j].1⟩ = some (.val (.inst I)) := by
    have hz : ((⟨Φ, fl[j].1⟩ : Place), Outcome.val (.inst I)) ∈
        (fl.map fun f => (⟨Φ, f.1⟩ : Place)).zip os := by
      rw [List.mem_iff_getElem]
      refine ⟨j, by simp; omega, ?_⟩
      simp [(List.getElem_of_getElem? ho).2]
    exact RankA.gets_zip hg _ _ hz
  obtain ⟨n, hv⟩ := part_valTyW H hM hP rfl (by simp [Expr.IsGiven])
    (by simp only [Expr.parts]; exact List.mem_map_of_mem (List.getElem_mem hjf)) hmj (hi _ hpz)
  have hdef : I.definition ∈ ss[j] := by
    cases hv with
    | scalar h => exact h.elim
    | inst _ hs => exact hs
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (ht _ hpz _ hdef)
  obtain ⟨D, hD, hsz⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨t, htm, hmeas, r, hr, hname, -⟩ := size_mem' hsz
  subst hq'
  exact ⟨D, List.mem_of_getElem? hD, t, htm, hmeas, r, hr, hname⟩

/-! ## Primitives -/

/-- The operands of a well-typed primitive that a typed memo holds, and what the primitive gives of
them, are of bounded dimension, when the memo gives the place of a literal number that number. -/
theorem side_prim (H : Hyp w A L) {M : Memo} (hM : MemoTyW w.ctx.prog A M) (hlit : LitMemo M)
    {Φ : Frame} {op : Op} {xs : List Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .prim op xs⟩ d Γ ns a) {os : List Outcome}
    {vals : List Value} (hg : Gets M (xs.map fun e => (⟨Φ, e⟩ : Place)) os)
    (hvals : os.mapM Outcome.value? = some vals) :
    (∀ x ∈ vals, x.DimBounded) ∧ ∀ o', primOut w.ctx Φ op vals = some o' → o'.DimBounded := by
  obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | @prim _ _ ts E hlen hts hop hw =>
  have hF := FPrim.Gets.values hg hvals
  have hlv : vals.length = ts.length := by have := hF.length_eq; simp at this; omega
  have hpz : ∀ i (hi : i < xs.length) (hit : i < ts.length), (xs[i], ts[i]) ∈ xs.zip ts := by
    intro i hi hit
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp; omega, by simp⟩
  have hv : ∀ i (hi : i < vals.length) (hit : i < ts.length), vals[i].OfElem ts[i] := by
    intro i hi hit
    have hix : i < xs.length := by omega
    have hmi : M ⟨Φ, xs[i]⟩ = some (.val vals[i]) := by
      simpa using (List.forall₂_iff_get.mp hF).2 i (by simp; omega) hi
    have hni : ts[i].NoInstance := by
      refine FPrim.opType_noinst hop (ts[i], (xs.map Expr.lit?)[i]'(by simp; omega)) ?_
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp; omega, by simp⟩
    obtain ⟨n, hvt⟩ := part_valTyW H hM hP rfl (by simp [Expr.IsGiven])
      (by simp only [Expr.parts]; exact List.getElem_mem hix) hmi (hts _ (hpz i hix hit))
    exact valTyW_ofElem hvt hni
  refine ⟨fun x hx => ?_, fun o' ho' => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hit : i < ts.length := by omega
    exact F1.f1_dimBounded_of_valty (A := A) (Φ := Φ) (n := 0) (ValTy.scalar (hv i hi hit))
      (typed_wf H hP (hts _ (hpz i (by omega) hit)))
  · have hops := FPrim.operands_of hlit hlen hF hlv hv
    obtain ⟨r, hr, hok⟩ := primitiveSound w.ctx.δ op vals ts (xs.map Expr.lit?) E hops hop
    unfold primOut at ho'
    rw [hr] at ho'
    cases r with
    | ok v =>
      simp at ho'
      subst ho'
      exact F1.f1_dimBounded_of_valty (A := A) (Φ := Φ) (n := 0) (ValTy.scalar (hok v rfl)) hw
    | error cause =>
      simp at ho'
      subst ho'
      trivial

/-! ## Folds and sorts -/

/-- The values that a typed memo holds for the bodies of the elements of the list of a well-typed
fold or sort are of the type of the body, when that type is a number or a measure. -/
theorem body_elems_ofElem (H : Hyp w A L) {M : Memo} (hM : MemoTyW w.ctx.prog A M) {Φ : Frame}
    {e l b : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a) (hbo : e.bodyOp? = some (l, b)) {E T : Elem}
    (hlT : Typed w.ctx.prog Γ l (.list E)) (hbT : Typed w.ctx.prog (Γ.push (.elem E)) b (.elem T))
    (hT : T = .number ∨ ∃ m, T = .measure m)
    {v : Value} {ts : List Thunk} {os : List Outcome} {xs : List Value}
    (hl : M ⟨Φ, l⟩ = some (.val v)) (hva : v.asList? = some ts)
    (hg : Gets M (elementPlaces e Φ ts b) os) (hm : os.mapM Outcome.value? = some xs) :
    ∀ x ∈ xs, x.OfElem T := by
  obtain ⟨al, ab, -, hol⟩ := occ_operand H hP.1 hbo
  have hvl := hM _ _ hl d Γ ns al ⟨hol, hP.2⟩ _ hlT
  have hts := (valTyW_elems hvl hva).2
  have hni : T.NoInstance := by
    rcases hT with rfl | ⟨m, rfl⟩ <;> simp [Elem.NoInstance]
  have hF := FFold.gets_values hg hm
  intro x hx
  obtain ⟨π, hπ, hmx⟩ := FFold.forall₂_right_mem hF hx
  obtain ⟨ab', hab⟩ := placed_elementPlaces H hP hbo hlT hbT hts hπ
  obtain ⟨t, -, j, rfl⟩ := mem_elementPlaces hπ
  exact valTyW_ofElem (hM _ _ hmx _ _ _ _ hab _ hbT) hni

/-- The values of the bodies of a well-typed `sum` (`StepSide.sum`). -/
theorem side_sum (H : Hyp w A L) {M : Memo} (hM : MemoTyW w.ctx.prog A M) {Φ : Frame}
    {l b : Expr} {ty : Elem} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .sum l b ty⟩ d Γ ns a) :
    ∀ (x : Value) (ts : List Thunk) (os : List Outcome) (xs : List Value),
      M ⟨Φ, l⟩ = some (.val x) → x.asList? = some ts →
      Gets M (elementPlaces (.sum l b ty) Φ ts b) os → os.mapM Outcome.value? = some xs →
      FoldSide .add ty xs := by
  intro x ts os xs hx hva hg hm
  obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | @sum _ _ E _ hlT hbT hT hw =>
  have hwf : ty = .number ∨ ∃ m, ty = .measure m ∧ m.WF w.ctx.prog := by
    rcases hT with rfl | ⟨m, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨m, rfl, by simpa [Ty.WF, Elem.WF] using hw⟩
  exact ⟨FFold.opType_add hwf, ⟨ofElem_dimBounded hwf, w.ctx.prog,
          Nat.le_of_not_gt (fun h => H.setup.planned.hsmall (Or.inr (Or.inl h))), hwf⟩,
    body_elems_ofElem H hM hP rfl hlT hbT hT hx hva hg hm⟩

/-- The values of the bodies of a well-typed `product` (`StepSide.product`). -/
theorem side_product (H : Hyp w A L) {M : Memo} (hM : MemoTyW w.ctx.prog A M) {Φ : Frame}
    {l b : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .product l b⟩ d Γ ns a) :
    ∀ (x : Value) (ts : List Thunk) (os : List Outcome) (xs : List Value),
      M ⟨Φ, l⟩ = some (.val x) → x.asList? = some ts →
      Gets M (elementPlaces (.product l b) Φ ts b) os → os.mapM Outcome.value? = some xs →
      ∃ T, FoldSide .mul T xs := by
  intro x ts os xs hx hva hg hm
  obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | @product _ _ E T hlT hbT hT =>
  have hwf : T = .number ∨ ∃ m, T = .measure m ∧ m.WF w.ctx.prog := by
    rcases hT with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨.ratio, rfl, trivial⟩
  have hT' : T = .number ∨ ∃ m, T = .measure m := by
    rcases hT with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  exact ⟨T, FFold.opType_mul hT, ⟨ofElem_dimBounded hwf, w.ctx.prog,
          Nat.le_of_not_gt (fun h => H.setup.planned.hsmall (Or.inr (Or.inl h))), hwf⟩,
    body_elems_ofElem H hM hP rfl hlT hbT hT' hx hva hg hm⟩

/-- The keys of a well-typed `sort` are of one ordered type (`StepSide.sort`). -/
theorem side_sort (H : Hyp w A L) {M : Memo} (hM : MemoTyW w.ctx.prog A M) {Φ : Frame}
    {l k : Expr} {dir : Direction} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .sort l k dir⟩ d Γ ns a) :
    ∀ (x : Value) (ts : List Thunk) (os : List Outcome) (xs : List Value),
      M ⟨Φ, l⟩ = some (.val x) → x.asList? = some ts →
      Gets M (elementPlaces (.sort l k dir) Φ ts k) os → os.mapM Outcome.value? = some xs →
      ∃ K : Elem, K.Ordered ∧ ∀ x ∈ xs, x.OfElem K := by
  intro x ts os xs hx hva hg hm
  obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | @sort _ _ E K _ hlT hkT hK =>
  have hK' : K = .number ∨ ∃ m, K = .measure m := by
    cases K with
    | number => exact Or.inl rfl
    | measure m => exact Or.inr ⟨m, rfl⟩
    | _ => simp [Elem.Ordered] at hK
  exact ⟨K, hK, body_elems_ofElem H hM hP rfl hlT hkT hK' hx hva hg hm⟩

end Lemma.Ir.QueryDepthW.TS
