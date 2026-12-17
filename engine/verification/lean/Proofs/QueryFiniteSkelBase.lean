module
public import Proofs.QueryFiniteParts
public import Proofs.TypeSound.P_ReadsSup

/-! The tools: finite sets of lists of bounded length, the finitely many values that a
supplied value may be read as, and what the list operators keep of the elements of their lists
(`keep`, `sortThunks`, the rows of `keyedOut`, the outcomes of `Keys` and `KeysW`, the outcomes of
`Chooses`, `Finds` and `Forces`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

/-! ## Lists of bounded length over a finite set -/

theorem finA_lists {α : Type} {s : Set α} (hs : s.Finite) :
    ∀ n, {x : List α | x.length ≤ n ∧ ∀ a ∈ x, a ∈ s}.Finite
  | 0 => (Set.finite_singleton []).subset fun x hx => by
      obtain ⟨hl, -⟩ := hx
      have : x.length = 0 := by omega
      simpa [List.length_eq_zero_iff] using this
  | n + 1 => by
    refine ((Set.finite_singleton []).union
      (Set.Finite.biUnion hs fun a _ => (finA_lists hs n).image (List.cons a))).subset ?_
    rintro x ⟨hl, hm⟩
    cases x with
    | nil => exact Or.inl rfl
    | cons a x =>
      refine Or.inr (Set.mem_biUnion (hm a (by simp)) ⟨x, ⟨?_, fun b hb => hm b (by simp [hb])⟩, rfl⟩)
      simp at hl
      omega

/-! ## Numbers that fit -/

theorem finA_fits_finite : {q : ℚ | Fits q}.Finite := by
  have hS : ((Finset.Icc (-(2 ^ bits : ℤ)) (2 ^ bits)) ×ˢ (Finset.range (2 ^ bits)) :
      Set (ℤ × ℕ)).Finite := Set.toFinite _
  refine (hS.image fun p => (p.1 : ℚ) / (p.2 : ℚ)).subset ?_
  intro q hq
  obtain ⟨hn, hd⟩ := hq
  refine ⟨(q.num, q.den), ?_, Rat.num_div_den q⟩
  simp only [Set.mem_prod, Finset.coe_Icc, Set.mem_Icc, Finset.coe_range, Set.mem_Iio]
  have h1 : |q.num| < 2 ^ bits := by rw [← Int.natCast_natAbs]; exact_mod_cast hn
  obtain ⟨h2, h3⟩ := abs_lt.mp h1
  exact ⟨⟨h2.le, h3.le⟩, hd⟩

/-- Each basis and each coefficient comes from the same finite rational domain. -/
theorem finA_radicals : {x : Radical | x.within}.Finite := by
  have f := finA_fits_finite
  have tr := f.prod (f.prod f)
  refine ((tr.image (fun (d,a,b) => Radical.single d ⟨a,b⟩)).union
    ((tr.prod tr).image fun ((d,a,b),(e,c,g)) => Radical.pair d e ⟨⟨a,b⟩,⟨c,g⟩⟩)).subset ?_
  rintro (⟨d,x⟩ | ⟨d,e,x⟩) h
  · obtain ⟨_,hd,ha,hb⟩ := h
    exact .inl ⟨(d,x.constant,x.coefficient),⟨hd,ha,hb⟩,rfl⟩
  · obtain ⟨⟨_,hd,ha,hb⟩,⟨_,_,hc,hg⟩,_,he⟩ := h
    exact .inr ⟨((d,x.constant.constant,x.constant.coefficient),
      (e,x.coefficient.constant,x.coefficient.coefficient)),⟨⟨hd,ha,hb⟩,he,hc,hg⟩,rfl⟩

theorem finA_suppliedOut (c : Ctx) (n : ℚ) (exps : List Int) (dim : Dimension) :
    {v : Value | ∃ Φ names vs, suppliedOut c Φ names n exps dim vs = some (.val v)}.Finite := by
  have amounts := finA_fits_finite.image fun p => Value.amt p (.dimension dim)
  have ratios := finA_fits_finite.image fun p => Value.amt p .ratio
  refine ((amounts.union ratios).union (finA_radicals.image fun x => Value.radical x dim)).subset ?_
  rintro v ⟨Φ,names,vs,h⟩
  unfold suppliedOut at h
  split at h
  · split at h
    · rcases symbolicAmount_cases h with ⟨_,_,bad⟩ | ⟨u,eq,ht⟩
      · contradiction
      cases Outcome.val.inj eq
      cases v with
      | amt p m => exact .inl (.inl ⟨p,ht.2,by rw [ht.1]⟩)
      | radical r d => exact .inr ⟨r,ht.2,by rw [ht.1]⟩
      | _ => exact False.elim ht
    · contradiction
  · split at h
    · split at h
      · rename_i p hp
        cases h
        split
        · exact .inl (.inr ⟨p,suppliedProduct_fits hp,rfl⟩)
        · exact .inl (.inl ⟨p,suppliedProduct_fits hp,rfl⟩)
      · simp [Ctx.raise] at h
    · contradiction

/-! ## The values of a supplied value -/

/-- The values that a supplied value of an element type may be read as are finitely many. -/
theorem finA_sup_elem {c : Ctx} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} :
    ∀ (rv : ReqVal) (e : Elem),
      {v | ∃ M rs, ReadsSup c M Φ i l Tm (.elem e) rv rs (.val v)}.Finite
  | .bool b, e => (Set.finite_singleton (Value.bool b)).subset fun v ⟨M, rs, h⟩ => by
      generalize ho : Outcome.val v = o at h
      cases h with
      | wrong => exact absurd ho.symm QuerySimGiven.raise_ne_val
      | bool => cases ho; rfl
  | .num q, e => (Set.finite_singleton (Value.num q)).subset fun v ⟨M, rs, h⟩ => by
      generalize ho : Outcome.val v = o at h
      cases h with
      | wrong => exact absurd ho.symm QuerySimGiven.raise_ne_val
      | num => cases ho; rfl
  | .text s, e => (Set.finite_singleton (Value.text s)).subset fun v ⟨M, rs, h⟩ => by
      generalize ho : Outcome.val v = o at h
      cases h with
      | wrong => exact absurd ho.symm QuerySimGiven.raise_ne_val
      | text => cases ho; rfl
  | .amount n fs, e => by
    refine (finA_suppliedOut c n (fs.map fun f => f.2.2.2) (c.prog.factorsDim fs)).subset ?_
    rintro v ⟨M, rs, h⟩
    generalize ho : Outcome.val v = o at h
    cases h with
    | wrong => exact absurd ho.symm QuerySimGiven.raise_ne_val
    | amount _ _ _ hso =>
      subst ho
      obtain ⟨vs, -, hf⟩ := BoundProof.strict_val hso
      exact ⟨_,_,_,hf⟩
  | .ratio n u, e => by
    refine Set.Subsingleton.finite ?_
    rintro v ⟨M, rs, h⟩ v' ⟨M', rs', h'⟩
    generalize ho : Outcome.val v = o at h
    generalize ho' : Outcome.val v' = o' at h'
    cases h with
    | wrong => exact absurd ho.symm QuerySimGiven.raise_ne_val
    | ratio _ hso =>
      cases h' with
      | wrong => exact absurd ho'.symm QuerySimGiven.raise_ne_val
      | ratio _ hso' =>
        rw [hso] at hso'
        simp only [Option.some.injEq] at hso'
        rw [← ho, ← ho'] at hso'
        cases hso'
        rfl
  | .range a b, e => by
    by_cases hT : ∃ r, e = .range r
    · obtain ⟨r, rfl⟩ := hT
      refine ((finA_sup_elem (c := c) (Φ := Φ) (i := i) (l := l) (Tm := Tm) a r.elem).image2 orderedRange
        (finA_sup_elem (c := c) (Φ := Φ) (i := i) (l := l) (Tm := Tm) b r.elem)).subset ?_
      rintro v ⟨M, rs, h⟩
      generalize ho : Outcome.val v = o at h
      cases h with
      | wrong => exact absurd ho.symm QuerySimGiven.raise_ne_val
      | range _ ha hb hso =>
        subst ho
        obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
        rcases vs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [rangeOut] at hf hos
        obtain ⟨rfl, rfl⟩ := hos
        exact ⟨x, ⟨M, _, ha⟩, y, ⟨M, _, hb⟩, hf⟩
    · refine Set.finite_empty.subset ?_
      rintro v ⟨M, rs, h⟩
      generalize ho : Outcome.val v = o at h
      cases h with
      | wrong => exact absurd ho.symm QuerySimGiven.raise_ne_val
      | range => exact hT ⟨_, rfl⟩
  | .list items, e => Set.finite_empty.subset fun v ⟨M, rs, h⟩ => by
      generalize ho : Outcome.val v = o at h
      cases h with
      | wrong => exact absurd ho.symm QuerySimGiven.raise_ne_val
  | .rows n, e => Set.finite_empty.subset fun v ⟨M, rs, h⟩ => by
      generalize ho : Outcome.val v = o at h
      cases h with
      | wrong => exact absurd ho.symm QuerySimGiven.raise_ne_val

/-- The outcomes of the items of a supplied list: one for each item, read from it. -/
theorem finA_items {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {e : Elem} :
    ∀ {items : List ReqVal} {rs : List Place} {os : List Outcome},
      ReadsItems c M Φ i l Tm e items rs os →
      os.length = items.length ∧ ∀ o ∈ os, ∃ x ∈ items, ∃ rs', ReadsSup c M Φ i l Tm (.elem e) x rs' o
  | [], _, _, h => by cases h; simp
  | x :: rest, _, _, h => by
    cases h with
    | cons hx hr =>
      obtain ⟨hl, hm⟩ := finA_items hr
      refine ⟨by simp [hl], ?_⟩
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨x, by simp, _, hx⟩
      · obtain ⟨y, hy, rs', h'⟩ := hm o ho
        exact ⟨y, by simp [hy], rs', h'⟩

/-- The lists that a supplied value may pass on are finitely many. -/
theorem finA_sup_finite (c : Ctx) (Φ : Frame) (i : Instance) (l : Nat) (Tm T : Ty) (rv : ReqVal) :
    {x | ∃ M rs v, ReadsSup c M Φ i l Tm T rv rs (.val v) ∧ finSkel v x}.Finite := by
  by_cases hL : ∃ e items, T = .list e ∧ rv = .list items
  · obtain ⟨e, items, rfl, rfl⟩ := hL
    have hU : (⋃ x ∈ {x | x ∈ items}, {v | ∃ M rs, ReadsSup c M Φ i l Tm (.elem e) x rs (.val v)}).Finite :=
      Set.Finite.biUnion (List.finite_toSet items) fun x _ =>
        finA_sup_elem (c := c) (Φ := Φ) (i := i) (l := l) (Tm := Tm) x e
    refine ((finA_lists (hU.image Thunk.ready) items.length)).subset ?_
    rintro y ⟨M, rs, v, h, hy⟩
    generalize ho : Outcome.val v = o at h
    cases h with
    | wrong => exact absurd ho.symm QuerySimGiven.raise_ne_val
    | list _ hi hso =>
      subst ho
      obtain ⟨vs, hos, hf⟩ := BoundProof.strict_val hso
      simp only [Option.some.injEq, Outcome.val.injEq] at hf
      subst hf
      cases hy
      obtain ⟨hlen, hmem⟩ := finA_items hi
      refine ⟨?_, ?_⟩
      · rw [List.length_map, ← hlen, hos, List.length_map]
      · intro t ht
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        have hu' : Outcome.val u ∈ vs.map Outcome.val := List.mem_map_of_mem hu
        rw [← hos] at hu'
        obtain ⟨x, hx, rs', h'⟩ := hmem _ hu'
        exact ⟨u, Set.mem_biUnion hx ⟨M, rs', h'⟩, rfl⟩
  · by_cases hR : ∃ n, rv = .rows n
    · obtain ⟨n, rfl⟩ := hR
      have hD : {dd : Nat | T = .list (.inst {dd}) ∨ T = .list (.row dd)}.Finite := by
        refine Set.Subsingleton.finite ?_
        rintro a (rfl | rfl) b (h | h)
        · simp only [Ty.list.injEq, Elem.inst.injEq, Finset.singleton_inj] at h
          exact h
        · cases h
        · cases h
        · simp only [Ty.list.injEq, Elem.row.injEq] at h
          exact h
      refine (hD.image fun dd => QuerySimGiven.rowsOf dd i.path l n).subset ?_
      rintro y ⟨M, rs, v, h, hy⟩
      generalize ho : Outcome.val v = o at h
      cases h with
      | wrong => exact absurd ho.symm QuerySimGiven.raise_ne_val
      | rowsInst hS =>
        subst hS
        cases ho
        cases hy
        exact ⟨_, Or.inl rfl, rfl⟩
      | rowsRow =>
        cases ho
        cases hy
        exact ⟨_, Or.inr rfl, rfl⟩
    · refine Set.finite_empty.subset ?_
      rintro y ⟨M, rs, v, h, hy⟩
      have h0 := h
      cases h with
      | list => exact hL ⟨_, _, rfl, rfl⟩
      | rowsInst => exact hR ⟨_, rfl⟩
      | rowsRow => exact hR ⟨_, rfl⟩
      | bool => exact fin_skel_rigid (QuerySimGiven.ReadsSup.elem_scalar h0 rfl) hy
      | num => exact fin_skel_rigid (QuerySimGiven.ReadsSup.elem_scalar h0 rfl) hy
      | text => exact fin_skel_rigid (QuerySimGiven.ReadsSup.elem_scalar h0 rfl) hy
      | amount => exact fin_skel_rigid (QuerySimGiven.ReadsSup.elem_scalar h0 rfl) hy
      | ratio => exact fin_skel_rigid (QuerySimGiven.ReadsSup.elem_scalar h0 rfl) hy
      | range => exact fin_skel_rigid (QuerySimGiven.ReadsSup.elem_scalar h0 rfl) hy

/-! ## What list operators keep -/

theorem finA_keep (ts : List Thunk) (vs : List Value) :
    (keep ts vs).length ≤ ts.length ∧ ∀ t ∈ keep ts vs, t ∈ ts := by
  unfold keep
  refine ⟨(List.length_filterMap_le _ _).trans (by simp), ?_⟩
  intro t ht
  obtain ⟨p, hp, hpt⟩ := List.mem_filterMap.mp ht
  split at hpt
  · cases hpt
    exact (List.of_mem_zip hp).1
  · cases hpt

theorem finA_insert (d : Bool) (x : Value × Thunk) :
    ∀ acc : List (Value × Thunk), (insertStable d x acc).length = acc.length + 1 ∧
      ∀ y ∈ insertStable d x acc, y = x ∨ y ∈ acc
  | [] => by simp [insertStable]
  | y :: ys => by
    obtain ⟨hl, hm⟩ := finA_insert d x ys
    have h1 : (y :: insertStable d x ys).length = (y :: ys).length + 1 ∧
        ∀ z ∈ y :: insertStable d x ys, z = x ∨ z ∈ y :: ys := by
      refine ⟨by simp [hl], ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr (by simp)
      · rcases hm z hz with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
    have h2 : (x :: y :: ys).length = (y :: ys).length + 1 ∧
        ∀ z ∈ x :: y :: ys, z = x ∨ z ∈ y :: ys := by
      refine ⟨by simp, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inl rfl
      · exact Or.inr hz
    unfold insertStable
    split <;> split
    all_goals first | exact h1 | exact h2

theorem finA_fold (d : Bool) (ts : List Thunk) :
    ∀ (zs acc : List (Value × Thunk)), (∀ z ∈ zs, z.2 ∈ ts) → (∀ z ∈ acc, z.2 ∈ ts) →
      (zs.foldl (fun acc x => insertStable d x acc) acc).length = acc.length + zs.length ∧
      ∀ z ∈ zs.foldl (fun acc x => insertStable d x acc) acc, z.2 ∈ ts
  | [], acc, _, ha => ⟨by simp, by simpa using ha⟩
  | z :: zs, acc, hz, ha => by
    obtain ⟨hl, hm⟩ := finA_insert d z acc
    have := finA_fold d ts zs (insertStable d z acc) (fun y hy => hz y (by simp [hy])) (by
      intro y hy
      rcases hm y hy with rfl | h
      · exact hz _ (by simp)
      · exact ha y h)
    simp only [List.foldl_cons]
    refine ⟨by rw [this.1, hl]; simp; omega, this.2⟩

theorem finA_sort (d : Bool) (ts : List Thunk) (ks : List Value) :
    (sortThunks d ts ks).length ≤ ts.length ∧ ∀ t ∈ sortThunks d ts ks, t ∈ ts := by
  unfold sortThunks
  obtain ⟨hl, hm⟩ := finA_fold d ts (ks.zip ts) [] (fun z hz => (List.of_mem_zip hz).2) (by simp)
  refine ⟨?_, ?_⟩
  · rw [List.length_map, hl]
    simp
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
    exact hm z hz

/-! ## The rows of `unique` and `index` -/

theorem finA_parseRows (P : Program) :
    ∀ (fuel : Nat) (vs : List Value) (rows : List (Instance × List Value)),
      P.parseRows fuel vs = some rows → rows.length ≤ vs.length ∧ ∀ r ∈ rows, Value.inst r.1 ∈ vs
  | 0, [], rows, h => by simp [Program.parseRows] at h; subst h; simp
  | 0, _ :: _, rows, h => by simp [Program.parseRows] at h
  | _ + 1, [], rows, h => by simp [Program.parseRows] at h; subst h; simp
  | fuel + 1, .inst j :: vs, rows, h => by
    simp only [Program.parseRows, Option.bind_eq_some_iff] at h
    obtain ⟨n, -, h⟩ := h
    split_ifs at h with hlt
    obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hl, hm⟩ := finA_parseRows P fuel _ rest hrest
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, List.length_drop] at hl ⊢
      omega
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop (hm r hr))
  | _ + 1, .bool _ :: _, rows, h => by simp [Program.parseRows] at h
  | _ + 1, .num _ :: _, rows, h => by simp [Program.parseRows] at h
  | _ + 1, .amt _ _ :: _, rows, h => by simp [Program.parseRows] at h
  | _ + 1, .text _ :: _, rows, h => by simp [Program.parseRows] at h
  | _ + 1, .range _ _ :: _, rows, h => by simp [Program.parseRows] at h
  | _ + 1, .list _ :: _, rows, h => by simp [Program.parseRows] at h
  | _ + 1, .keyed _ :: _, rows, h => by simp [Program.parseRows] at h

/-- A keyed value that `unique` and `index` give: its rows, at most one for each value read, each
an instance read. -/
theorem finA_keyedOut {c : Ctx} {Φ : Frame} {b : Bool} {vs : List Value} {v : Value}
    (h : keyedOut c Φ b vs = some (.val v)) {x : List Thunk} (hx : finSkel v x) :
    x.length ≤ vs.length ∧ ∀ t ∈ x, ∃ j, t = .ready (.inst j) ∧ Value.inst j ∈ vs := by
  unfold keyedOut at h
  obtain ⟨rows, hrows, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hl, hm⟩ := finA_parseRows c.prog _ vs rows hrows
  have hk : finSkel (.keyed rows) x → x.length ≤ vs.length ∧
      ∀ t ∈ x, ∃ j, t = .ready (.inst j) ∧ Value.inst j ∈ vs := by
    intro hx
    cases hx
    refine ⟨by simpa using hl, ?_⟩
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact ⟨r.1, rfl, hm r hr⟩
  by_cases h1 : emptyParts rows ≠ [] ∨ (b = true ∧ ¬ Distinct rows)
  · simp only [h1, ↓reduceIte] at h
    unfold Ctx.raiseAll violationOf at h
    split at h <;> simp at h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : Distinct rows
    · simp only [h2, ↓reduceIte] at h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Outcome.val.injEq] at h
        subst h
        cases hx
      · simp only [↓reduceIte, Option.some.injEq, Outcome.val.injEq] at h
        subst h
        exact hk hx
    · simp only [h2, ↓reduceIte, Option.some.injEq, Outcome.val.injEq] at h
      subst h
      cases hx

/-- The most key parts of the definitions of a program, together. -/
def finAKeys (P : Program) : Nat := (P.definitions.map fun D => D.key.length).sum

theorem finA_keyPlaces {P : Program} {j : Instance} {ps : List Place}
    (h : keyPlaces P j = some ps) : ps.length ≤ finAKeys P := by
  unfold keyPlaces at h
  obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
  rw [← (List.mapM_eq_some_iff_forall₂.mp h).length_eq]
  exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hD))

end Rank

end QueryDepthW

end Lemma.Ir
