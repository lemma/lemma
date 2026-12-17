module

public import Proofs.Math.UnitAmounts
public import Proofs.ListKeys
public import Proofs.ProvenanceTheorem
public import Proofs.Determinism

/-! Theorem 6, units: what the primitives and the products of unit sizes do with the
dimensions of amounts. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem view_make_num (a : ℚ) (d : Dimension) : view (make (.num a) d) = some (.num a, d) := by
  by_cases h : d = 0 <;> simp [make, h, view]

theorem view_num (q : ℚ) : view (.num q) = some (.num q, 0) := rfl

theorem exact_ok {k : ℚ → Sc} {d : Dimension} {q : ℚ} {r : Res} (h : exact k d q = r) :
    r = .error .beyondExact ∨ r = .ok (make (k q) d) := by
  unfold exact at h
  by_cases hf : Fits q
  · right; simp [hf] at h; exact h.symm
  · left; simp [hf] at h; exact h.symm

theorem mapM_view_two {x y : Value} {s t : Sc} {d e : Dimension} (hx : view x = some (s, d))
    (hy : view y = some (t, e)) : [x, y].mapM view = some [(s, d), (t, e)] := by
  simp [hx, hy]

theorem unitProduct_pos : ∀ (l : List (ℚ × Int)) (acc p : ℚ), 0 < acc → (∀ x ∈ l, 0 < x.1) →
    unitProduct acc l = .ok p → 0 < p
  | [], acc, p, h, _, hp => by
    simp only [unitProduct, Except.ok.injEq] at hp
    subst hp
    exact h
  | (s, k) :: rest, acc, p, h, hl, hp => by
    unfold unitProduct at hp
    have hs : 0 < s := hl (s, k) List.mem_cons_self
    by_cases h1 : Fits (s ^ k)
    · by_cases h2 : Fits (acc * s ^ k)
      · simp only [h1, h2, ite_true] at hp
        exact unitProduct_pos rest _ p (mul_pos h (zpow_pos hs k))
          (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hp
      · simp [h1, h2] at hp
    · simp [h1] at hp

theorem dimensionsAdd (δ : Precision) : DimensionsAdd δ := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b d e r h
    have hv := mapM_view_two (view_make_num a d) (view_make_num b e)
    simp only [Op.apply, hv, Option.some.injEq] at h
    exact exact_ok h
  · intro a b d e hb r h
    have hv := mapM_view_two (view_make_num a d) (view_make_num b e)
    simp only [Op.apply, hv, divided, hb, ite_false, Option.some.injEq] at h
    exact exact_ok h
  · intro a n d hd r h
    have hv := mapM_view_two (view_make_num a d) (view_num (n : ℚ))
    have hex : ∃ m : Int, (m : ℚ) = (n : ℚ) := ⟨n, rfl⟩
    simp only [Op.apply, hv, ite_true, powered, hd, ite_false, hex, dite_true] at h
    have hc : hex.choose = n := Int.cast_injective hex.choose_spec
    by_cases hz : a = 0 ∧ n < 0
    · simp only [hc, hz, and_self, ite_true, Option.some.injEq] at h
      right; left; exact h.symm
    · simp only [hc, hz, ite_false, Option.some.injEq] at h
      rcases exact_ok h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem amountsOfOneMeasure (δ : Precision) : AmountsOfOneMeasure δ := by
  intro op a b m m' hop h
  cases m <;> cases m' <;> rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Op.apply, view]

theorem stepsOfOneMeasure (δ : Precision) : StepsOfOneMeasure δ := by
  intro op a s m m' hop h
  cases m <;> cases m' <;> rcases hop with rfl | rfl | rfl <;> simp_all [Op.apply, view]

/-- Two places that hold `x` and `y` are read as `[x, y]`. -/
theorem gets_pair {M : Memo} {π π' : Place} {x y : Outcome} {os : List Outcome}
    (hx : M π = some x) (hy : M π' = some y) (h : Gets M [π, π'] os) : os = [x, y] := by
  cases h with
  | cons h1 hr =>
    cases hr with
    | cons h2 hr' =>
      cases hr'
      rw [hx, Option.some.injEq] at h1
      rw [hy, Option.some.injEq] at h2
      rw [h1, h2]

theorem strict_two_vals (x y : Value) (f : List Value → Option Outcome) :
    strict [.val x, .val y] f = f [x, y] := by
  simp [strict, Outcome.IsVal, Outcome.value?]

private theorem scaled_divide (c : Ctx) (Φ : Frame) {n d : ℚ} (hn : Fits n)
    (y : Quadratic d) (hw : y.within) (hk : y.coefficient ≠ 0) (hd : d ≠ 0)
    (hy : y.value ≠ 0) (dim : Dimension) :
    primOut c Φ .div [make ((Quadratic.rational n).mul y).simplify dim,
      .radical (.single d y) dim] = some (.val (.num n)) := by
  obtain ⟨hc,he⟩ := Quadratic.cancel_nonzero_scale n hn y hk hy
  have fit : ((Quadratic.rational n).mul y).divisionFits y := .inl hc
  have hz : Fits 0 := by
    have := FUnit.fits_one.2
    simpa [Fits] using this
  have valid : (Quadratic.rational (d := d) n).within := ⟨hw.1,hw.2.1,hn,hz⟩
  have combined : Quadratic.combine .div ((Quadratic.rational n).mul y) y =
      some (.single d (.rational n)) := by
    simp [Quadratic.combine,fit,he]
  have result : reducedResult 0 (some (.single d (.rational n))) =
      .ok (.num n) := by
    simp only [reducedResult,Radical.within,valid,ite_true]
    simp [Radical.simplify,Quadratic.simplify,
      Quadratic.rational,make]
  by_cases zero : n = 0
  · subst n
    have eq : (Quadratic.rational 0).mul y = .rational 0 := by
      simp [Quadratic.rational,Quadratic.mul]
    rw [eq] at combined ⊢
    have vv := mapM_view_two (view_make_num 0 dim)
      (show view (.radical (.single d y) dim) = some (.radical (.single d y),dim) from rfl)
    rw [show (Quadratic.rational (d := d) 0).simplify = .num 0 by
      simp [Quadratic.simplify,Quadratic.rational]]
    simp [primOut,Op.apply,vv,algebraic,resultDim,reduction,combined,result]
  · have eq : ((Quadratic.rational n).mul y).simplify =
        .radical (.single d ((Quadratic.rational n).mul y)) := by
      simp [Quadratic.simplify,Quadratic.rational,Quadratic.mul,hk,hd,zero]
    rw [eq]
    have basis : y.inBasis d = some y := by simp [Quadratic.inBasis]
    simp [primOut,Op.apply,make,view,algebraic,resultDim,reduction,Quadratic.arithmetic,
      basis,combined,result]

private theorem scaled_mul (c : Ctx) (Φ : Frame) {n d : ℚ} (y : Quadratic d)
    (dim : Dimension) {a : Value}
    (h : primOut c Φ .mul [.num n, .radical (.single d y) dim] = some (.val a)) :
    a = make ((Quadratic.rational n).mul y).simplify dim := by
  have vv := mapM_view_two
    (show view (.num n) = some (.num n,0) from rfl)
    (show view (.radical (.single d y) dim) = some (.radical (.single d y),dim) from rfl)
  by_cases fits : (Quadratic.rational n).productFits y
  · by_cases valid : (Radical.single d ((Quadratic.rational n).mul y)).within
    · simpa [primOut,Op.apply,vv,algebraic,resultDim,reduction,Quadratic.combine,fits,
        reducedResult,valid,Radical.simplify] using h.symm
    · simp [primOut,Op.apply,vv,algebraic,reduction,Quadratic.combine,fits,
        reducedResult,valid,Ctx.raise] at h
  · simp [primOut,Op.apply,vv,algebraic,reduction,Quadratic.combine,fits,
      reducedResult,Ctx.raise] at h

private theorem unit_shape {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {es : List Int}
    {dim : Dimension} {vs : List Value} {v : Value} (hl : names.length = es.length)
    (h : unitOut c Φ names es dim vs = some (.val v)) :
    (∃ p, 0 < p ∧ v = .amt p (.dimension dim)) ∨
    (∃ (d : ℚ) (y : Quadratic d) (D : Dimension), y.within ∧ y.coefficient ≠ 0 ∧ d ≠ 0 ∧ y.value ≠ 0 ∧
      v = .radical (.single d y) D) ∨ (∃ (d e : ℚ) (y : Biquadratic d e) (D : Dimension), v = .radical (.pair d e y) D) := by
  obtain ⟨qs,_,_,pos,mag⟩ := unitOut_real hl h
  have hp : 0 < ((qs.zip es).map fun p => p.1 ^ p.2).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact zpow_pos (pos _ (List.of_mem_zip hp).1) _
  cases eq : vs.mapM numOf with
  | some rs =>
    obtain ⟨_,p,_,rfl⟩ := unitProducts c Φ names es dim vs rs v eq h
    change some (p : ℝ) = _ at mag
    rw [← Option.some.inj mag] at hp
    exact .inl ⟨p,by exact_mod_cast hp,rfl⟩
  | none =>
    simp only [unitOut,eq,hl,ite_true] at h
    rcases symbolicAmount_cases h with ⟨_,_,bad⟩ | ⟨w,ew,hw⟩
    · contradiction
    cases Outcome.val.inj ew
    cases v with
    | amt p m =>
      change some (p : ℝ) = _ at mag
      rw [← Option.some.inj mag] at hp
      exact .inl ⟨p,by exact_mod_cast hp,by rw [hw.1]⟩
    | radical x D =>
      cases x with
      | pair => exact .inr (.inr ⟨_,_,_,_,rfl⟩)
      | single d y =>
        obtain ⟨valid,nonzero⟩ := symbolicAmount_single h
        change some y.value = _ at mag
        rw [← Option.some.inj mag] at hp
        exact .inr (.inl ⟨_,_,_,valid,fun e => nonzero (.inl e),fun e => nonzero (.inr e),hp.ne',rfl⟩)
    | _ => exact False.elim hw

theorem amountOverUnit : AmountOverUnit := by
  intro c M Φ n fs u a o ru rm rd hn hnM huM hu haM hmul hdiv
  cases hmul with
  | prim h mul =>
    rw [gets_pair hnM huM h, strict_two_vals] at mul
    cases hdiv with
    | prim h div =>
      rw [gets_pair haM huM h, strict_two_vals] at div
      cases hu with
      | unit h hs ho =>
        rcases strict_cases ho with ⟨S, h', hS⟩ | ⟨vs, hm, hf⟩
        · cases hS
        rcases unit_shape (by simp) hf with
          ⟨p,hpos,rfl⟩ | ⟨d,y,dim,hw,hk,hd,hy,rfl⟩ | ⟨d,e,y,dim,rfl⟩
        · have hp0 := hpos.ne'
          generalize hd : c.prog.factorsDim _ = dim at mul div
          have hvu : view (.amt p (.dimension dim)) = some (.num p, dim) := rfl
          have hv := mapM_view_two (view_num n) hvu
          by_cases fits : Fits (n * p)
          · simp only [primOut, Op.apply, hv, exact, fits, ite_true, zero_add, Option.map_some,
              Option.some.injEq, Outcome.val.injEq] at mul
            subst a
            have hv' := mapM_view_two (view_make_num (n * p) dim) hvu
            simp only [primOut, Op.apply, hv', divided, hp0, ite_false, exact, sub_self, mul_div_assoc,
              div_self hp0, mul_one, hn, ite_true, Option.map_some, Option.some.injEq] at div
            rw [← div]
            simp [make]
          · simp [primOut, Op.apply, hv, exact, fits, Ctx.raise] at mul
        · rw [scaled_mul c Φ y dim mul,scaled_divide c Φ hn y hw hk hd hy dim] at div
          exact (Option.some.inj div).symm
        · simp [primOut,Op.apply,view,algebraic,reduction,reducedResult,Ctx.raise] at mul

theorem tablesLinked (P : Program) (A : Annotations) : TablesLinked P A :=
  fun hw m hm => (hw.2.1 m).2 hm

theorem derivedTablesLinked (P : Program) (A : Annotations) : DerivedTablesLinked P A :=
  fun hw d D hD t ht fs hfs r hr => ((hw.2.2 d D hD).2.2 t ht r hr).2.2.2 fs hfs

theorem sizePlaces_length_le (names : List (Nat × Nat)) (os : List Outcome) :
    (sizePlaces names os).length ≤ names.length := by
  unfold sizePlaces
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem mapM_value_append {os os' : List Outcome} {vs : List Value}
    (h : (os ++ os').mapM Outcome.value? = some vs) :
    ∃ vo vo', os.mapM Outcome.value? = some vo ∧ os'.mapM Outcome.value? = some vo' ∧
      vs = vo ++ vo' := by
  rw [List.mapM_append] at h
  obtain ⟨vo, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vo', h2, h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨vo, vo', h1, h2, (Option.some.inj h).symm⟩

/-- The places of the sizes of the units of a `unit`, read in their instances, with the numbers they
give. -/
theorem unit_sizes_aux (M : Memo) (Φ : Frame) :
    ∀ (fs : List (Expr × Nat × Nat × Int)) (os osS : List Outcome) (vo vS : List Value)
      (qs : List ℝ),
    Gets M (fs.map fun f => (⟨Φ, f.1⟩ : Place)) os →
    Gets M (sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) osS →
    os = vo.map Outcome.val → osS = vS.map Outcome.val → vS.mapM Value.magnitude = some qs →
    qs.length = fs.length →
    ∀ p ∈ fs.zip qs, ∃ (j : Instance) (w : Value), M ⟨Φ, p.1.1⟩ = some (.val (.inst j)) ∧
      M ⟨j.sizeFrame, .sizeOf p.1.2.1 p.1.2.2.1⟩ = some (.val w) ∧ w.magnitude = some p.2 := by
  intro fs
  induction fs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ p hp; simp at hp
  | cons f fs' ih =>
    intro os osS vo vS qs hg hs ho hos hq hl p hp
    cases hg with
    | @cons π ps o os' h1 hr =>
    cases vo with
    | nil => simp at ho
    | cons x vo' =>
    simp only [List.map_cons, List.cons.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    by_cases hx : ∃ j, x = .inst j
    · obtain ⟨j, rfl⟩ := hx
      simp only [List.map_cons, sizePlaces, List.zip_cons_cons, List.filterMap_cons] at hs
      cases hs with
      | @cons π2 ps2 o1 osS' h2 hr2 =>
      cases vS with
      | nil => simp at hos
      | cons w vS' =>
      simp only [List.map_cons, List.cons.injEq] at hos
      obtain ⟨rfl, rfl⟩ := hos
      simp only [List.mapM_cons, Option.bind_eq_bind] at hq
      obtain ⟨q0, hq0, hq⟩ := Option.bind_eq_some_iff.mp hq
      obtain ⟨qs', hqs', hq⟩ := Option.bind_eq_some_iff.mp hq
      simp only [Option.pure_def, Option.some.injEq] at hq
      subst hq
      simp only [List.length_cons, add_left_inj] at hl
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨j, w, h1, h2, hq0⟩
      · exact ih _ _ vo' vS' qs' hr hr2 rfl rfl hqs' hl p hp
    · exfalso
      have hsp : sizePlaces ((f :: fs').map fun f => (f.2.1, f.2.2.1)) (Outcome.val x :: vo'.map Outcome.val) =
          sizePlaces (fs'.map fun f => (f.2.1, f.2.2.1)) (vo'.map Outcome.val) := by
        cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ hx
      rw [hsp] at hs
      have h1 := ListKeysProof.gets_length hs
      have h2 := sizePlaces_length_le (fs'.map fun f => (f.2.1, f.2.2.1)) (vo'.map Outcome.val)
      have h3 := ListKeysProof.mapM_length_some hq
      have h4 := congrArg List.length hos
      simp only [List.length_map, List.length_cons] at h1 h2 h3 h4 hl
      omega

/-- The outcome of a size of a unit that is a value is the value of the expression of its row, which
is a number greater than zero. -/
theorem sizeOf_val {c : Ctx} {es : List Entry} (hA : IsAnswer c es) {j : Instance} {m u : Nat}
    {w : Value} (h : Memo.ofEntries es ⟨j.sizeFrame, .sizeOf m u⟩ = some (.val w)) :
    ∃ (D : Definition) (sz : Expr), c.prog.definitions[j.definition]? = some D ∧
      D.size m u = some sz ∧ Memo.ofEntries es ⟨j.sizeFrame, sz⟩ = some (.val w) := by
  have h' : Memo.ofEntries (es.take es.length) ⟨j.sizeFrame, .sizeOf m u⟩ = some (.val w) := by
    simpa using h
  obtain ⟨k, a, _, hk, hpl, hout⟩ := Memo.ofEntries_take h'
  have hst := hA.2 k a hk
  generalize a.reads = rd at hst
  rw [hpl, hout] at hst
  cases hst with
  | @sizeOf _ _ _ D' e' oe _ hΦ hD he hm ho =>
    obtain ⟨_, _, _, rfl⟩ := sizeOut_val ho
    exact ⟨D', e', hD, he, Memo.ofEntries_prefix hm⟩

/-- `UnitSizes` holds of every answer. -/
theorem unitSizes (c : Ctx) (es : List Entry) (hA : IsAnswer c es) : UnitSizes c es := by
  intro e he Φ fs result hpl hout
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hst := hA.2 i e hi
  generalize e.reads = rd at hst
  rw [hpl, hout] at hst
  cases hst with
  | unit hg hs ho =>
    rename_i os osS
    rcases FPrim.strict_cases ho with ⟨S, hS, h⟩ | ⟨vs, hvs, hf⟩
    · cases h
    · obtain ⟨vo, vS, hvo, hvS, rfl⟩ := mapM_value_append hvs
      have hlen : vo.length = fs.length := by
        have h1 := ListKeysProof.mapM_length_some hvo
        have h2 := ListKeysProof.gets_length hg
        simp only [List.length_map] at h2
        omega
      rw [List.drop_left' hlen] at hf
      obtain ⟨qs, hq, hql, hpos, hv⟩ := unitOut_real (by simp) hf
      have hos := ListKeysProof.mapM_value_eq hvo
      have hosS := ListKeysProof.mapM_value_eq hvS
      have hl : qs.length = fs.length := by simpa using hql
      refine ⟨qs, hl, hpos, ?_, hv⟩
      intro pr hpr
      obtain ⟨j, w, h1, h2, h3⟩ := unit_sizes_aux _ Φ fs os osS vo vS _ hg hs hos hosS hq hl pr hpr
      obtain ⟨D, sz, hD, hsz, hm⟩ := sizeOf_val hA (Memo.ofEntries_prefix h2)
      exact ⟨j, D, sz, w, Memo.ofEntries_prefix h1, hD, hsz, hm, h3⟩

end Lemma.Ir
