module

public import Specification.Ir.Soundness
public import Proofs.ListKeys
public import Proofs.ProvenanceTheorem
public import Proofs.Determinism

/-! Theorem 6, units (`CORE.md` 6): what the primitives and the products of unit sizes do with the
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

theorem amountOverUnit (δ : Precision) : AmountOverUnit δ := by
  intro n q d hn hq _ hpos
  have hq0 : q ≠ 0 := hpos.ne'
  have hv := mapM_view_two (view_make_num (n * q) d) (view_make_num q d)
  simp only [Op.apply, hv, divided, hq0, ite_false, exact, sub_self, div_eq_mul_inv]
  simp [hq0, hn, make]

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

theorem unitOut_val {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {exps : List Int}
    {dim : Dimension} {vs : List Value} {v : Value}
    (h : unitOut c Φ names exps dim vs = some (.val v)) :
    ∃ qs, vs.mapM numOf = some qs ∧ qs.length = names.length ∧ (∀ q ∈ qs, 0 < q) ∧
      ∃ p, unitProduct 1 (qs.zip exps) = .ok p ∧ v = .amt p (.dimension dim) := by
  unfold unitOut at h
  obtain ⟨qs, hq, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases hc : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    refine ⟨qs, hq, hc.1, hc.2, ?_⟩
    cases hp : unitProduct 1 (qs.zip exps) with
    | ok p =>
      rw [hp] at h
      simp only [Option.some.injEq, Outcome.val.injEq] at h
      exact ⟨p, rfl, h.symm⟩
    | error e => simp [hp, Ctx.raise] at h
  · simp [hc] at h

theorem unitProducts : UnitProducts := by
  intro c Φ names exps dim vs qs v hq h
  obtain ⟨qs', hq', _, hpos, hp⟩ := unitOut_val h
  rw [hq] at hq'
  cases hq'
  exact ⟨hpos, hp⟩

theorem suppliedProducts : SuppliedProducts := by
  intro c Φ names n exps dim vs qs v hq h
  simp only [suppliedOut, hq, Option.bind_some] at h
  by_cases hc : qs.length = names.length ∧ ∀ q ∈ qs, 0 < q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    refine ⟨hc.2, ?_⟩
    cases hp : suppliedProduct n (qs.zip exps) with
    | ok p =>
      rw [hp] at h
      simp only [Option.some.injEq, Outcome.val.injEq] at h
      exact ⟨p, rfl, h.symm⟩
    | error e => simp [hp, Ctx.raise] at h
  · simp [hc] at h

theorem tablesLinked (P : Program) (A : Annotations) : TablesLinked P A :=
  fun hw m hm => (hw.2.1 m).2 hm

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
      (qs : List ℚ),
    Gets M (fs.map fun f => (⟨Φ, f.1⟩ : Place)) os →
    Gets M (sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os) osS →
    os = vo.map Outcome.val → osS = vS.map Outcome.val → vS.mapM numOf = some qs →
    qs.length = fs.length →
    ∀ p ∈ fs.zip qs, ∃ (j : Instance) (w : Value), M ⟨Φ, p.1.1⟩ = some (.val (.inst j)) ∧
      M ⟨j.sizeFrame, .sizeOf p.1.2.1 p.1.2.2.1⟩ = some (.val w) ∧ numOf w = some p.2 := by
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
    refine ⟨D', e', hD, he, ?_⟩
    cases oe with
    | violation S hS => simp [sizeOut] at ho
    | val v =>
      simp only [sizeOut] at ho
      cases hn : numOf v with
      | none => simp [hn] at ho
      | some q =>
        simp only [hn] at ho
        by_cases hq : q ≤ 0
        · simp [hq, Ctx.raise] at ho
        · simp only [hq, ite_false, Option.some.injEq, Outcome.val.injEq] at ho
          subst ho
          exact Memo.ofEntries_prefix hm

/-- `UnitSizes` holds of every answer. -/
theorem unitSizes (c : Ctx) (es : List Entry) (hA : IsAnswer c es) : UnitSizes c es := by
  intro e he Φ fs q m hpl hout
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
      obtain ⟨qs, hq, hql, hpos, p, hp, hv⟩ := unitOut_val hf
      simp only [Value.amt.injEq] at hv
      obtain ⟨rfl, -⟩ := hv
      have hos := ListKeysProof.mapM_value_eq hvo
      have hosS := ListKeysProof.mapM_value_eq hvS
      simp only [List.length_map] at hql
      refine ⟨qs, hql, hpos, ?_, hp⟩
      intro pr hpr
      obtain ⟨j, w, h1, h2, h3⟩ := unit_sizes_aux _ Φ fs os osS vo vS qs hg hs hos hosS hq hql pr hpr
      obtain ⟨D, sz, hD, hsz, hm⟩ := sizeOf_val hA (Memo.ofEntries_prefix h2)
      exact ⟨j, D, sz, w, Memo.ofEntries_prefix h1, hD, hsz, hm, h3⟩

end Lemma.Ir
