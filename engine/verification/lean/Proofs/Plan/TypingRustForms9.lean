module
public import Proofs.Plan.TypingRustForms8
public import Proofs.Plan.PremisesRepFun

/-! `unit` of `Typer::combine`: `instance_set`, `factor_ok`, `all_have_unit`,
`one_instance_per_measure` and `unit_type`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link

open Classical

/-- `find_size` finds a size exactly when `Definition.size` does. -/
theorem typ_find_size_isSome {nodes : List ir.program.Node} {rd : ir.program.Definition}
    {D : Definition} (hdef : DefRep nodes rd D) {m u : Usize} {ml ul : Nat} (hm : NatRep m ml)
    (hu : NatRep u ul) :
    plan.measures.find_size rd m u ⦃ r => r.isSome = true ↔ (D.size ml ul).isSome = true ⦄ := by
  refine spec_mono (typ_find_size rd m u) ?_
  intro r hr
  have hrelT := typ_find_rel hdef.2.2 (fun t => decide (t.measure = m))
    (fun t => decide (t.measure = ml)) (fun a b h => by
      simp only [decide_eq_decide]; exact typ_natrep_eq h.1 hm)
  unfold Definition.size
  cases hT : D.tables.find? (fun t => decide (t.measure = ml)) with
  | none =>
    rw [hT] at hrelT
    have := typ_optRep_none_r hrelT
    cases r with
    | none => simp
    | some e =>
      obtain ⟨tb, x, hf, -, -⟩ := hr
      rw [this] at hf; cases hf
  | some T =>
    rw [hT] at hrelT
    obtain ⟨tb, htb, htr⟩ := typ_optRep_some' hrelT
    have hrelR := typ_find_rel htr.2 (fun x => decide (x.name = u))
      (fun x => decide (x.name = ul)) (fun a b h => by
        simp only [decide_eq_decide]; exact typ_natrep_eq h.1 hu)
    cases r with
    | none =>
      have := hr tb htb
      rw [this] at hrelR
      have h2 := typ_optRep_none hrelR
      simp [h2]
    | some e =>
      obtain ⟨tb', x, hf, hx, -⟩ := hr
      rw [htb] at hf; cases hf
      rw [hx] at hrelR
      obtain ⟨X, hX, -⟩ := typ_optRep_some hrelR
      simp [hX]

theorem typ_all_have_unit {rp ra P A} (hI : PlanInputs rp ra P A)
    {sv : alloc.vec.Vec Usize} {sl : Finset Nat} (hs : SetRep sv sl) {m u : Usize} {ml ul : Nat}
    (hm : NatRep m ml) (hu : NatRep u ul) :
    plan.typing.forms.Typer.all_have_unit rp (alloc.vec.Vec.deref sv) m u ⦃ r =>
      r = true ↔ ∀ d ∈ sl, (((P.definitions[d]?).bind (·.size ml ul)).isSome = true) ⦄ := by
  unfold plan.typing.forms.Typer.all_have_unit plan.typing.forms.Typer.all_have_unit_loop
  have hn : (Slice.len (alloc.vec.Vec.deref sv)).val = sv.val.length := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hl := typ_loop_all (n := sv.val.length) (ok1 := true) (Slice.len (alloc.vec.Vec.deref sv)) hn
    (fun k => do
      let i1 ← Slice.index_usize (alloc.vec.Vec.deref sv) k
      if i1 < alloc.vec.Vec.len rp.definitions then
        (do
          let d ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            ir.program.Definition) rp.definitions i1
          let o ← plan.measures.find_size d m u
          ok (core.option.Option.is_some o))
      else ok false)
    (fun j => ∃ x, sv.val[j]? = some x ∧
      (((P.definitions[x.val]?).bind (·.size ml ul)).isSome = true)) ?_
    (fun ok1 i => plan.typing.forms.Typer.all_have_unit_loop.body rp (alloc.vec.Vec.deref sv)
      m u ok1 i) (by typ_body plan.typing.forms.Typer.all_have_unit_loop.body) 0#usize (by simp)
  · refine spec_mono hl ?_
    intro r hr
    rw [hr]
    simp only [true_and]
    rw [← typ_setrep_forall hs (fun d => (((P.definitions[d]?).bind (·.size ml ul)).isSome = true))]
    constructor
    · intro h j hj; exact h j (Nat.zero_le _) hj
    · intro h j _ hj; exact h j hj
  · intro _ k hk
    have hg : (alloc.vec.Vec.deref sv).val[k.val]? = some sv.val[k.val] := by
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
    rw [typ_slice_index _ k _ hg]
    simp only [bind_ok]
    have hxN : NatRep sv.val[k.val] sv.val[k.val].val :=
      ⟨rfl, hs.2.1 _ (by simp [ids]; exact ⟨_, List.getElem_mem hk, rfl⟩)⟩
    have hgx : sv.val[k.val]? = some sv.val[k.val] := by simp [hk]
    generalize sv.val[k.val] = x at hxN hgx
    have hxiff : (∃ y, sv.val[k.val]? = some y ∧
        (((P.definitions[y.val]?).bind (·.size ml ul)).isSome = true)) ↔
        (((P.definitions[x.val]?).bind (·.size ml ul)).isSome = true) := by
      constructor
      · rintro ⟨y, hy, h⟩; rw [hgx] at hy; cases hy; exact h
      · intro h; exact ⟨x, hgx, h⟩
    rw [hxiff]
    obtain ⟨hD1, hD2⟩ := typ_def_of hI.1 hxN
    cases hD : P.definitions[x.val]? with
    | none =>
      have hn := hD2 hD
      have : ¬ x < alloc.vec.Vec.len rp.definitions := by
        intro hlt
        have : x.val < rp.definitions.val.length := hlt
        have := List.getElem?_eq_none_iff.mp hn
        omega
      simp only [this, ↓reduceIte]
      refine (spec_ok _).mpr ?_
      simp
    | some D =>
      obtain ⟨rd, hrd, hdef⟩ := hD1 D hD
      have hlt : x < alloc.vec.Vec.len rp.definitions := by
        have : x.val < rp.definitions.val.length := by
          by_contra hc; rw [List.getElem?_eq_none_iff.mpr (by omega)] at hrd; simp at hrd
        exact this
      simp only [hlt, ↓reduceIte, typ_vec_index _ _ _ hrd, bind_ok]
      refine spec_bind (typ_find_size_isSome hdef hm hu) ?_
      intro r hr
      refine (spec_ok _).mpr ?_
      simpa [core.option.Option.is_some] using hr

theorem typ_instance_set (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {D : Nat}
    (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D) {t : ir.syntax.Ty} {K : Ty}
    (ht : TyRep t K) :
    ∃ o, plan.typing.forms.Typer.instance_set self rp t = .ok o ∧
      OptRep (fun (v : alloc.vec.Vec Usize) s => SetRep v s) o (Typing.instanceSet P D K) := by
  unfold plan.typing.forms.Typer.instance_set
  rcases typ_elem_of_cases N ht with ⟨E, e, rfl, he, her⟩ | ⟨hn, he⟩
  · rw [he]
    simp only [bind_ok]
    cases e <;> cases E
    all_goals try (exfalso; revert her; simp [ElemRep]; done)
    · exact ⟨none, by simp, by simp [Typing.instanceSet, OptRep]⟩
    · exact ⟨none, by simp, by simp [Typing.instanceSet, OptRep]⟩
    · exact ⟨none, by simp, by simp [Typing.instanceSet, OptRep]⟩
    · exact ⟨none, by simp, by simp [Typing.instanceSet, OptRep]⟩
    · exact ⟨none, by simp, by simp [Typing.instanceSet, OptRep]⟩
    · rename_i sv s
      dsimp only
      refine ⟨some sv, by simp [typ_to_vec], ?_⟩
      simp only [Typing.instanceSet]
      exact her
    · rename_i d dl
      dsimp only
      obtain ⟨v, hv, hvr⟩ := N.single _ _ her
      rw [hv]
      simp only [bind_ok]
      obtain ⟨b, hb, hbi⟩ := typ_wf_elem N self (ir.syntax.Elem.Inst v) (E := .inst {dl}) hI hD hvr
      rw [hb]
      simp only [bind_ok]
      by_cases hbt : b = true
      · simp only [hbt, ↓reduceIte]
        exact ⟨some v, rfl, by simp [Typing.instanceSet, hbi.mp hbt, OptRep]; exact hvr⟩
      · have : ¬ Elem.WF P D (.inst {dl}) := fun h => hbt (hbi.mpr h)
        simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        exact ⟨none, rfl, by simp [Typing.instanceSet, this, OptRep]⟩
  · rw [he]
    refine ⟨none, by simp, ?_⟩
    cases K <;> simp_all [Typing.instanceSet, OptRep]

theorem typ_factor_ok (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {D : Nat}
    (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D) {f : ir.program.Factor}
    {e : Expr} {m u : Nat} {z : Int} (hm : NatRep f.measure m) (hu : NatRep f.unit u)
    (hz : IntRep f.exponent z) {kid : ir.syntax.Ty} {K : Ty} (hk : TyRep kid K) :
    Decides (plan.typing.forms.Typer.factor_ok self rp f kid)
      (Typing.factorOk P D (e, m, u, z) K) := by
  unfold plan.typing.forms.Typer.factor_ok
  have hlen : rp.measures.val.length = P.measures.length := hI.1.2.1.length_eq
  by_cases h1 : f.measure ≥ alloc.vec.Vec.len rp.measures
  · simp only [h1, ↓reduceIte]
    refine ⟨false, rfl, ?_⟩
    have : ¬ m < P.measures.length := by
      have : f.measure.val ≥ rp.measures.val.length := h1
      have := hm.1; omega
    simp [Typing.factorOk, this]
  · have hlt : m < P.measures.length := by
      have : f.measure.val < rp.measures.val.length := by
        have : ¬ f.measure.val ≥ rp.measures.val.length := h1
        omega
      have := hm.1; omega
    simp only [h1, ↓reduceIte]
    by_cases h2 : f.exponent = 0#i64
    · simp only [h2, ↓reduceIte]
      refine ⟨false, rfl, ?_⟩
      have : z = 0 := by rw [← hz.1, h2]; rfl
      simp [Typing.factorOk, this]
    · have hz0 : z ≠ 0 := by
        intro h; apply h2
        exact IScalar.eq_of_val_eq (by rw [hz.1, h]; rfl)
      simp only [h2, ↓reduceIte]
      obtain ⟨o, ho, hor⟩ := typ_instance_set N self hI hD hk
      rw [ho]
      simp only [bind_ok]
      cases hS : Typing.instanceSet P D K with
      | none =>
        rw [hS] at hor
        have := typ_optRep_none_r hor
        subst this
        exact ⟨false, rfl, by simp [Typing.factorOk, hlt, hz0, hS]⟩
      | some s =>
        rw [hS] at hor
        obtain ⟨sv, rfl, hsv⟩ := typ_optRep_some' hor
        simp only
        refine PremDecides_of_spec (spec_mono (typ_all_have_unit hI hsv hm hu) ?_)
        intro b hb
        rw [hb]
        constructor
        · intro h; exact ⟨hlt, hz0, s, hS, h⟩
        · rintro ⟨-, -, s', hs', h⟩
          rw [hS] at hs'; cases hs'; exact h

theorem typ_factors_nth {nodes : List ir.program.Node} (rf : List ir.program.Factor)
    {lf : List (Expr × Nat × Nat × Int)} (h : FactorsRep nodes rf lf) :
    rf.length = lf.length ∧ ∀ j, j < rf.length → ∃ f e m u z, rf[j]? = some f ∧
      lf[j]? = some (e, m, u, z) ∧ ExprRep nodes f.instance.val e ∧ NatRep f.measure m ∧
      NatRep f.unit u ∧ IntRep f.exponent z := by
  induction rf generalizing lf with
  | nil => cases h; simp
  | cons a xs ih =>
    cases h with
    | cons he hm hu hz hr =>
      obtain ⟨ih1, ih2⟩ := ih hr
      refine ⟨by simp [ih1], fun j hj => ?_⟩
      cases j with
      | zero => exact ⟨_, _, _, _, _, by simp, by simp, he, hm, hu, hz⟩
      | succ j =>
        obtain ⟨f, e, m, u, z, h1, h2, h3, h4, h5, h6⟩ := ih2 j (by simpa using hj)
        exact ⟨f, e, m, u, z, by simpa using h1, by simpa using h2, h3, h4, h5, h6⟩

theorem typ_expr_eq {nodes : List ir.program.Node} (hwf : WfExprs nodes) {i j : Nat} {e e' : Expr}
    (hi : ExprRep nodes i e) (hj : ExprRep nodes j e') : i = j ↔ e = e' := by
  constructor
  · rintro rfl; exact PremRep_functional hwf.1 i e e' hi hj
  · rintro rfl; exact hwf.2.1 i j e hi hj

/-- The inner loop of `one_instance_per_measure`. -/
theorem typ_one_inner {rp : ir.program.Program} (hwf : WfExprs rp.exprs.nodes.val)
    {rf : alloc.vec.Vec ir.program.Factor} {lf : List (Expr × Nat × Nat × Int)}
    (hf : FactorsRep rp.exprs.nodes.val rf.val lf) (j : Usize) (hj : j.val < rf.val.length) :
    plan.typing.forms.Typer.one_instance_per_measure_loop0_loop0 (alloc.vec.Vec.deref rf) true j
      0#usize ⦃ r => r = true ↔ ∀ k, k < lf.length → ∀ a b, lf[j.val]? = some a → lf[k]? = some b →
        a.2.1 = b.2.1 → a.1 = b.1 ⦄ := by
  unfold plan.typing.forms.Typer.one_instance_per_measure_loop0_loop0
  obtain ⟨hl, hnth⟩ := typ_factors_nth _ hf
  have hn : (Slice.len (alloc.vec.Vec.deref rf)).val = rf.val.length := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hg : ∀ k (hk : k < rf.val.length), (alloc.vec.Vec.deref rf).val[k]? = some rf.val[k] := by
    intro k hk; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hl' := typ_loop_all (n := rf.val.length) (ok1 := true) (Slice.len (alloc.vec.Vec.deref rf)) hn
    (fun k => do
      let f ← Slice.index_usize (alloc.vec.Vec.deref rf) j
      let f1 ← Slice.index_usize (alloc.vec.Vec.deref rf) k
      if f.measure = f1.measure then ok (decide (f.instance = f1.instance)) else ok true)
    (fun k => ∀ a b, lf[j.val]? = some a → lf[k]? = some b → a.2.1 = b.2.1 → a.1 = b.1) ?_
    (fun ok1 i => plan.typing.forms.Typer.one_instance_per_measure_loop0_loop0.body
      (alloc.vec.Vec.deref rf) j ok1 i)
    (by typ_body2 plan.typing.forms.Typer.one_instance_per_measure_loop0_loop0.body) 0#usize
    (by simp)
  · refine spec_mono hl' ?_
    intro r hr
    rw [hr]
    simp only [true_and]
    constructor
    · intro h k hk; exact h k (Nat.zero_le _) (by omega)
    · intro h k _ hk; exact h k (by omega)
  · intro _ k hk
    rw [typ_slice_index _ j _ (hg j hj), typ_slice_index _ k _ (hg k.val hk)]
    simp only [bind_ok]
    obtain ⟨fj, ej, mj, uj, zj, h1, h2, h3, h4, h5, h6⟩ := hnth j.val hj
    obtain ⟨fk, ek, mk, uk, zk, h1', h2', h3', h4', h5', h6'⟩ := hnth k.val hk
    have hfj : rf.val[j.val] = fj := by
      rw [List.getElem?_eq_getElem hj] at h1; exact Option.some.inj h1
    have hfk : rf.val[k.val] = fk := by
      rw [List.getElem?_eq_getElem hk] at h1'; exact Option.some.inj h1'
    rw [hfj, hfk]
    have hmeq : fj.measure = fk.measure ↔ mj = mk := typ_natrep_eq h4 h4'
    have hieq : fj.instance = fk.instance ↔ ej = ek := by
      rw [← typ_expr_eq hwf h3 h3']
      constructor
      · intro h; rw [h]
      · intro h; exact UScalar.eq_of_val_eq h
    have hiff : (∀ a b, lf[j.val]? = some a → lf[k.val]? = some b → a.2.1 = b.2.1 → a.1 = b.1) ↔
        (mj = mk → ej = ek) := by
      constructor
      · intro h hm; exact h _ _ h2 h2' hm
      · intro h a b ha hb hab
        rw [h2] at ha; rw [h2'] at hb; cases ha; cases hb
        exact h hab
    rw [hiff]
    by_cases hm : fj.measure = fk.measure
    · simp only [hm, ↓reduceIte]
      refine (spec_ok _).mpr ?_
      simp [hieq, hmeq.mp hm]
    · simp only [hm, ↓reduceIte]
      refine (spec_ok _).mpr ?_
      have : ¬ mj = mk := fun h => hm (hmeq.mpr h)
      simp [this]

theorem typ_one_instance {rp : ir.program.Program} (hwf : WfExprs rp.exprs.nodes.val)
    {rf : alloc.vec.Vec ir.program.Factor} {lf : List (Expr × Nat × Nat × Int)}
    (hf : FactorsRep rp.exprs.nodes.val rf.val lf) :
    plan.typing.forms.Typer.one_instance_per_measure (alloc.vec.Vec.deref rf) ⦃ r =>
      r = true ↔ ∀ a ∈ lf, ∀ b ∈ lf, a.2.1 = b.2.1 → a.1 = b.1 ⦄ := by
  unfold plan.typing.forms.Typer.one_instance_per_measure
    plan.typing.forms.Typer.one_instance_per_measure_loop0
  obtain ⟨hl, -⟩ := typ_factors_nth _ hf
  have hn : (Slice.len (alloc.vec.Vec.deref rf)).val = rf.val.length := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hl' := typ_loop_all (n := rf.val.length) (ok1 := true) (Slice.len (alloc.vec.Vec.deref rf)) hn
    (fun j => plan.typing.forms.Typer.one_instance_per_measure_loop0_loop0
      (alloc.vec.Vec.deref rf) true j 0#usize)
    (fun j => ∀ k, k < lf.length → ∀ a b, lf[j]? = some a → lf[k]? = some b →
      a.2.1 = b.2.1 → a.1 = b.1) ?_
    (fun ok1 i => plan.typing.forms.Typer.one_instance_per_measure_loop0.body
      (alloc.vec.Vec.deref rf) ok1 i)
    (by typ_body2 plan.typing.forms.Typer.one_instance_per_measure_loop0.body) 0#usize (by simp)
  · refine spec_mono hl' ?_
    intro r hr
    rw [hr]
    simp only [true_and]
    constructor
    · intro h a ha b hb hab
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      exact h j (Nat.zero_le _) (by omega) k hk _ _ (by simp) (by simp) hab
    · intro h j _ hj k hk a b ha hb hab
      obtain ⟨x, hx⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨y, hy⟩ := List.getElem?_eq_some_iff.mp hb
      exact h a (List.mem_of_getElem? ha) b (List.mem_of_getElem? hb) hab
  · intro _ j hj
    exact typ_one_inner hwf hf j hj

theorem typ_unit_loop0 (N : TypesNeeds) {rp ra P A} (self : plan.typing.Typer) {D : Nat}
    (hI : PlanInputs rp ra P A) (hD : NatRep self.definition D)
    {rf : alloc.vec.Vec ir.program.Factor} {lf : List (Expr × Nat × Nat × Int)}
    (hf : FactorsRep rp.exprs.nodes.val rf.val lf) {kids : Slice ir.syntax.Ty} {ks : List Ty}
    (hk : List.Forall₂ TyRep kids.val ks) (hlen : ks.length = lf.length) (ok1 : Bool) :
    plan.typing.forms.Typer.unit_type_loop0 self rp (alloc.vec.Vec.deref rf) kids ok1 0#usize ⦃ r =>
      r = true ↔ (ok1 = true ∧ ∀ j, j < lf.length → ∃ F K, lf[j]? = some F ∧ ks[j]? = some K ∧
        Typing.factorOk P D F K) ⦄ := by
  unfold plan.typing.forms.Typer.unit_type_loop0
  obtain ⟨hl, hnth⟩ := typ_factors_nth _ hf
  have hn : (Slice.len (alloc.vec.Vec.deref rf)).val = rf.val.length := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hg : ∀ k (hk : k < rf.val.length), (alloc.vec.Vec.deref rf).val[k]? = some rf.val[k] := by
    intro k hk; simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hl' := typ_loop_all (n := rf.val.length) (ok1 := ok1) (Slice.len (alloc.vec.Vec.deref rf)) hn
    (fun i => do
      let f ← Slice.index_usize (alloc.vec.Vec.deref rf) i
      let t ← Slice.index_usize kids i
      plan.typing.forms.Typer.factor_ok self rp f t)
    (fun j => ∃ F K, lf[j]? = some F ∧ ks[j]? = some K ∧ Typing.factorOk P D F K) ?_
    (fun ok1 i => plan.typing.forms.Typer.unit_type_loop0.body self rp (alloc.vec.Vec.deref rf)
      kids ok1 i) (by typ_body plan.typing.forms.Typer.unit_type_loop0.body) 0#usize (by simp)
  · refine spec_mono hl' ?_
    intro r hr
    rw [hr]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => h2 j (Nat.zero_le _) (by omega)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j _ hj => h2 j (by omega)⟩
  · intro _ i hi
    rw [typ_slice_index _ i _ (hg i.val hi)]
    simp only [bind_ok]
    obtain ⟨t, K, ht, hK, hkr⟩ := typ_kid hk i (by omega)
    rw [ht]
    simp only [bind_ok]
    obtain ⟨f, e, m, u, z, h1, h2, h3, h4, h5, h6⟩ := hnth i.val hi
    have hfi : rf.val[i.val] = f := by
      rw [List.getElem?_eq_getElem hi] at h1; exact Option.some.inj h1
    rw [hfi]
    refine spec_mono (PremSpec_of_decides (typ_factor_ok N self hI hD h4 h5 h6 hkr (e := e))) ?_
    intro b hb
    rw [hb]
    constructor
    · intro h; exact ⟨(e, m, u, z), K, h2, hK, h⟩
    · rintro ⟨F, K', hF, hK', h⟩
      rw [h2] at hF; cases hF
      rw [hK] at hK'; cases hK'
      exact h

end Lemma.Link
