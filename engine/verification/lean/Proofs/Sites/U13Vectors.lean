module
public import Proofs.Sites.U12Dense
public import Proofs.CommonRust

/-! The last loops of `graph::unit_vectors`: the dimension of the measure of each unit (`dims`,
`dims_loop_spec`), the dimension of the member (`target`, `target_loop_spec`), the measures that
occur, each once in the order of their first occurrence (`columns`, `cols_outer_spec`), and the
vectors (`vectors_loop_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link Lemma.Proofs

namespace Lemma.Link.RoomUnit
open eval.query.graph plan.occurrences.Direct.Insts

open Lemma.Link.Meas Lemma.Link.QueryHnf Lemma.Link.HeapSpec Lemma.Ir.Hnf

/-! ## `dims` -/

/-- The dimension of the measure of a unit, as `dim_wide` gives it. -/
def DimOk (P : Program) (w : alloc.vec.Vec (Usize × plan.measures.Wide))
    (x : Usize × Usize × Usize) : Prop :=
  WDimOk P.measures.length (2 ^ (63 * P.measures.length)) w.val ∧
    ∀ m', wval w.val m' = P.dim x.2.1.val m'

def DimCall (rp : ir.program.Program) (P : Program)
    (w : alloc.vec.Vec (Usize × plan.measures.Wide)) (x : Usize × Usize × Usize) : Prop :=
  plan.measures.dim_wide rp x.2.1 = ok w ∧ DimOk P w x

theorem dims_loop_spec (ctx : eval.context.Ctx) {P : Program} (hrep : ProgramRep ctx.program P)
    (hP : P.Representable) (space : DimRoom P.measures.length) (out : Slice (Usize × Usize × Usize))
    (dims : alloc.vec.Vec (alloc.vec.Vec (Usize × plan.measures.Wide))) (i : Usize)
    (hi : i.val ≤ out.val.length) (hd : List.Forall₂ (DimCall ctx.program P) dims.val (out.val.take i.val)) :
    unit_dimensions_loop Lemma_irEvalQueryGraphUnitBuffer ctx.program out () dims i ⦃ r =>
      ∃ ds, r.1 = .Ok ds ∧
      List.Forall₂ (DimCall ctx.program P) ds.val out.val ⦄ := by
  unfold unit_dimensions_loop
  have hol : out.val.length ≤ Usize.max := out.property
  apply loop.spec_decr_nat
    (measure := fun q : plan.occurrences.Direct × alloc.vec.Vec (alloc.vec.Vec (Usize × plan.measures.Wide)) × Usize =>
      out.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ out.val.length ∧
      List.Forall₂ (DimCall ctx.program P) q.2.1.val (out.val.take q.2.2.val))
  · rintro ⟨⟨⟩, ds, k⟩ ⟨hk, hd⟩
    dsimp only at hk hd ⊢
    unfold unit_dimensions_loop.body
    by_cases hlt : k < Slice.len out
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < out.val.length := by scalar_tac
      obtain ⟨⟨a, b, c⟩, hx⟩ : ∃ x, out.val[k.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hxv : out.val[k.val] = (a, b, c) := (List.getElem?_eq_some_iff.mp hx).2
      rw [slice_at k hx, bind_ok]
      simp only [uncurry_apply_pair]
      obtain ⟨w, hw, hwv⟩ := spec_imp_exists (dim_wide_proof hrep space
        hP.2.1.2.1 hP.2.1.2.2.1 b)
      simp only [Lemma_irEvalQueryGraphUnitBuffer.dimension,hw,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      have hdl : ds.val.length = k.val := by
        have := hd.length_eq; simp at this; omega
      obtain ⟨ds1, hds1, hds1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec ds w (by omega))
      rw [hds1, bind_ok]
      refine step_tail k (by omega) () ds1 (fun k1 hk1v => ?_)
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hds1v, hk1v, List.take_add_one, List.getElem?_eq_getElem hlt', hxv]
      exact List.rel_append hd (List.Forall₂.cons ⟨hw,hwv⟩ List.Forall₂.nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = out.val.length := by
        have : ¬ k.val < out.val.length := by scalar_tac
        omega
      rw [this, List.take_length] at hd
      exact ⟨ds,rfl,hd⟩
  · exact ⟨hi, hd⟩

/-! ## `target` -/

/-- The dimension of the member, with its exponents as `Wide`. -/
def TgtOk (w : Usize × plan.measures.Wide) (p : Usize × I64) : Prop :=
  w.1 = p.1 ∧ Natural.Wf w.2.magnitude ∧ wint w.2 = p.2.val

theorem target_loop_spec (dim : Slice (Usize × I64))
    (target : alloc.vec.Vec (Usize × plan.measures.Wide)) (i : Usize)
    (hi : i.val ≤ dim.val.length) (ht : List.Forall₂ TgtOk target.val (dim.val.take i.val)) :
    unit_target_loop Lemma_irEvalQueryGraphUnitBuffer dim () target i ⦃ r =>
      ∃ t, r.1 = .Ok t ∧
      List.Forall₂ TgtOk t.val dim.val ⦄ := by
  unfold unit_target_loop
  have hdl : dim.val.length ≤ Usize.max := dim.property
  apply loop.spec_decr_nat
    (measure := fun q : plan.occurrences.Direct × alloc.vec.Vec (Usize × plan.measures.Wide) × Usize =>
      dim.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ dim.val.length ∧ List.Forall₂ TgtOk q.2.1.val (dim.val.take q.2.2.val))
  · rintro ⟨⟨⟩, t, k⟩ ⟨hk, ht⟩
    dsimp only at hk ht ⊢
    unfold unit_target_loop.body
    by_cases hlt : k < Slice.len dim
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < dim.val.length := by scalar_tac
      obtain ⟨⟨a, e⟩, hx⟩ : ∃ x, dim.val[k.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hxv : dim.val[k.val] = (a, e) := (List.getElem?_eq_some_iff.mp hx).2
      rw [slice_at k hx, bind_ok]
      simp only [uncurry_apply_pair]
      obtain ⟨w, hw, hwf, hwv⟩ := spec_imp_exists (wide_of_spec e)
      simp only [Lemma_irEvalQueryGraphUnitBuffer.exponent,hw,bind_ok,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch]
      have htl : t.val.length = k.val := by
        have := ht.length_eq; simp at this; omega
      obtain ⟨t1, ht1, ht1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec t (a, w) (by omega))
      rw [ht1, bind_ok]
      refine step_tail k (by omega) () t1 (fun k1 hk1v => ?_)
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [ht1v, hk1v, List.take_add_one, List.getElem?_eq_getElem hlt', hxv]
      exact List.rel_append ht (List.Forall₂.cons ⟨rfl, hwf, hwv⟩ List.Forall₂.nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = dim.val.length := by
        have : ¬ k.val < dim.val.length := by scalar_tac
        omega
      rw [this, List.take_length] at ht
      exact ⟨t,rfl,ht⟩
  · exact ⟨hi, ht⟩

/-! ## `columns` -/

/-- The columns so far: each measure of `L` once, in the order of its first occurrence, all below
`bound`. -/
def CInvWithin (bound : Nat) (L : List Nat) (cols : List Usize) : Prop :=
  cols.map (·.val) = L.eraseDups ∧ (cols.map (·.val)).Nodup ∧ ∀ c ∈ cols, c.val < bound

abbrev CInv := CInvWithin nameLimit

theorem cinv_length {bound : Nat} {L : List Nat} {cols : List Usize} (h : CInvWithin bound L cols) :
    cols.length ≤ bound := by
  have := Lemma.Link.WorldEnsure.nodup_lt_length h.2.1 (n := bound) (by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact h.2.2 c hc)
  simpa using this

theorem contains_usize (s : Slice Usize) (x : Usize) :
    core.slice.Slice.contains core.cmp.PartialEqUsize s x = ok (decide (x ∈ s.val)) := by
  unfold core.slice.Slice.contains
  generalize s.val = l
  induction l with
  | nil => rw [List.anyM_nil]; simp; rfl
  | cons a l ih =>
    rw [List.anyM_cons]
    by_cases h : x = a
    · subst h; simp [core.cmp.impls.PartialEqUsize.eq]; rfl
    · simp [core.cmp.impls.PartialEqUsize.eq, h, ih]

theorem cinv_snoc {bound : Nat} {L : List Nat} {cols : List Usize} (h : CInvWithin bound L cols) (x : Usize)
    (hx : x.val < bound) :
    CInvWithin bound (L ++ [x.val]) (if x ∈ cols then cols else cols ++ [x]) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hmem : x ∈ cols ↔ x.val ∈ L := by
    have hv : x ∈ cols ↔ x.val ∈ cols.map (·.val) := by
      constructor
      · exact List.mem_map_of_mem
      · intro hm
        obtain ⟨c, hc, hcv⟩ := List.mem_map.mp hm
        rw [← UScalar.eq_of_val_eq hcv]; exact hc
    rw [hv, h1, List.mem_eraseDups]
  by_cases hc : x ∈ cols
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    refine ⟨?_, h2, h3⟩
    rw [h1, eraseDups_snoc]
    simp [hmem.mp hc]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have hL : x.val ∉ L := fun h => hc (hmem.mpr h)
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_append, h1, eraseDups_snoc]
      simp [hL]
    · rw [List.map_append, List.nodup_append]
      refine ⟨h2, by simp, ?_⟩
      intro a ha b hb
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      intro hab
      rw [h1, List.mem_eraseDups, hab] at ha
      exact hL ha
    · intro c hc'
      rcases List.mem_append.mp hc' with hc' | hc'
      · exact h3 c hc'
      · simp only [List.mem_singleton] at hc'; subst hc'; exact hx

/-- The inner loop of `columns`: the measures of one dimension. -/
theorem cols_inner_spec {bound : Nat} (hp : bound ≤ Usize.max) (v : Slice (Usize × plan.measures.Wide))
    (hv : ∀ p ∈ v.val, p.1.val < bound) (columns : alloc.vec.Vec Usize) (j : Usize)
    (hj : j.val ≤ v.val.length) (L : List Nat) (hI : CInvWithin bound L columns.val) :
    extend_columns_loop (Lemma_irPlanTypingSlot _) columns v () j ⦃ r =>
      r.1 = .Ok () ∧
      CInvWithin bound (L ++ (keysN v.val).drop j.val) r.2.1.val ⦄ := by
  unfold extend_columns_loop
  have hvl : v.val.length ≤ Usize.max := v.property
  apply loop.spec_decr_nat
    (measure := fun q : alloc.vec.Vec Usize × plan.occurrences.Direct × Usize => v.val.length - q.2.2.val)
    (inv := fun q => ∃ L', j.val ≤ q.2.2.val ∧ q.2.2.val ≤ v.val.length ∧
      L' ++ (keysN v.val).drop q.2.2.val = L ++ (keysN v.val).drop j.val ∧ CInvWithin bound L' q.1.val)
  · rintro ⟨cs, ⟨⟩, k⟩ ⟨L', hk1, hk2, hL', hI'⟩
    dsimp only at hk1 hk2 hL' hI' ⊢
    unfold extend_columns_loop.body
    by_cases hlt : k < Slice.len v
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < v.val.length := by scalar_tac
      obtain ⟨⟨a, w⟩, hx⟩ : ∃ x, v.val[k.val]? = some x :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hxv : v.val[k.val] = (a, w) := (List.getElem?_eq_some_iff.mp hx).2
      rw [slice_at k hx, bind_ok]
      simp only [uncurry_apply_pair]
      rw [contains_usize, bind_ok]
      have ha : a.val < bound := hv (a, w) (List.mem_of_getElem? hx)
      have hdrop : (keysN v.val).drop k.val = a.val :: (keysN v.val).drop (k.val + 1) := by
        unfold keysN
        rw [List.drop_eq_getElem_cons (by simpa using hlt')]
        simp [hxv]
      have hnext := cinv_snoc hI' a ha
      have hcont : ∀ (cs1 : alloc.vec.Vec Usize) (k1 : Usize), k1.val = k.val + 1 →
          cs1.val = (if a ∈ cs.val then cs.val else cs.val ++ [a]) →
          (∃ L'', j.val ≤ k1.val ∧ k1.val ≤ v.val.length ∧
            L'' ++ (keysN v.val).drop k1.val = L ++ (keysN v.val).drop j.val ∧
            CInvWithin bound L'' cs1.val) ∧ v.val.length - k1.val < v.val.length - k.val := by
        intro cs1 k1 hk1v hcs1
        refine ⟨⟨L' ++ [a.val], by omega, by omega, ?_, by rw [hcs1]; exact hnext⟩, by omega⟩
        rw [hk1v, List.append_assoc, List.singleton_append, ← hdrop, hL']
      by_cases hc : a ∈ cs.val
      · simp only [deref_val, hc, decide_true, ↓reduceIte]
        exact step_tail k (by omega) cs () (fun k1 hk1v => hcont cs k1 hk1v (by simp [hc]))
      · simp only [deref_val, hc, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hlen := cinv_length hnext
        simp [hc] at hlen
        obtain ⟨cs1, hcs1, hcs1v⟩ := spec_imp_exists
          (alloc.vec.Vec.push_spec cs a (by omega))
        simp only [Lemma_irPlanTypingSlot.store,hcs1,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        exact step_tail k (by omega) cs1 () (fun k1 hk1v => hcont cs1 k1 hk1v (by simp [hc, hcs1v]))
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = v.val.length := by
        have : ¬ k.val < v.val.length := by scalar_tac
        omega
      have hdn : (keysN v.val).drop k.val = [] := by
        unfold keysN; rw [this]; simp
      rw [hdn, List.append_nil] at hL'
      rw [← hL']
      exact ⟨trivial,hI'⟩
  · exact ⟨L, le_refl _, hj, rfl, hI⟩

/-- The columns of the units, followed by any new axes of the target. -/
theorem cols_outer_spec {bound : Nat} (hp : bound ≤ Usize.max)
    (dims : Slice (alloc.vec.Vec (Usize × plan.measures.Wide)))
    (target : Slice (Usize × plan.measures.Wide))
    (hdk : ∀ w ∈ dims.val, ∀ p ∈ w.val, p.1.val < bound)
    (htk : ∀ p ∈ target.val, p.1.val < bound) :
    unit_columns (Lemma_irPlanTypingSlot _) dims target () ⦃ r =>
      ∃ cs, r.1 = .Ok cs ∧
        CInvWithin bound (dims.val.flatMap (fun w => keysN w.val) ++ keysN target.val) cs.val ⦄ := by
  unfold unit_columns unit_columns_loop
  have room := dims.property
  apply loop.spec_decr_nat
    (measure := fun q : plan.occurrences.Direct × alloc.vec.Vec Usize × Usize =>
      dims.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ dims.val.length ∧
      CInvWithin bound ((dims.val.take q.2.2.val).flatMap fun w => keysN w.val) q.2.1.val)
  · rintro ⟨⟨⟩,cs,k⟩ ⟨hk,hc⟩
    dsimp only at hk hc ⊢
    unfold unit_columns_loop.body
    by_cases hlt : k < Slice.len dims
    · have h : k.val < dims.val.length := by scalar_tac
      obtain ⟨w,pick⟩ : ∃ w, dims.val[k.val]? = some w := ⟨_,List.getElem?_eq_getElem h⟩
      obtain ⟨⟨r,cs1,⟨⟩⟩,call,eq,result⟩ := spec_imp_exists (cols_inner_spec hp w.deref
        (by rw [deref_val]; exact hdk w (List.mem_of_getElem? pick)) cs 0#usize (by simp) _ hc)
      dsimp only at eq result
      subst r
      simp only [hlt,ite_true,slice_at k pick,extend_columns,call,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
      refine step_tail k (by omega) () cs1 (fun j hj => ?_)
      dsimp only
      refine ⟨⟨by omega,?_⟩,by omega⟩
      simpa [hj,List.take_add_one,pick,List.flatMap_append,deref_val] using result
    · have h : k.val = dims.val.length := by scalar_tac
      rw [h,List.take_length] at hc
      obtain ⟨⟨r,cs1,⟨⟩⟩,call,eq,result⟩ := spec_imp_exists
        (cols_inner_spec hp target htk cs 0#usize (by simp) _ hc)
      dsimp only at eq result
      subst r
      simp only [hlt,ite_false,extend_columns,call,uncurry,bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
      exact ⟨cs1,rfl,by simpa using result⟩
  · simp [CInvWithin,alloc.vec.Vec.new]

/-! ## `vectors` -/

def DenseCall (columns : alloc.vec.Vec Usize) (x : alloc.vec.Vec eval.query.hnf.Integer)
    (w : alloc.vec.Vec (Usize × plan.measures.Wide)) : Prop :=
  dense (Lemma_irPlanPremisesTableBuffer _) (Lemma_irPlanPremisesTableBuffer _) w.deref columns.deref () = ok (.Ok x,()) ∧
    QueryHnf.RowRep x.val (columns.val.map fun c => wval w.val c.val)

theorem vectors_loop_spec (dims : Slice (alloc.vec.Vec (Usize × plan.measures.Wide)))
    (columns : alloc.vec.Vec Usize)
    (hdw : ∀ w ∈ dims.val, (∀ p ∈ w.val, Natural.Wf p.2.magnitude) ∧ (keysN w.val).Nodup)
    (vectors : alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer)) (i : Usize)
    (hi : i.val ≤ dims.val.length)
    (hv : List.Forall₂ (DenseCall columns) vectors.val
      (dims.val.take i.val)) :
    dense_units_loop Lemma_irEvalQueryGraphUnitBuffer dims columns.deref () vectors i ⦃ r =>
      ∃ vs, r.1 = .Ok vs ∧
      List.Forall₂ (DenseCall columns) vs.val dims.val ⦄ := by
  unfold dense_units_loop
  have hdl : dims.val.length ≤ Usize.max := dims.property
  apply loop.spec_decr_nat
    (measure := fun q : plan.occurrences.Direct × alloc.vec.Vec (alloc.vec.Vec eval.query.hnf.Integer) × Usize =>
      dims.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ dims.val.length ∧
      List.Forall₂ (DenseCall columns) q.2.1.val
        (dims.val.take q.2.2.val))
  · rintro ⟨⟨⟩, vs, k⟩ ⟨hk, hv⟩
    dsimp only at hk hv ⊢
    unfold dense_units_loop.body
    by_cases hlt : k < Slice.len dims
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < dims.val.length := by scalar_tac
      obtain ⟨w, hw⟩ : ∃ w, dims.val[k.val]? = some w := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hwv : dims.val[k.val] = w := (List.getElem?_eq_some_iff.mp hw).2
      rw [slice_at k hw, bind_ok]
      obtain ⟨hwf, hwn⟩ := hdw w (List.mem_of_getElem? hw)
      obtain ⟨⟨res,⟨⟩⟩, hx, x, eq, hxv⟩ := spec_imp_exists (dense_spec (alloc.vec.Vec.deref w)
        (alloc.vec.Vec.deref columns) (by rw [deref_val]; exact hwf) (by rw [deref_val]; exact hwn))
      rw [deref_val, deref_val] at hxv
      dsimp only at eq
      subst res
      simp only [hx,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      have hvl : vs.val.length = k.val := by
        have := hv.length_eq; simp at this; omega
      obtain ⟨vs1, hvs1, hvs1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec vs x (by omega))
      rw [hvs1, bind_ok]
      refine step_tail k (by omega) () vs1 (fun k1 hk1v => ?_)
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hvs1v, hk1v, List.take_add_one, List.getElem?_eq_getElem hlt', hwv]
      exact List.rel_append hv (List.Forall₂.cons ⟨hx,hxv⟩ List.Forall₂.nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : k.val = dims.val.length := by
        have : ¬ k.val < dims.val.length := by scalar_tac
        omega
      rw [this, List.take_length] at hv
      exact ⟨vs,rfl,hv⟩
  · exact ⟨hi, hv⟩

end Lemma.Link.RoomUnit
