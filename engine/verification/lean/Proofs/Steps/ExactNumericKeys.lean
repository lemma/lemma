module
public import Proofs.Math.QuadraticBasis
public import Proofs.Math.ExactComparison
public import Proofs.Math.ExactKeys
public import Proofs.Heap.ExactOrder
public import Proofs.Steps.KeyedHash
public import Proofs.Steps.KeyMatches

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir

namespace Lemma.Link.ExactHeap

open Merge

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

def Point (nodes : List ir.program.Node) (heap : eval.heap.Heap) (n : ℕ) (x : Value) : Prop :=
  kindOf x = some 1 ∧ ∃ i : Usize, i.val = n ∧ Numeric nodes heap i (numOfV x)

theorem Point.slot {i : Usize} {x : Value} (h : Point nodes heap i.val x) :
    Numeric nodes heap i (numOfV x) := by
  obtain ⟨_,j,hj,h⟩ := h
  obtain rfl := UScalar.eq_of_val_eq hj
  exact h

theorem point_order (i j : Usize) (x y : Value) (a : Point nodes heap i.val x)
    (b : Point nodes heap j.val y) :
    eval.orders.op_cmp heap i j ⦃ r => KdOptOrd r (opCmp x y) ⦄ := by
  obtain ⟨o,call,h⟩ := numeric_compare a.slot b.slot
  rw [call,cmp_kind1 a.1 b.1]
  simp only [spec_ok,KdOptOrd,kd_orderingRep_iff]
  cases o <;> simp only [OrderOf] at h
  · exact (Std.compare_eq_lt.mpr h).symm
  · exact (Std.compare_eq_iff_eq.mpr h).symm
  · exact (Std.compare_eq_gt.mpr h).symm

theorem point_compare (d : Bool) : Compares heap d (Point nodes heap) := by
  intro i j x y a b
  obtain ⟨o,call,h⟩ := numeric_compare a.slot b.slot
  simp only [eval.orders.goes_after,call,bind_ok,goesAfter,cmp_kind1 a.1 b.1]
  cases o <;> simp only [OrderOf] at h
  · rw [Std.compare_eq_lt.mpr h]; cases d <;> simp
  · rw [Std.compare_eq_iff_eq.mpr h]; cases d <;> simp
  · rw [Std.compare_eq_gt.mpr h]; cases d <;> simp

private theorem point_kind {vs : Slice Usize} {xs : List Value}
    (keys : List.Forall₂ (Point nodes heap) (vs.val.map (·.val)) xs) : OneKind xs := by
  refine ⟨1,?_⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  have hl := keys.length_eq
  obtain ⟨_,h⟩ := kd_forall₂_getElem keys (j := j) (by omega)
  exact h.1

theorem numeric_sort (d : Bool) (vs : Slice Usize) (xs : List Value)
    (keys : List.Forall₂ (Point nodes heap) (vs.val.map (·.val)) xs) :
    eval.orders.sorted_positions heap d vs ⦃ r =>
      (r.val.map (·.val)).Perm (List.range xs.length) ∧
        (r.val.map (·.val)).Pairwise (SB (notAfter d xs)) ⦄ := by
  exact sorted_positions_by heap d _ (point_compare d) vs xs keys (oneKind_totalOn d xs (point_kind keys))

theorem numeric_sort_values (d : Bool) (vs : Slice Usize) (xs : List Value)
    (keys : List.Forall₂ (Point nodes heap) (vs.val.map (·.val)) xs)
    (ts : List Thunk) (hlen : ts.length = xs.length) :
    eval.orders.sorted_positions heap d vs ⦃ r =>
      (r.val.map (·.val)).map (thunkAt ts) = sortThunks d ts xs ⦄ := by
  refine spec_mono (numeric_sort d vs xs keys) ?_
  rintro r ⟨perm,pair⟩
  obtain ⟨p,s⟩ := insSort_spec (oneKind_totalOn d xs (point_kind keys)) xs.length le_rfl
  rw [sortThunks_eq,hlen,min_self,sb_unique (perm.trans p.symm) pair s]

theorem numeric_same_points (a b ranges : Slice Usize) (P : Nat → Bool)
    (xa xb : List Value)
    (ha : List.Forall₂ (Point nodes heap) (a.val.map (·.val)) xa)
    (hb : List.Forall₂ (Point nodes heap) (b.val.map (·.val)) xb)
    (hr : ranges.val.map (·.val) = (List.range b.val.length).filter P) :
    eval.keyed.same_points heap a b ranges ⦃ r => (r = true ↔ KdSamePts P xa xb) ⦄ :=
  same_points_by heap a b ranges P _ point_order xa xb ha hb hr

theorem numeric_hash_points (a ranges : Slice Usize) (P : Nat → Bool) (xa : List Value)
    (ha : List.Forall₂ (Point nodes heap) (a.val.map (·.val)) xa)
    (hr : ranges.val.map (·.val) = (List.range a.val.length).filter P) :
    eval.keyed.hash_points heap a ranges ⦃ h => kdHash heap P a = ok h ⦄ := by
  refine hash_points_by heap a ranges P _ ?_ xa ha hr
  intro seed i x h
  obtain ⟨k,hk⟩ := (h.slot.mix seed).total
  simp [hk]

theorem numeric_hash_congr (P : Nat → Bool) (a b : Slice Usize) (xa xb : List Value)
    (ha : List.Forall₂ (Point nodes heap) (a.val.map (·.val)) xa)
    (hb : List.Forall₂ (Point nodes heap) (b.val.map (·.val)) xb)
    (hs : KdSamePts P xa xb) : kdHash heap P a = kdHash heap P b := by
  refine hash_congr_by heap P a b _ ?_ xa xb ha hb hs
  intro seed i j x y u v eq someKey
  have cmp : opCmp x y = some .eq := by
    apply kd_opCmp_eq_iff.mpr
    cases hx : scOf x <;> simp [hx] at someKey eq ⊢
    exact eq
  rw [cmp_kind1 u.1 v.1] at cmp
  have same := Std.compare_eq_iff_eq.mp (Option.some.inj cmp)
  exact (u.slot.mix seed).congr (same.symm ▸ v.slot.mix seed)

inductive Part (nodes : List ir.program.Node) (h : eval.heap.Heap) : ℕ → Value → Prop where
  | point {n v} (key : Point nodes h n v) : Part nodes h n v
  | range {n : ℕ} {a b : Usize} {x y : Value}
      (cell : h.cells.val[n]? = some (.Range a b))
      (lo : Point nodes h a.val x) (hi : Point nodes h b.val y) : Part nodes h n (.range x y)

def Argument (s : primitives.Sc) (t : Sc) : Prop :=
  s.Valid ∧ s.IsNum ∧ scalarKey s.toIr = scalarKey t

private theorem point_key {v : Value} (h : kindOf v = some 1) :
    ∃ a, scOf v = some a ∧ scalarKey a = .number (numOfV v) := by
  rcases v with _ | _ | _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;>
    simp [kindOf,scOf,view,scalarKey,numOfV] at h ⊢

theorem numeric_matches : Matches heap (Part nodes heap) Argument := by
  intro i v s t hv ht
  obtain ⟨vs,ns,et⟩ := ht
  obtain ⟨_,_,a,_,_,_,ea⟩ := Lemma.Link.RadicalOrder.as_pair_value vs ns
  have ts := et.symm.trans ea
  cases hv with
  | point h =>
    rw [numeric_point_matches h.slot vs ns ea]
    obtain ⟨u,hu,eu⟩ := point_key h.1
    have same : partMatches v t ↔ u.cmp t = some .eq := by
      have hk := h.1
      cases v <;> first | (simp [kindOf] at hk; done) | simp [partMatches,hu]
    simp [same,kd_sc_cmp_eq,eu,ts]
  | range cell lo hi =>
    rw [numeric_range_matches cell lo.slot hi.slot vs ns ea]
    obtain ⟨u,hu,eu⟩ := point_key lo.1
    obtain ⟨w,hw,ew⟩ := point_key hi.1
    simp [partMatches,hu,hw,← scalarKey_cmp,eu,ew,ts,ScalarKey.cmp,compare_lt_iff_lt,
      le_iff_lt_or_eq]

theorem numeric_lookup (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ (Part nodes heap) (key.val.map (·.val)) kv)
    (ks : Slice primitives.Sc) (sl : List Sc) (hks : List.Forall₂ Argument ks.val sl) :
    eval.keyed.key_matches heap key ks ⦃ r => (r = true ↔ List.Forall₂ partMatches kv sl) ⦄ :=
  key_matches_by heap _ _ numeric_matches key kv hk ks sl hks


/-- A duplicate cannot be split across hash buckets by its radical basis.
All key positions here are points. -/
theorem numeric_duplicate (a b ranges : Slice Usize) (empty : ranges.val = [])
    (xa xb : List Value)
    (ha : List.Forall₂ (Point nodes heap) (a.val.map (·.val)) xa)
    (hb : List.Forall₂ (Point nodes heap) (b.val.map (·.val)) xb)
    (eq : List.Forall₂ (fun x y => opCmp x y = some .eq) xa xb) :
    Conflict xa xb ∧ eval.keyed.same_points heap a b ranges = ok true ∧
      ∃ k, eval.keyed.hash_points heap a ranges = ok k ∧ eval.keyed.hash_points heap b ranges = ok k := by
  have same : KdSamePts (fun _ => false) xa xb := by
    refine ⟨eq.length_eq,?_⟩
    intro k hk _ _
    exact kd_opCmp_eq_iff.mp (kd_forall₂_getElem eq hk).choose_spec
  obtain ⟨r,hr,test⟩ := spec_imp_exists (numeric_same_points a b ranges (fun _ => false)
    xa xb ha hb (by simp [empty]))
  obtain ⟨i,hi,ei⟩ := spec_imp_exists (numeric_hash_points a ranges (fun _ => false)
    xa ha (by simp [empty]))
  obtain ⟨j,hj,ej⟩ := spec_imp_exists (numeric_hash_points b ranges (fun _ => false)
    xb hb (by simp [empty]))
  rw [numeric_hash_congr _ a b xa xb ha hb same,ej] at ei
  rw [test.mpr same] at hr
  rw [← ei] at hi
  exact ⟨equal_keys_conflict eq,hr,_,hi,hj⟩

/-- Distinct, well-typed representations of the same key. -/
theorem equal_bases (δ : Precision) :
    let x := Value.radical (.single 8 (Ir.Quadratic.root 8)) 0
    let y := Value.radical (.single 2 ⟨0,2⟩) 0
    x ≠ y ∧ x.OfElem .number ∧ y.OfElem .number ∧
      Op.apply δ .is [x,y] = some (.ok (.bool true)) ∧ Conflict [x] [y] := by
  intro x y
  have hx : x.OfElem .number := ⟨rfl,by
    change (Ir.Quadratic.root 8).within
    unfold Ir.Quadratic.within Fits
    decide +kernel⟩
  have hy : y.OfElem .number := ⟨rfl,by
    change (⟨0,2⟩ : Ir.Quadratic 2).within
    unfold Ir.Quadratic.within Fits
    decide +kernel⟩
  have same : opCmp x y = some .eq := by
    simp [opCmp,scOf,view,x,y,Sc.cmp,Radical.value,Ir.Quadratic.value,
      Ir.Quadratic.root,Quadratic.sqrt_eight]
  refine ⟨?_,hx,hy,?_,point_keys_conflict same⟩
  · intro eq
    have := congrArg (fun v => match v with
      | Value.radical (.single d _) _ => d
      | _ => 0) eq
    norm_num [x,y] at this
  · rw [(comparisonsDefined δ .number x y hx hy).2 (by simp [Elem.HasOrder,Elem.Ordered]),same]
    simp

end Lemma.Link.ExactHeap
