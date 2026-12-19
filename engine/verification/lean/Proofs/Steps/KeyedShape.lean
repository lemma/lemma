module
public import Proofs.Steps.KeyedParts
public import Proofs.Steps.ListsBMerge

/-! What a part of a key is for its conflicts (`shape_of` of `engine/src/core/eval/keyed.rs`): a value with
a scalar, a range that contains scalars, or a part that matches no scalar; the kinds of scalars
(`sc_kind` of `engine/src/core/eval/orders.rs`); and a key with a range only at its last place
(`check_range_last`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link

namespace Lemma.Proofs

open Lemma.Ir

/-- The kind of a scalar: scalars of one kind are ordered, of two kinds not. -/
def scKind : Sc → Nat
  | .bool _ => 0
  | .num _ => 1
  | .ratio _ => 2
  | .text _ => 3

theorem kd_sc_cmp_isSome {a b : Sc} : (Sc.cmp a b).isSome ↔ scKind a = scKind b := by
  cases a <;> cases b <;> simp [Sc.cmp, scKind]

theorem kd_sc_cmp_self (a : Sc) : Sc.cmp a a = some .eq := by
  cases a <;> simp [Sc.cmp]

/-- The order of scalars of one kind as `compare` of a type with a transitive order. -/
theorem kd_sc_cases (a b c : Sc) (P : Option Ordering → Option Ordering → Option Ordering → Prop)
    (hgen : ∀ {α : Type} (cmp : α → α → Ordering) [Std.TransCmp cmp] (x y z : α),
      P (some (cmp x y)) (some (cmp y z)) (some (cmp x z)))
    (hnone : ∀ o1 o2 o3, (o1 = none ∨ o2 = none) → P o1 o2 o3) :
    P (Sc.cmp a b) (Sc.cmp b c) (Sc.cmp a c) := by
  cases a <;> cases b <;> cases c
  all_goals first
    | exact hgen compare _ _ _
    | exact hnone _ _ _ (Or.inl rfl)
    | exact hnone _ _ _ (Or.inr rfl)

theorem kd_sc_le_lt {a b c : Sc} (h1 : ScLE a b) (h2 : Sc.cmp b c = some .lt) :
    Sc.cmp a c = some .lt := by
  revert h1 h2
  unfold ScLE
  apply kd_sc_cases a b c (fun o1 o2 o3 => (o1 = some .lt ∨ o1 = some .eq) → o2 = some .lt →
    o3 = some .lt)
  · intro α cmp _ x y z h1 h2
    simp only [Option.some.injEq] at h1 h2 ⊢
    exact kd_lt_of_isLE_of_lt (by rcases h1 with h | h <;> simp [h]) h2
  · intro o1 o2 o3 h h1 h2
    rcases h with rfl | rfl <;> simp_all

theorem kd_sc_lt_le {a b c : Sc} (h1 : Sc.cmp a b = some .lt) (h2 : ScLE b c) :
    Sc.cmp a c = some .lt := by
  revert h1 h2
  unfold ScLE
  apply kd_sc_cases a b c (fun o1 o2 o3 => o1 = some .lt → (o2 = some .lt ∨ o2 = some .eq) →
    o3 = some .lt)
  · intro α cmp _ x y z h1 h2
    simp only [Option.some.injEq] at h1 h2 ⊢
    exact kd_lt_of_lt_of_isLE h1 (by rcases h2 with h | h <;> simp [h])
  · intro o1 o2 o3 h h1 h2
    rcases h with rfl | rfl <;> simp_all

theorem kd_sc_le_trans {a b c : Sc} (h1 : ScLE a b) (h2 : ScLE b c) : ScLE a c := by
  revert h1 h2
  unfold ScLE
  apply kd_sc_cases a b c (fun o1 o2 o3 => (o1 = some .lt ∨ o1 = some .eq) →
    (o2 = some .lt ∨ o2 = some .eq) → (o3 = some .lt ∨ o3 = some .eq))
  · intro α cmp _ x y z h1 h2
    simp only [Option.some.injEq] at h1 h2 ⊢
    have h3 : (cmp x z).isLE := Std.TransCmp.isLE_trans
      (by rcases h1 with h | h
          · exact Ordering.isLE_of_eq_lt h
          · exact Ordering.isLE_of_eq_eq h)
      (by rcases h2 with h | h
          · exact Ordering.isLE_of_eq_lt h
          · exact Ordering.isLE_of_eq_eq h)
    cases hh : cmp x z <;> simp_all
  · intro o1 o2 o3 h h1 h2
    rcases h with rfl | rfl <;> simp_all

/-- Two scalars of one kind: the first is below or equal to the second, or above it. -/
theorem kd_sc_le_or_gt {a b : Sc} (h : scKind a = scKind b) :
    ScLE a b ∨ Sc.cmp b a = some .lt := by
  unfold ScLE
  cases a <;> cases b <;> simp only [scKind] at h <;> simp only [Sc.cmp, Option.some.injEq]
  all_goals first
    | omega
    | (rename_i x y
       cases hh : compare x y
       · simp
       · simp
       · right; exact Std.OrientedCmp.lt_of_gt hh)

theorem kd_sc_not_le_of_lt {a b : Sc} (h : Sc.cmp b a = some .lt) : ¬ ScLE a b := by
  unfold ScLE
  cases a <;> cases b <;> simp only [Sc.cmp, Option.some.injEq, reduceCtorEq] at h ⊢
  all_goals first
    | (simp; done)
    | (rename_i x y
       have hg := Std.OrientedCmp.gt_of_lt h
       rintro (h' | h') <;> rw [h'] at hg <;> cases hg)

/-- What a part of a key is for its conflicts. -/
inductive KdShape where
  | point (s : Sc)
  | span (l h : Sc)
  | never

/-- The shape of a part: a value with a scalar matches it; a range whose ends have scalars, the
start below the end, matches the scalars from its start up to its end; any other part matches no
scalar. -/
def kdShapeOf : Value → KdShape
  | .range lo hi =>
    match scOf lo, scOf hi with
    | some l, some h => if Sc.cmp l h = some .lt then .span l h else .never
    | _, _ => .never
  | v =>
    match scOf v with
    | some s => .point s
    | none => .never

theorem kd_scOf_range (a b : Value) : scOf (.range a b) = none := rfl

theorem kd_shape_plain {v : Value} (hv : ∀ a b, v ≠ .range a b) :
    kdShapeOf v = match scOf v with
      | some s => .point s
      | none => .never := by
  cases v with
  | range a b => exact absurd rfl (hv a b)
  | _ => rfl

/-- A part matches a scalar as its shape says. -/
theorem kd_partMatches_shape (v : Value) (x : Sc) :
    Ir.partMatches v x ↔
      match kdShapeOf v with
      | .point s => x = s
      | .span l h => ScLE l x ∧ Sc.cmp x h = some .lt
      | .never => False := by
  cases v with
  | range lo hi =>
    simp only [kdShapeOf, Ir.partMatches]
    cases hl : scOf lo with
    | none => simp
    | some l =>
      cases hh : scOf hi with
      | none => simp
      | some h =>
        simp only [Option.some.injEq, exists_and_left, exists_eq_left']
        split_ifs with hlt
        · simp [ScLE]
        · simp only [iff_false, not_and]
          intro h1 h2
          exact hlt (kd_sc_le_lt h1 h2)
  | _ =>
    simp only [kdShapeOf, Ir.partMatches]
    cases h : scOf _ <;> simp [eq_comm]

theorem kd_shape_span {v : Value} {l h : Sc} (hs : kdShapeOf v = .span l h) :
    Sc.cmp l h = some .lt ∧ ∃ lo hi, v = .range lo hi ∧ scOf lo = some l ∧ scOf hi = some h := by
  cases v with
  | range lo hi =>
    simp only [kdShapeOf] at hs
    cases hl : scOf lo <;> cases hh : scOf hi <;> simp only [hl, hh, reduceCtorEq] at hs
    split_ifs at hs with hlt
    cases hs
    exact ⟨hlt, lo, hi, rfl, hl, hh⟩
  | _ =>
    simp only [kdShapeOf] at hs
    split at hs <;> cases hs

theorem kd_shape_point {v : Value} {s : Sc} (hs : kdShapeOf v = .point s) : scOf v = some s := by
  cases v with
  | range lo hi =>
    simp only [kdShapeOf] at hs
    cases hl : scOf lo <;> cases hh : scOf hi <;> simp only [hl, hh, reduceCtorEq] at hs
    split_ifs at hs
  | _ =>
    simp only [kdShapeOf] at hs
    split at hs <;> simp_all

/-- A part matches some scalar exactly when its shape is not `never`. -/
theorem kd_matchesSome_shape (v : Value) :
    (∃ x, Ir.partMatches v x) ↔ kdShapeOf v ≠ .never := by
  simp only [kd_partMatches_shape]
  cases h : kdShapeOf v with
  | point s => simp
  | span l h' =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
    exact ⟨l, Or.inr (kd_sc_cmp_self l), (kd_shape_span h).1⟩
  | never => simp

/-! ## The Rust -/

theorem kd_kindOf_eq (v : Value) : Merge.kindOf v = (scOf v).map scKind := by
  cases v with
  | amt q m => cases m <;> rfl
  | _ => rfl

theorem kd_sc_kind_spec (heap : eval.heap.Heap) (i : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap i.val v) :
    eval.orders.sc_kind heap i ⦃ r => r.map (·.val) = (scOf v).map scKind ⦄ := by
  rw [← kd_kindOf_eq]
  exact Merge.sc_kind_spec heap i v nodes hv

/-- The shape of the Rust stands for the shape of the part. -/
def KdShapeRep (nodes : List ir.program.Node) (heap : eval.heap.Heap) (part : Nat) (v : Value) :
    eval.keyed.Shape → Prop
  | .Point a k => a.val = part ∧ ∃ s, kdShapeOf v = .point s ∧ k.val = scKind s
  | .Span lo hi k => ∃ x y l h, v = .range x y ∧ ValueRep nodes heap lo.val x ∧
      ValueRep nodes heap hi.val y ∧ kdShapeOf v = .span l h ∧ scOf x = some l ∧
      scOf y = some h ∧ k.val = scKind l
  | .Never => kdShapeOf v = .never

theorem kd_shape_of_spec (heap : eval.heap.Heap) (part : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap part.val v) :
    eval.keyed.shape_of heap part ⦃ r => KdShapeRep nodes heap part.val v r ⦄ := by
  unfold eval.keyed.shape_of
  have hplain : ∀ (c : eval.heap.Cell), heap.cells.val[part.val]? = some c →
      (∀ a b, v ≠ .range a b) →
      (do
        let o ← eval.orders.sc_kind heap part
        match o with
        | none => ok eval.keyed.Shape.Never
        | some k => ok (eval.keyed.Shape.Point part k)) ⦃ r => KdShapeRep nodes heap part.val v r ⦄ := by
    intro c _ hr
    step with kd_sc_kind_spec heap part v nodes hv as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok, KdShapeRep]
      rw [kd_shape_plain hr]
      cases hs : scOf v with
      | none => rfl
      | some s => simp [hs] at ho
    | some k =>
      simp only [spec_ok, KdShapeRep]
      rw [kd_shape_plain hr]
      cases hs : scOf v with
      | none => simp [hs] at ho
      | some s =>
        simp only [hs, Option.map_some, Option.some.injEq] at ho
        exact ⟨trivial, s, rfl, ho⟩
  cases hv with
  | bool h => rw [kd_index_cell _ _ h, bind_ok]; exact hplain _ h (by simp)
  | num h _ _ _ => rw [kd_index_cell _ _ h, bind_ok]; exact hplain _ h (by simp)
  | amt h _ _ _ _ => rw [kd_index_cell _ _ h, bind_ok]; exact hplain _ h (by simp)
  | text h _ _ => rw [kd_index_cell _ _ h, bind_ok]; exact hplain _ h (by simp)
  | list h _ _ => rw [kd_index_cell _ _ h, bind_ok]; exact hplain _ h (by simp)
  | inst h _ => rw [kd_index_cell _ _ h, bind_ok]; exact hplain _ h (by simp)
  | keyed h _ _ _ => rw [kd_index_cell _ _ h, bind_ok]; exact hplain _ h (by simp)
  | @range _ lo hi x y h hx hy =>
    rw [kd_index_cell _ _ h]
    simp only [bind_ok]
    step with kd_sc_kind_spec heap lo x nodes hx as ⟨o, ho⟩
    step with kd_sc_kind_spec heap hi y nodes hy as ⟨o1, ho1⟩
    cases o with
    | none =>
      cases hs : scOf x with
      | none => simp [KdShapeRep, kdShapeOf, hs]
      | some s => simp [hs] at ho
    | some a =>
      cases hs : scOf x with
      | none => simp [hs] at ho
      | some l =>
        simp only [hs, Option.map_some, Option.some.injEq] at ho
        cases o1 with
        | none =>
          cases hs1 : scOf y with
          | none => simp [KdShapeRep, kdShapeOf, hs, hs1]
          | some s => simp [hs1] at ho1
        | some b =>
          cases hs1 : scOf y with
          | none => simp [hs1] at ho1
          | some hh =>
            simp only [hs1, Option.map_some, Option.some.injEq] at ho1
            simp only
            split_ifs with hab
            · step with s1_op_cmp_spec heap lo hi x y nodes hx hy as ⟨c, hc⟩
              simp only [opCmp, hs, hs1, Option.bind_eq_bind, Option.bind_some] at hc
              cases c with
              | none =>
                simp only [spec_ok, bind_ok, Bool.false_eq_true, ↓reduceIte, KdShapeRep]
                simp only [kdShapeOf, hs, hs1]
                cases hcmp : Sc.cmp l hh <;> simp_all [KdOptOrd]
              | some o =>
                cases hcmp : Sc.cmp l hh with
                | none => simp [hcmp, KdOptOrd] at hc
                | some o' =>
                  simp only [hcmp, KdOptOrd] at hc
                  cases o <;> cases o' <;> simp only [OrderingRep] at hc <;>
                    simp_all [KdShapeRep, kdShapeOf]
            · have hne : a.val ≠ b.val := fun e => hab (by scalar_tac)
              simp only [spec_ok, KdShapeRep, kdShapeOf, hs, hs1]
              have : Sc.cmp l hh ≠ some .lt := by
                intro hlt
                have := kd_sc_cmp_isSome.mp (by rw [hlt]; rfl)
                omega
              simp [this]

theorem kd_matches_some_spec (heap : eval.heap.Heap) (part : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap part.val v) :
    eval.keyed.matches_some heap part ⦃ r => (r = true ↔ kdShapeOf v ≠ .never) ⦄ := by
  unfold eval.keyed.matches_some
  step with kd_shape_of_spec heap part v nodes hv as ⟨s, hs⟩
  cases s with
  | Point a k =>
    obtain ⟨-, t, ht, -⟩ := hs
    simp [ht]
  | Span lo hi k =>
    obtain ⟨-, -, l, h, -, -, -, ht, -⟩ := hs
    simp [ht]
  | Never => simp only [KdShapeRep] at hs; simp [hs]

/-- The scalar at which a part that matches some scalar starts. -/
def kdStart : KdShape → Option Sc
  | .point s => some s
  | .span l _ => some l
  | .never => none

/-- No scalar at or after `t` matches the part (for a range of another kind than `t`, true). -/
def kdEndsBefore : KdShape → Sc → Prop
  | .point s, t => Sc.cmp s t = some .lt
  | .span _ h, t => Sc.cmp h t ≠ some .gt
  | .never, _ => True

theorem kd_kind_and_start_spec (heap : eval.heap.Heap) (part : Usize) (v : Value)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap part.val v)
    (hn : kdShapeOf v ≠ .never) :
    eval.keyed.kind_and_start heap part ⦃ r => ∃ w s, ValueRep nodes heap r.2.val w ∧
      scOf w = some s ∧ kdStart (kdShapeOf v) = some s ∧ r.1.val = scKind s ⦄ := by
  unfold eval.keyed.kind_and_start
  step with kd_shape_of_spec heap part v nodes hv as ⟨sh, hsh⟩
  cases sh with
  | Point a k =>
    obtain ⟨ha, s, hs, hk⟩ := hsh
    simp only [spec_ok]
    exact ⟨v, s, by rw [ha]; exact hv, kd_shape_point hs, by simp [hs, kdStart], hk⟩
  | Span lo hi k =>
    obtain ⟨x, y, l, h, -, hx, -, hs, hl, -, hk⟩ := hsh
    simp only [spec_ok]
    exact ⟨x, l, hx, hl, by simp [hs, kdStart], hk⟩
  | Never => exact absurd hsh hn

theorem kd_ends_before_spec (heap : eval.heap.Heap) (part start : Usize) (v w : Value) (t : Sc)
    (nodes : List ir.program.Node) (hv : ValueRep nodes heap part.val v)
    (hw : ValueRep nodes heap start.val w) (ht : scOf w = some t) (hn : kdShapeOf v ≠ .never) :
    eval.keyed.ends_before heap part start ⦃ r => (r = true ↔ kdEndsBefore (kdShapeOf v) t) ⦄ := by
  unfold eval.keyed.ends_before
  step with kd_shape_of_spec heap part v nodes hv as ⟨sh, hsh⟩
  cases sh with
  | Point a k =>
    obtain ⟨ha, s, hs, -⟩ := hsh
    have hsv : scOf v = some s := kd_shape_point hs
    have ha' : ValueRep nodes heap a.val v := by rw [ha]; exact hv
    step with s1_op_cmp_spec heap a start v w nodes ha' hw as ⟨o, ho⟩
    simp only [opCmp, hsv, ht, Option.bind_eq_bind, Option.bind_some] at ho
    rw [hs]
    simp only [kdEndsBefore]
    cases o with
    | none => cases hc : Sc.cmp s t <;> simp_all [KdOptOrd]
    | some o =>
      cases hc : Sc.cmp s t with
      | none => simp [hc, KdOptOrd] at ho
      | some o' =>
        simp only [hc, KdOptOrd] at ho
        cases o <;> cases o' <;> simp_all [OrderingRep]
  | Span lo hi k =>
    obtain ⟨x, y, l, h, -, -, hy, hs, -, hh, -⟩ := hsh
    step with s1_op_cmp_spec heap hi start y w nodes hy hw as ⟨o, ho⟩
    simp only [opCmp, hh, ht, Option.bind_eq_bind, Option.bind_some] at ho
    rw [hs]
    simp only [kdEndsBefore]
    cases o with
    | none => cases hc : Sc.cmp h t <;> simp_all [KdOptOrd]
    | some o =>
      cases hc : Sc.cmp h t with
      | none => simp [hc, KdOptOrd] at ho
      | some o' =>
        simp only [hc, KdOptOrd] at ho
        cases o <;> cases o' <;> simp_all [OrderingRep]
  | Never => exact absurd hsh hn


theorem kd_check_range_last_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) kv) (hl : Lemma.Link.KeyRangeLast kv) :
    eval.keyed.check_range_last heap key ⦃ _ => True ⦄ := by
  have hlen : kv.length = key.val.length := by simpa using hk.length_eq.symm
  unfold eval.keyed.check_range_last eval.keyed.check_range_last_loop
  have hmax := key.property
  apply loop.spec_decr_nat (measure := fun (k : Usize) => key.val.length - k.val)
    (inv := fun k => k.val = 0 ∨ k.val < key.val.length)
  · intro k hki
    unfold eval.keyed.check_range_last_loop.body
    step as ⟨k1, hk1⟩
    split_ifs with hlt
    · have hlt' : k.val + 1 < key.val.length := by scalar_tac
      step as ⟨x, hx⟩
      obtain ⟨_, hxv⟩ := kd_forall₂_getElem hk (j := k.val) (by simp; omega)
      have hxv' : ValueRep nodes heap x.val kv[k.val] := by simpa [hx] using hxv
      have hnr := hl k.val kv[k.val] (by simp) (by omega)
      generalize kv[k.val] = vk at hxv' hnr
      cases hxv' with
      | range h _ _ => exact absurd rfl (hnr _ _)
      | bool h | num h _ _ _ | amt h _ _ _ _ | text h _ _ | list h _ _ | inst h _
        | keyed h _ _ _ =>
        have hb := (List.getElem?_eq_some_iff.mp h)
        step as ⟨c, hc⟩
        rw [hc, hb.2]
        simp only [bind_ok, spec_ok]
        exact ⟨by omega, by omega⟩
    · simp
  · simp

end Lemma.Proofs
