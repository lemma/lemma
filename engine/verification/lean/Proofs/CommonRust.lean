module
import Aeneas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Generated.Funs
public import Specification.Ir.Representable
public import Specification.Link.Dimensions
public import Specification.Link.Numbers
public import Specification.Link.Plan
public import Specification.Link.ReasonsScope
public import Specification.Link.Static
public import Specification.Link.Steps

/-! # Facts that several parts of the proofs need, and that need no other proof, about the translated Rust -/

@[expose] public section

namespace Lemma.Link.F1
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir

/-- The loop of `narrow_dimension`. -/
theorem narrow_loop_spec (d : Slice (Usize × I128)) (out : alloc.vec.Vec (Usize × I64)) (i : Usize)
    (hfit : ∀ p ∈ d.val, -2 ^ 63 ≤ p.2.val ∧ p.2.val < 2 ^ 63) (hi : i.val ≤ d.val.length)
    (ho : out.val.map (fun p => (p.1, p.2.val)) = (d.val.take i.val).map (fun p => (p.1, p.2.val))) :
    eval.context.narrow_dimension_loop d out i ⦃ r =>
      r.val.map (fun p => (p.1, p.2.val)) = d.val.map (fun p => (p.1, p.2.val)) ⦄ := by
  unfold eval.context.narrow_dimension_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I64) × Usize) => d.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ d.val.length ∧
      q.1.val.map (fun p => (p.1, p.2.val)) = (d.val.take q.2.val).map (fun p => (p.1, p.2.val)))
  · rintro ⟨w, j⟩ ⟨hj, hq⟩
    simp only at hj hq ⊢
    unfold eval.context.narrow_dimension_loop.body
    have hl := Slice.len_val d
    by_cases hlt : j < Slice.len d
    · have hjl : j.val < d.val.length := by scalar_tac
      obtain ⟨⟨x1, x2⟩, hx⟩ : ∃ x, d.val[j.val]? = some x := ⟨_, List.getElem?_eq_getElem hjl⟩
      have ix : Slice.index_usize d j = ok (x1, x2) := by simp [Slice.index_usize, hx]
      simp only [hlt, ↓reduceIte, ix, bind_ok]
      have hf := hfit _ (List.mem_of_getElem? hx)
      simp only at hf
      have hmin : (IScalar.cast .I128 core.num.I64.MIN).val = -2 ^ 63 := by
        rw [IScalar.val_mod_pow_greater_numBits _ _ (by simp [IScalarTy.numBits])]
        simp [core.num.I64.MIN, I64.rMin]
      have hmax : (IScalar.cast .I128 core.num.I64.MAX).val = 2 ^ 63 - 1 := by
        rw [IScalar.val_mod_pow_greater_numBits _ _ (by simp [IScalarTy.numBits])]
        simp [core.num.I64.MAX, I64.rMax]
      have hw : w.val.length = j.val := by
        have := congrArg List.length hq
        simpa [Nat.min_eq_left hj] using this
      have hdp : d.val.length ≤ Usize.max := d.property
      step*
      · have hc : i6.val = x2.val := by
          rw [i6_post, IScalar.cast_val_eq]
          simp only [IScalarTy.numBits]
          have h64 : min 64 128 = 64 := rfl
          simp only [h64]
          apply Int.bmod_eq_of_le <;> omega
        refine ⟨by omega, ?_, by omega⟩
        have hv : (x1, i6).2.val = x2.val := hc
        rw [out1_post, i7_post, List.take_add_one, hx]
        simp [hq, hc]
    · have hjv : j.val = d.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte, spec_ok]
      rw [hjv, List.take_length] at hq
      exact hq
  · exact ⟨hi, ho⟩

theorem apply_none_of_view_none {δ : Precision} {op : Op} {xs : List Value}
    (h : xs.mapM Ir.view = none) : Op.apply δ op xs = none := by
  unfold Op.apply
  rw [h]
  split <;> first | rfl | contradiction

end Lemma.Link.F1

namespace Lemma.Proofs
open Aeneas Aeneas.Std Result

theorem spec_imp_exists {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) :
    ∃ v, x = ok v ∧ P v := by
  cases hx : x <;> simp_all

end Lemma.Proofs

namespace Lemma.Link.HeapSpec
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir Lemma.Link

theorem copy_ids_loop_spec (a : Slice Usize) (copy : alloc.vec.Vec Usize) (i : Usize)
    (hi : i.val ≤ a.val.length) (h : copy.val = a.val.take i.val) :
    eval.copies.copy_ids_loop a copy i ⦃ r => r.val = a.val ⦄ := by
  unfold eval.copies.copy_ids_loop eval.copies.copy_ids_loop.body
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => a.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.val.length ∧ q.1.val = a.val.take q.2.val)
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc ⊢
    have hlen := Slice.len_val a
    split_ifs with hlt
    · have hlt' : j.val < a.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨c', hc'⟩
      step as ⟨j', hj'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hc', hc, hj', List.take_add_one, List.getElem?_eq_getElem hlt', hx]
      simp
    · simp only [spec_ok]
      have : j.val = a.val.length := by scalar_tac
      rw [hc, this]; simp
  · exact ⟨hi, h⟩

end Lemma.Link.HeapSpec

namespace Lemma.Link
open Aeneas Aeneas.Std Result WP

theorem s1_one_id (a : Usize) : eval.copies.one_id a ⦃ r => r.val = [a] ⦄ := by
  unfold eval.copies.one_id alloc.vec.Vec.with_capacity
  step*

end Lemma.Link

namespace Lemma.Machine
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Link Lemma.Link.Lists Lemma.Link.HeapSpec Lemma.Ir

theorem forall₂_snoc_inv {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {a : α} {m : List β}, List.Forall₂ R (l ++ [a]) m →
      ∃ m1 b, m = m1 ++ [b] ∧ List.Forall₂ R l m1 ∧ R a b
  | [], a, m, h => by
    cases h with
    | cons hab hnil =>
      cases hnil
      exact ⟨[], _, rfl, List.Forall₂.nil, hab⟩
  | x :: l, a, m, h => by
    cases h with
    | cons hxy hrest =>
      obtain ⟨m1, b, rfl, h1, hab⟩ := forall₂_snoc_inv hrest
      exact ⟨_ :: m1, b, rfl, List.Forall₂.cons hxy h1, hab⟩

end Lemma.Machine

namespace Lemma.Machine
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Link.HeapSpec

theorem forall₂_fun {α β : Type} {R : α → β → Prop} (hR : ∀ a b b', R a b → R a b' → b = b') :
    ∀ {xs : List α} {ys zs : List β}, List.Forall₂ R xs ys → List.Forall₂ R xs zs → ys = zs
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h hr, .cons h' hr' => by
    rw [hR _ _ _ h h', forall₂_fun hR hr hr']

end Lemma.Machine

namespace Lemma.Machine
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem vec_index_usize_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize) (x : T)
    (h : v.val[i.val]? = some x) : alloc.vec.Vec.index_usize v i = ok x := by
  simp [alloc.vec.Vec.index_usize, h]

end Lemma.Machine

namespace Lemma.Machine
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem scan_vec_index_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize) (x : T)
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

theorem scan_forall₂_get? {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) (i : Nat) (x : β) (hx : l2[i]? = some x) :
    ∃ y, l1[i]? = some y ∧ R y x := by
  have hl := List.Forall₂.length_eq h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
  have hi' : i < l1.length := by omega
  exact ⟨l1[i], List.getElem?_eq_getElem hi', (List.forall₂_iff_get.mp h).2 i hi' hi⟩

theorem reqValRep_node {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {i : Nat}
    {y : ReqVal} (h : ReqValRep vals heap i y) : ∃ val, vals[i]? = some val := by
  cases h <;> exact ⟨_, ‹_›⟩

end Lemma.Machine

namespace Lemma.Proofs
open Aeneas Aeneas.Std Result WP

@[simp] theorem deref_val {T : Type} (v : alloc.vec.Vec T) :
    (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

end Lemma.Proofs

namespace Lemma.Link.Meas
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir

theorem dim_usize_max (hp : Platform64) : Usize.max = 2 ^ 64 - 1 := by
  unfold Platform64 at hp
  simp [Usize.max, Usize.numBits, hp]

theorem vindex_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok v.val[i.val] := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, List.getElem?_eq_getElem h]

end Lemma.Link.Meas

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP
open Lemma.Ir Lemma.Proofs

theorem clone_usize_ok (x : Usize) : core.clone.CloneUsize.clone x = ok x := by
  simp

end Lemma.Link

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir

theorem slice_at {T : Type} {s : Slice T} (i : Usize) {x : T} (h : s.val[i.val]? = some x) :
    Slice.index_usize s i = ok x := by
  simp [Slice.index_usize, h]

theorem vec_at {T : Type} {v : alloc.vec.Vec T} (i : Usize) {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  simp [alloc.vec.Vec.index_usize, h]

theorem slice_len_lt {T : Type} (v : Slice T) (j : Usize) :
    (j < Slice.len v) ↔ j.val < v.val.length := by
  have : (Slice.len v).val = v.val.length := rfl
  constructor <;> intro h <;> scalar_tac

theorem forall₂_getElem?' {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {i : Nat} {b : β} (hi : m[i]? = some b) :
    ∃ a, l[i]? = some a ∧ R a b := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hr _ ih =>
    cases i with
    | zero => simp at hi; subst hi; exact ⟨_, rfl, hr⟩
    | succ i => simpa using ih (by simpa using hi)

end Lemma.Link

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP
open Lemma.Ir Lemma.Proofs

theorem scopeA_args_get {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) {j : Nat} {ra : ir.program.Argument}
    (hj : args[j]? = some ra) :
    ∃ a, ars[j]? = some a ∧ NatRep ra.label a.1 ∧ ExprRep nodes ra.expr.val a.2 := by
  induction args generalizing ars j with
  | nil => simp at hj
  | cons x xs ih =>
    cases h with
    | cons hl he hr =>
      cases j with
      | zero => simp at hj; subst hj; exact ⟨_, rfl, hl, he⟩
      | succ j => exact ih hr hj

theorem scopeA_args_length {nodes : List ir.program.Node} {args : List ir.program.Argument}
    {ars : List (Nat × Expr)} (h : ArgsRep nodes args ars) : args.length = ars.length := by
  induction args generalizing ars with
  | nil => cases h; rfl
  | cons x xs ih => cases h with | cons hl he hr => simp [ih hr]

theorem scopeA_factors_get {nodes : List ir.program.Node} {fs : List ir.program.Factor}
    {fl : List (Expr × Nat × Nat × Int)} (h : FactorsRep nodes fs fl) {j : Nat}
    {f : ir.program.Factor} (hj : fs[j]? = some f) :
    ∃ x, fl[j]? = some x ∧ ExprRep nodes f.instance.val x.1 ∧ NatRep f.measure x.2.1 ∧
      NatRep f.unit x.2.2.1 := by
  induction fs generalizing fl j with
  | nil => simp at hj
  | cons y ys ih =>
    cases h with
    | cons he hm hu hz hr =>
      cases j with
      | zero => simp at hj; subst hj; exact ⟨_, rfl, he, hm, hu⟩
      | succ j => exact ih hr hj

theorem scopeA_factors_length {nodes : List ir.program.Node} {fs : List ir.program.Factor}
    {fl : List (Expr × Nat × Nat × Int)} (h : FactorsRep nodes fs fl) :
    fs.length = fl.length := by
  induction fs generalizing fl with
  | nil => cases h; rfl
  | cons y ys ih => cases h with | cons he hm hu hz hr => simp [ih hr]

end Lemma.Link

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir

theorem Tt_fits_i64 (x : I128) :
    plan.types.fits_i64 x ⦃ b => b = true ↔ (-(2 : Int) ^ 63 ≤ x.val ∧ x.val < 2 ^ 63) ⦄ := by
  unfold plan.types.fits_i64
  by_cases h : x < (-9223372036854775808)#i128
  · simp only [h, ↓reduceIte, spec_ok]
    have : x.val < -(2 : Int) ^ 63 := by scalar_tac
    constructor
    · intro h'; exact absurd h' (by simp)
    · intro h'; omega
  · simp only [h, ↓reduceIte, spec_ok, decide_eq_true_eq]
    have : ¬ x.val < -(2 : Int) ^ 63 := by intro hh; apply h; scalar_tac
    constructor
    · intro h'; refine ⟨by omega, ?_⟩; scalar_tac
    · rintro ⟨h1, h2⟩; scalar_tac

theorem Tt_find_self {α : Type} (f : α → Nat) : ∀ (l : List α) (p : α), (l.map f).Pairwise (· < ·) → p ∈ l →
    l.find? (fun q => f q == f p) = some p := by
  intro l
  induction l with
  | nil => intro p _ h; simp at h
  | cons x t ih =>
    intro p hp hm
    rw [List.map_cons, List.pairwise_cons] at hp
    rcases List.mem_cons.mp hm with rfl | hm
    · simp
    · have hlt := hp.1 (f p) (List.mem_map.mpr ⟨p, hm, rfl⟩)
      have : (f x == f p) = false := by simp; omega
      simp [this, ih p hp.2 hm]

theorem Tt_contains_slice (s : Slice Usize) (x : Usize) :
    plan.types.contains s x ⦃ r => r = true ↔ x ∈ s.val ⦄ := by
  unfold plan.types.contains plan.types.contains_loop plan.types.contains_loop.body
  apply loop.spec_decr_nat (measure := fun (q : Bool × Usize) => s.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ s.val.length ∧
      (q.1 = true ↔ ∃ i, i < q.2.val ∧ s.val[i]? = some x))
  · rintro ⟨found, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    split_ifs with hf hl
    · simp only [spec_ok]
      obtain ⟨j, hj, hjx⟩ := h.mp hf
      exact ⟨fun _ => List.mem_of_getElem? hjx, fun _ => hf⟩
    · have hs : i.val < s.val.length := hl
      step as ⟨y, hy⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi']
      have hnf : ¬ ∃ j, j < i.val ∧ s.val[j]? = some x := fun hh => hf (h.mpr hh)
      constructor
      · intro hd
        have hyx : y = x := by simpa using hd
        exact ⟨i.val, by omega, by rw [List.getElem?_eq_getElem hs, ← hy, hyx]⟩
      · rintro ⟨j, hj, hjx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact absurd ⟨j, hlt, hjx⟩ hnf
        · subst heq
          rw [List.getElem?_eq_getElem hs] at hjx
          have : y = x := by rw [hy]; exact Option.some.inj hjx
          simpa using this
    · simp only [spec_ok]
      have : i.val = s.val.length := by scalar_tac
      rw [this] at h
      constructor
      · intro hx; exact absurd hx hf
      · intro hx
        obtain ⟨j, hj⟩ := List.getElem_of_mem hx
        exact absurd (h.mpr ⟨j, hj.1, by rw [List.getElem?_eq_getElem hj.1, hj.2]⟩) hf
  · simp

theorem Tt_F2_get' {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) (i : Nat) (a : α) (ha : l[i]? = some a) :
    ∃ b, m[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons hr _ ih =>
    cases i with
    | zero => simp at ha; subst ha; exact ⟨_, rfl, hr⟩
    | succ i => exact ih i (by simpa using ha)

theorem Tt_defs_len {rp : ir.program.Program} {P : Program} (hP : ProgramRep rp P) :
    rp.definitions.val.length = P.definitions.length := hP.1.length_eq

end Lemma.Link

namespace Lemma.Link.TMFun
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir

theorem natRep_fun {u : Usize} {l l' : Nat} (h : NatRep u l) (h' : NatRep u l') : l = l' :=
  h.1.symm.trans h'.1

theorem intRep_fun {z : I64} {l l' : Int} (h : IntRep z l) (h' : IntRep z l') : l = l' :=
  h.1.symm.trans h'.1

theorem setRep_fun {v : alloc.vec.Vec Usize} {s s' : Finset Nat} (h : SetRep v s)
    (h' : SetRep v s') : s = s' := h.2.2.trans h'.2.2.symm

theorem dimRep_fun {v : alloc.vec.Vec (Usize × I64)} {d d' : Dimension} (h : DimRep v d)
    (h' : DimRep v d') : d = d' :=
  Finsupp.ext fun m => by rw [h.2.2 m, h'.2.2 m]

theorem node_eq {nodes : List ir.program.Node} {i : Nat} {a b : ir.program.Node}
    (h : nodes[i]? = some a) (h' : nodes[i]? = some b) : a = b :=
  Option.some.inj (h.symm.trans h')

end Lemma.Link.TMFun

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs

theorem ExprRep.node {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    (h : ExprRep nodes i e) : ∃ n, nodes[i]? = some n := by
  cases h <;> exact ⟨_, by assumption⟩

end Lemma.Link

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

theorem typ_tyRep_elem {e : ir.syntax.Elem} {T : Ty} (h : TyRep (.Elem e) T) :
    ∃ E, T = .elem E ∧ ElemRep e E := by
  cases T <;> simp_all [TyRep]

theorem typ_tyRep_list {e : ir.syntax.Elem} {T : Ty} (h : TyRep (.List e) T) :
    ∃ E, T = .list E ∧ ElemRep e E := by
  cases T <;> simp_all [TyRep]

end Lemma.Link

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir
open Classical

theorem typ_take_map_succ {α β : Type} (f : α → β) (l : List α) (i : Nat) (hi : i < l.length) :
    (l.take (i + 1)).map f = (l.take i).map f ++ [f l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append]
  rfl

end Lemma.Link

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Ir

theorem typ_slice_index {α : Type} (v : Slice α) (i : Usize) (x : α)
    (h : v.val[i.val]? = some x) : Slice.index_usize v i = ok x := by
  simp [Slice.index_usize, h]

theorem typ_natrep_eq {a b : Usize} {x y : Nat} (ha : NatRep a x) (hb : NatRep b y) :
    a = b ↔ x = y := by
  constructor
  · rintro rfl; rw [← ha.1, ← hb.1]
  · intro h; exact UScalar.eq_of_val_eq (by rw [ha.1, hb.1]; exact h)

end Lemma.Link

namespace Lemma.Link.QueryGraph
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir Lemma.Link Lemma.Link.HeapSpec

theorem matches_snoc {κ w : Key} {s x : Segment} (h : Key.Matches κ w) (hx : Segment.Matches s x) :
    Key.Matches (κ ++ [s]) (w ++ [x]) :=
  List.rel_append h (List.Forall₂.cons hx List.Forall₂.nil)

end Lemma.Link.QueryGraph

namespace Lemma.Ir.AbsStep
open Classical

theorem take_get_some {α : Type} {l : List α} {n i : Nat} {x : α} (h : (l.take n)[i]? = some x) :
    l[i]? = some x := by
  have hi : i < (l.take n).length := (List.getElem?_eq_some_iff.mp h).1
  have hin : i < n := by simp at hi; omega
  rwa [List.getElem?_take_of_lt hin] at h

end Lemma.Ir.AbsStep

namespace Lemma.Link.QueryLists
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Link.Lists

theorem mapM_some_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → r.length = l.length
  | [], r, h => by simp at h; subst h; rfl
  | x :: l, r, h => by
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hr : l.mapM f with
      | none => simp [hx, hr] at h
      | some r' =>
        have h' : y :: r' = r := by simpa [hx, hr] using h
        subst h'
        simp [mapM_some_length f l r' hr]

theorem ite_ok_or (b x : Bool) :
    (if b = true then (ok true : Result Bool) else ok x) = ok (b || x) := by
  cases b <;> rfl

end Lemma.Link.QueryLists

namespace Lemma.Link.QuerySearch
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir
open Lemma.Ir.AbsStep
open Classical

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 → ∀ {a : α}, a ∈ l1 → ∃ b ∈ l2, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab hr, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr'⟩ := forall₂_mem_left hr h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr'⟩

end Lemma.Link.QuerySearch

namespace Lemma.Link.QueryWays
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Link Lemma.Ir

theorem pre_get {α : Type} {l l' : List α} (h : l <+: l') {k : Nat} {x : α}
    (hk : l[k]? = some x) : l'[k]? = some x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1, hk]

end Lemma.Link.QueryWays

namespace Lemma.Link.QueryWorld
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

theorem count_set_true : ∀ (L : List Bool) (d : Nat), L[d]? = some false →
    (L.set d true).count false + 1 = L.count false
  | [], d, h => by simp at h
  | b :: L, 0, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp
  | b :: L, d + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    have := count_set_true L d h
    simp only [List.set_cons_succ, List.count_cons]
    omega

end Lemma.Link.QueryWorld

namespace Lemma.Size
open Aeneas Aeneas.Std Lemma.Proofs

theorem vec_new {T : Type} : (alloc.vec.Vec.new T).val = [] := rfl

end Lemma.Size

namespace Lemma.Link.WorldId
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir Lemma.Link.HeapSpec

theorem from_err {T : Type} (e : eval.storage.Stop) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame eval.storage.Stop) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

end Lemma.Link.WorldId

namespace Lemma.Link.WorldEnsure
open Classical
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec
variable {nodes : List ir.program.Node} {c : Ctx}

theorem nodup_lt_length {xs : List Nat} (hn : xs.Nodup) {n : Nat} (h : ∀ x ∈ xs, x < n) :
    xs.length ≤ n := by
  have := List.Nodup.length_le_card (α := Fin n) (l := xs.pmap (fun x h => ⟨x, h⟩) h)
    (hn.pmap (fun _ _ _ _ h => by simpa using h))
  simpa using this

end Lemma.Link.WorldEnsure

namespace Lemma.Ir.AbsStep
open Classical

theorem idx_of_f2 {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {u : List β},
    List.Forall₂ R l u → ∀ (n : Nat) a b, l[n]? = some a → u[n]? = some b → R a b
  | _, _, .nil, n, _, _, h, _ => by simp at h
  | _, _, .cons h0 hr, 0, _, _, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    exact h0
  | _, _, .cons _ hr, n + 1, _, _, h1, h2 => idx_of_f2 hr n _ _ (by simpa using h1) (by simpa using h2)

end Lemma.Ir.AbsStep

namespace Lemma.Ir.AbsStep
open Classical
variable {Φ : Frame} {tb : Expr} {ks : List Expr}

theorem f2_append_one {α β : Type} {R : α → β → Prop} {l : List α} {u : List β} {a : α} {b : β}
    (h : List.Forall₂ R l u) (hab : R a b) : List.Forall₂ R (l ++ [a]) (u ++ [b]) :=
  List.rel_append h (.cons hab .nil)

end Lemma.Ir.AbsStep

namespace Lemma.Ir.QueryDepthW.Rank
open Classical

theorem finA_appendOut {vs : List Value} {v : Value} (h : appendOut vs = some (.val v)) :
    ∃ a b xa xb, vs = [a, b] ∧ a.asList? = some xa ∧ b.asList? = some xb ∧ v = .list (xa ++ xb) := by
  unfold appendOut at h
  split at h
  · obtain ⟨xa, hxa, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xb, hxb, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact ⟨_, _, xa, xb, rfl, hxa, hxb, rfl⟩
  · cases h

end Lemma.Ir.QueryDepthW.Rank

namespace Lemma.Ir.QueryDepthW.Rank
open Classical
variable {w : World} {A : Annotations}

theorem RKP.matches_snoc : ∀ {p q : Key} {s : Segment}, Key.Matches (p ++ [s]) q →
    ∃ q0 y, q = q0 ++ [y] ∧ Key.Matches p q0 ∧ Segment.Matches s y
  | [], q, s, h => by
    cases h with
    | cons hsy hn =>
      cases hn
      exact ⟨[], _, rfl, List.Forall₂.nil, hsy⟩
  | a :: p, q, s, h => by
    cases h with
    | cons hab hr =>
      obtain ⟨q0, y, rfl, hm, hsy⟩ := RKP.matches_snoc hr
      exact ⟨_ :: q0, y, rfl, List.Forall₂.cons hab hm, hsy⟩

end Lemma.Ir.QueryDepthW.Rank

namespace Lemma.Ir.QuerySimStepBasic
open Classical

theorem hasPresent_noValue {o : Outcome} (h : o.HasPresent) : o.NoValue := by
  intro v hv
  subst hv
  obtain ⟨s, hs, -⟩ := h
  simp [Outcome.sources] at hs

theorem forall₂_any {α β : Type} {R : α → β → Prop} {f : α → Bool} {g : β → Bool}
    (hfg : ∀ a b, R a b → f a = g b) {l : List α} {l' : List β} (h : List.Forall₂ R l l') :
    l.any f = l'.any g := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [List.any_cons, hfg _ _ hab, ih]

end Lemma.Ir.QuerySimStepBasic

namespace Lemma.Ir.QuerySimStepList
open Classical
open QuerySimStepBasic

theorem forall₂_append {α β : Type} {R : α → β → Prop} {a c : List α} {b d : List β}
    (h₁ : List.Forall₂ R a b) (h₂ : List.Forall₂ R c d) : List.Forall₂ R (a ++ c) (b ++ d) :=
  List.rel_append h₁ h₂

theorem extend_ne (Φ : Frame) (op : Expr) (t : Thunk) (j : Nat) : Φ.extend op t j ≠ Φ := by
  intro h
  have := congrArg (fun F : Frame => F.bound.length) h
  simp [Frame.extend, Frame.bound] at this

theorem forces_reads {M : Memo} {t : Thunk} {rt : List Place} {o : Outcome}
    (h : Forces M t rt o) : rt = t.reads := by
  cases h <;> rfl

end Lemma.Ir.QuerySimStepList

namespace Lemma.Ir.QuerySimStepStrict
open Classical
open QuerySimStepBasic

theorem gets_total (g : Place → Outcome) :
    ∀ ps : List Place, Gets (fun r => some (g r)) ps (ps.map g)
  | [] => .nil
  | _ :: ps => .cons rfl (gets_total g ps)

end Lemma.Ir.QuerySimStepStrict

namespace Lemma.Ir.QueryDepthW.QueryTwo
open Classical

theorem not_element {Φ : Frame} {x : Expr} (hx : ∀ k, x ≠ .binder k) : ¬ Place.IsElement ⟨Φ, x⟩ := by
  rintro ⟨k, hk, -⟩
  exact hx k hk

end Lemma.Ir.QueryDepthW.QueryTwo

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP
open Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

theorem rr_ids_inj {l1 l2 : List Usize} (h : l1.map (·.val) = l2.map (·.val)) : l1 = l2 :=
  (List.map_injective_iff.mpr (fun _ _ hab => UScalar.eq_of_val_eq hab)) h

end Lemma.Link

namespace Lemma.Link.SC
open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link
open Classical

theorem scopeR_platform64 {rp ra P A} (hI : PlanInputs rp ra P A) : Platform64 :=
  hI.2.2.2.2.1.1

end Lemma.Link.SC

namespace Lemma.Link
open Lemma.Ir
open Classical

theorem fits_idx {a : Ann} {e : Expr} (h : Ann.Fits a e) {i : Nat} {p : Expr}
    (hp : e.parts[i]? = some p) : ∃ a', a.parts[i]? = some a' ∧ Ann.Fits a' p := by
  cases h with
  | node hl h =>
    have hi : i < e.parts.length := (List.getElem?_eq_some_iff.mp hp).1
    have hi' : i < a.parts.length := by omega
    refine ⟨a.parts[i], List.getElem?_eq_getElem hi', h (a.parts[i], p) ?_⟩
    apply List.mem_iff_getElem?.mpr
    exact ⟨i, List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hi', hp⟩⟩

end Lemma.Link

namespace Lemma.Ir
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Link

theorem Gets.in_memo {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ r ∈ ps, M r ≠ none := by
  induction h with
  | nil => simp
  | cons h hr ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [h]
    · exact ih x hx

end Lemma.Ir

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir Lemma.Machine

/-- The readings of the paths of two lists, one after the other. -/
theorem gvr_forall₂_split {α β : Type} {R : α → β → Prop} {a b : List α} {ns : List β}
    (h : List.Forall₂ R (a ++ b) ns) :
    ∃ na nb, ns = na ++ nb ∧ List.Forall₂ R a na ∧ List.Forall₂ R b nb := by
  refine ⟨ns.take a.length, ns.drop a.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · simpa using List.forall₂_take a.length h
  · simpa using List.forall₂_drop a.length h

end Lemma.Link

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir

theorem given_segRep_functional {s : eval.heap.Seg} {g g' : Segment} (h : SegRep s g)
    (h' : SegRep s g') : g = g' := by
  cases s <;> cases g <;> cases g' <;> simp_all [SegRep, NatRep, WordRep]

theorem gs_measure_exponents_loop (fs : Slice eval.request.ReqFactor)
    (v : alloc.vec.Vec (Usize × I64)) (i : Usize) (hi : i.val ≤ fs.val.length)
    (hv : v.val = (fs.val.take i.val).map fun f => (f.measure, f.exponent)) :
    eval.given.measure_exponents_loop fs v i
      ⦃ r => r.val = fs.val.map fun f => (f.measure, f.exponent) ⦄ := by
  unfold eval.given.measure_exponents_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Usize × I64) × Usize) => fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧
      q.1.val = (fs.val.take q.2.val).map fun f => (f.measure, f.exponent))
  · rintro ⟨w, j⟩ ⟨hj, hw⟩
    simp only at hj hw ⊢
    unfold eval.given.measure_exponents_loop.body
    by_cases h2 : j.val < fs.val.length
    · have h3 : j < Slice.len fs := by simp [Slice.len]; scalar_tac
      simp only [h3, ↓reduceIte]
      step as ⟨rf, hrf⟩
      have hlen : w.val.length < Usize.max := by
        rw [hw]; simp; scalar_tac
      step as ⟨w1, hw1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hw1, hw, hrf, hj1, List.take_add_one, List.getElem?_eq_getElem h2, List.map_append]
      rfl
    · have h3 : ¬ j < Slice.len fs := by simp [Slice.len]; omega
      simp only [h3, ↓reduceIte, spec_ok]
      rw [hw, List.take_of_length_le (by omega)]
  · exact ⟨hi, hv⟩

end Lemma.Link

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir Lemma.Machine Classical

theorem StepEnv.cellsSmall {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (h : StepEnv ctx heap c memo es) :
    CellsSmall heap := h.2.2.2.2.2.2.2.2

end Lemma.Link

namespace Lemma.Proofs
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link
open Lemma.Ir

theorem kd_conflict_symm {a b : List Value} (h : Conflict a b) : Conflict b a := by
  obtain ⟨vs, h1, h2⟩ := h
  exact ⟨vs, h2, h1⟩

end Lemma.Proofs

namespace Lemma.Proofs
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link
open Lemma.Ir

theorem kd_partMatches_plain {v : Value} (hr : ∀ x y, v ≠ .range x y) (t : Sc) :
    Ir.partMatches v t ↔ scOf v = some t := by
  cases v with
  | range x y => exact absurd rfl (hr x y)
  | _ => rfl

end Lemma.Proofs

namespace Lemma.Link.Lists
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir

theorem lb_gets_of_ext {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v) {ps : List Place}
    {os : List Outcome} (h : Gets M' ps os) (hall : ∀ r ∈ ps, M r ≠ none) : Gets M ps os := by
  induction h with
  | nil => exact .nil
  | cons hm hr ih =>
    rename_i π ps o os
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hall π (by simp))
    have h1 := hext π v hv
    rw [hm] at h1
    have := Option.some.inj h1
    subst this
    exact .cons hv (ih (fun r hr' => hall r (by simp [hr'])))

theorem lb_one_read (p : eval.outcome.Place) :
    eval.steps_lists.one_read p ⦃ r => r.val = [p] ⦄ := by
  unfold eval.steps_lists.one_read eval.copies.one_place alloc.vec.Vec.with_capacity
  step*

end Lemma.Link.Lists

namespace Lemma.Link.Lists
open Lemma.Ir

theorem lb_elementPlaces_get' (op : Expr) (Φ : Frame) (ts : List Ir.Thunk) (e : Expr) (k : Nat)
    (hk : k < ts.length) :
    (elementPlaces op Φ ts e)[k]? = some ⟨Φ.extend op ts[k] (k + 1), e⟩ := by
  simp [elementPlaces, List.getElem?_mapIdx, List.getElem?_eq_getElem hk]

end Lemma.Link.Lists

namespace Lemma.Link.Lists
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir

/-- The place that no entry has has no outcome. -/
theorem ofEntries_none {es : List Entry} {π : Place} (h : ∀ x ∈ es, x.place ≠ π) :
    Memo.ofEntries es π = none := by
  simp only [Memo.ofEntries, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
  exact h

end Lemma.Link.Lists

namespace Lemma.Link.Lists
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir Lemma.Link.HeapSpec

theorem _root_.Lemma.Link.PathRep.lt {h : eval.heap.Heap} {i : Nat} {k : Key} (hk : PathRep h i k) :
    i < h.cells.val.length := by
  cases hk <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1

end Lemma.Link.Lists

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir

theorem s1_one_place (p : eval.outcome.Place) : eval.copies.one_place p ⦃ r => r.val = [p] ⦄ := by
  unfold eval.copies.one_place alloc.vec.Vec.with_capacity
  step*

/-- A specification of a computation says that it ends with a result that the post holds of. -/
theorem s1_spec_exists {α : Type} {x : Result α} {p : α → Prop} (h : x ⦃ r => p r ⦄) :
    ∃ r, x = ok r ∧ p r := by
  cases x with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis i k => exact ((spec_vis (p := fun r => p r) i k).mp h).elim
  | div => simp at h

end Lemma.Link

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec
open Lemma.Ir

theorem ExprRep.lt {nodes : List ir.program.Node} {i : Nat} {x : Expr} (h : ExprRep nodes i x) :
    i < nodes.length := by
  cases h <;> exact (List.getElem?_eq_some_iff.mp ‹_›).1

end Lemma.Link

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir

theorem s1_same_op (a b : ir.syntax.Op) :
    ir.syntax.same_op a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold ir.syntax.same_op
  cases a <;> cases b <;> simp [ir.syntax.op_number]

theorem s1_ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b :=
  Result.ok_injective h

theorem s1_node_index (ctx : eval.context.Ctx) (place : eval.outcome.Place) (n : ir.program.Node)
    (h : ctx.program.exprs.nodes.val[place.expr.val]? = some n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ir.program.Node)
      ctx.program.exprs.nodes place.expr = ok n := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

end Lemma.Link

namespace Lemma.Link.Lists
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir
open Classical

theorem pureEnv_self' {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es) :
    PureEnv ctx heap c :=
  ⟨hE.1.1, hE.2.1.1, hE.2.1.2.2.1, hE.2.2.2.1, hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2,
    hE.2.1.2.2.2.2⟩

end Lemma.Link.Lists

namespace Lemma.Link.Lists
open Lemma.Ir Classical

theorem kd_ofEntries_exists {es : List Entry} {x : Place} {v : Outcome}
    (h : Memo.ofEntries es x = some v) : ∃ e ∈ es, e.place = x ∧ e.outcome = v := by
  unfold Memo.ofEntries at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, List.mem_of_find?_eq_some ha, by simpa using List.find?_some ha, rfl⟩

end Lemma.Link.Lists

namespace Lemma.Link
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs
open Lemma.Ir

theorem s1_gets_ext {M M' : Memo} (hext : ∀ x v, M x = some v → M' x = some v) :
    ∀ {ps : List Place} {os : List Outcome}, Gets M ps os → Gets M' ps os
  | _, _, .nil => .nil
  | _, _, .cons hm hr => .cons (hext _ _ hm) (s1_gets_ext hext hr)

theorem s1_mapM_all : ∀ {os : List Outcome} {xs : List Value},
    os.mapM Outcome.value? = some xs → os.all Outcome.IsVal = true
  | [], _, _ => rfl
  | o :: os, xs, h => by
    cases o with
    | val v =>
      simp only [List.mapM_cons, Outcome.value?] at h
      cases hh : os.mapM Outcome.value? with
      | none => simp [hh] at h
      | some ys => simpa [Outcome.IsVal] using s1_mapM_all hh
    | violation S hS => simp [List.mapM_cons, Outcome.value?] at h

theorem s1_mapM_value_length : ∀ {os : List Outcome} {xs : List Value},
    os.mapM Outcome.value? = some xs → xs.length = os.length
  | [], xs, h => by simp at h; subst h; rfl
  | o :: os, xs, h => by
    cases o with
    | val v =>
      simp only [List.mapM_cons, Outcome.value?] at h
      cases hh : os.mapM Outcome.value? with
      | none => simp [hh] at h
      | some ys =>
        simp [hh] at h
        subst h
        simp [s1_mapM_value_length hh]
    | violation S hS => simp [List.mapM_cons, Outcome.value?] at h

theorem s1_vs_two {nodes : List ir.program.Node} {heap : eval.heap.Heap} {vs : Slice Usize}
    {x y : Value} (h : List.Forall₂ (ValueRep nodes heap) (vs.val.map (·.val)) [x, y]) :
    ∃ a b, vs.val = [a, b] ∧ ValueRep nodes heap a.val x ∧ ValueRep nodes heap b.val y := by
  rcases hv : vs.val with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩ <;> simp [hv] at h
  · exact ⟨a, b, rfl, h.1, h.2⟩

theorem s1_two_ids (a b : Usize) : eval.copies.two_ids a b ⦃ r => r.val = [a, b] ⦄ := by
  unfold eval.copies.two_ids alloc.vec.Vec.with_capacity
  step*

end Lemma.Link
