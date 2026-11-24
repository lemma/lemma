import Proofs.Analyses
import Proofs.Laws
import Proofs.Loops
import Proofs.Written
import Specification.Trees

/-! What `number` writes a tree down as (`core/src/ir/number.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open ir.program Specification

/-! ## Copies -/

theorem usizes_clone (v : alloc.vec.Vec Usize) :
    alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := vec_clone (fun _ => rfl) v

theorem path_clone (x : Path) : Path.Insts.CoreCloneClone.clone x = ok x := by
  simp [Path.Insts.CoreCloneClone.clone, Root.Insts.CoreCloneClone.clone, usizes_clone]

theorem measure_type_clone (m : MeasureType) : MeasureType.Insts.CoreCloneClone.clone m = ok m := by
  obtain ⟨f, u, o⟩ := m
  cases o <;> simp [MeasureType.Insts.CoreCloneClone.clone, Owned.Insts.CoreCloneClone.clone,
    usizes_clone, path_clone, core.clone.impls.CloneUsize.clone, lift]

theorem end_type_clone (e : EndType) : EndType.Insts.CoreCloneClone.clone e = ok e := by
  cases e <;> simp [EndType.Insts.CoreCloneClone.clone, measure_type_clone]

theorem index_type_clone (x : IndexType) : IndexType.Insts.CoreCloneClone.clone x = ok x := by
  have : alloc.vec.CloneVec.clone KeyPart.Insts.CoreCloneClone x.key = ok x.key :=
    vec_clone (fun _ => rfl) x.key
  simp [IndexType.Insts.CoreCloneClone.clone, usizes_clone, this,
    core.clone.impls.CloneUsize.clone, lift]

theorem ty_clone (t : Ty) : Ty.Insts.CoreCloneClone.clone t = ok t := by
  obtain ⟨l, b⟩ := t
  cases b <;> simp [Ty.Insts.CoreCloneClone.clone, Base.Insts.CoreCloneClone.clone, usizes_clone,
    measure_type_clone, end_type_clone, index_type_clone, core.clone.impls.CloneUsize.clone, lift]

/-! ## Terms -/

/-- As many terms as planning accepts, at most. -/
def Small (terms : alloc.vec.Vec Node) : Prop := terms.val.length ≤ planning.sizes.SIZE.val

/-- The terms written so far have room for one that shows that there is no more. -/
def Roomy (terms : alloc.vec.Vec Node) : Prop := terms.val.length ≤ ir.number.ROOM.val

theorem small_before {a b : alloc.vec.Vec Node} (h : a.val <+: b.val) (hb : Small b) : Small a :=
  Nat.le_trans h.length_le hb

@[step]
theorem added_spec {α : Type} (v : alloc.vec.Vec α) (a : α)
    (h : v.val.length ≤ ir.number.ROOM.val) :
    ir.number.added v a ⦃ r => v.val <+: r.val ∧ r.val.length ≤ ir.number.ROOM.val ∧
      (r.val.length ≤ planning.sizes.SIZE.val → r.val = v.val ++ [a]) ⦄ := by
  unfold ir.number.added
  simp only [ir.number.ROOM, planning.sizes.SIZE] at *
  split_ifs with hc
  · step as ⟨r, hr⟩
    refine ⟨hr ▸ List.prefix_append _ _, by simp [hr]; scalar_tac, fun _ => hr⟩
  · simp only [spec_ok]
    exact ⟨List.prefix_refl _, h, fun hs => by scalar_tac⟩

@[step]
theorem push_spec (terms : alloc.vec.Vec Node) (scope : Usize) (ty : Ty) (term : Term)
    (h : Roomy terms) : ir.number.push terms scope ty term ⦃ w => terms.val <+: w.terms.val ∧ Roomy w.terms ∧
      (Small w.terms → ∃ node, w.terms.val[w.place.val]? = some node ∧ node.term = term) ⦄ := by
  unfold ir.number.push
  simp only [ty_clone]
  unfold Roomy at h
  step as ⟨r, hp, hr, hs⟩
  refine ⟨hp, hr, ?_⟩
  intro hsm
  refine ⟨⟨scope, ty, term⟩, ?_, rfl⟩
  simp [hs hsm]

theorem at_prefix {α : Type} {a b : List α} (h : a <+: b) {i : Nat} {x : α}
    (hi : a[i]? = some x) : b[i]? = some x := by
  obtain ⟨c, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
  exact hi


/-! ## Postfix -/

theorem trees_snoc {ts : List ir.tree.Term} {t : ir.tree.Term} {k : Nat}
    (h : Trees (ts ++ [t]) k) : ∃ j, k = j + 1 ∧ Trees ts (j + partCount t.form) := by
  generalize hl : ts ++ [t] = l at h
  cases h with
  | nil => simp at hl
  | term h =>
    obtain ⟨rfl, h2⟩ := List.append_inj' hl rfl
    cases h2
    exact ⟨_, rfl, h⟩

theorem trees_unique {ts : List ir.tree.Term} {j k : Nat} (h : Trees ts j) (h' : Trees ts k) :
    j = k := by
  induction h generalizing k with
  | nil =>
    generalize hl : ([] : List ir.tree.Term) = l at h'
    cases h' with
    | nil => rfl
    | term => simp at hl
  | term _ ih =>
    obtain ⟨m, rfl, hm⟩ := trees_snoc h'
    have := ih hm
    omega

/-- Trees begin with trees. -/
theorem trees_before {ts : List ir.tree.Term} (more : List ir.tree.Term) {k : Nat}
    (h : Trees (ts ++ more) k) : ∃ j, Trees ts j := by
  induction more using List.reverseRecOn generalizing k with
  | nil => exact ⟨k, by simpa using h⟩
  | append_singleton more t ih =>
    rw [← List.append_assoc] at h
    obtain ⟨j, -, hj⟩ := trees_snoc h
    exact ih hj

theorem composes_count {count : Nat} {f : ir.tree.Form} {parts : List Meaning.Term}
    {T : Meaning.Term} (h : Composes count f parts T) : parts.length = partCount f := by
  cases h with
  | primitive h => simp [partCount, h]
  | junction h => simp [partCount, h]
  | choose h => simp [partCount, h, List.length_flatMap, Nat.add_comm, Nat.mul_comm]
  | _ => simp [partCount]

theorem tree_terms_snoc {count : Nat} {ts : List ir.tree.Term} {t : ir.tree.Term}
    {Ts : List Meaning.Term} (h : TreeTerms count (ts ++ [t]) Ts) : ∃ before parts T,
    Ts = before ++ [T] ∧ TreeTerms count ts (before ++ parts) ∧ Composes count t.form parts T := by
  generalize hl : ts ++ [t] = l at h
  cases h with
  | nil => simp at hl
  | term h hc =>
    obtain ⟨rfl, h2⟩ := List.append_inj' hl rfl
    cases h2
    exact ⟨_, _, _, rfl, h, hc⟩

theorem tree_terms_trees {count : Nat} {ts : List ir.tree.Term} {Ts : List Meaning.Term}
    (h : TreeTerms count ts Ts) : Trees ts Ts.length := by
  induction h with
  | nil => exact .nil
  | term _ hc ih =>
    rw [List.length_append] at ih ⊢
    rw [composes_count hc] at ih
    exact .term ih

theorem written_operator_injective {a b : Meaning.Operator}
    (h : writtenOperator a = writtenOperator b) : a = b := by
  cases a <;> cases b <;> simp_all [writtenOperator]

theorem written_veto_injective {a b : Meaning.VetoKind} (h : writtenVeto a = writtenVeto b) :
    a = b := by
  cases a <;> cases b <;> simp_all [writtenVeto]

theorem branches_injective : ∀ {a b : List (Meaning.Term × Meaning.Term)},
    (a.flatMap fun b => [b.1, b.2]) = (b.flatMap fun b => [b.1, b.2]) → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [branches_injective h]

theorem composes_unique {count : Nat} {f : ir.tree.Form} {parts : List Meaning.Term}
    {T T' : Meaning.Term} (h : Composes count f parts T) (h' : Composes count f parts T') :
    T = T' := by
  generalize hf : f = f' at h'
  generalize hp : parts = parts' at h'
  cases h with
  | boolean => cases h' <;> cases hf; rfl
  | number => cases h' <;> cases hf; rfl
  | binder => cases h' <;> cases hf; rfl
  | parameter hl =>
    cases h' <;> cases hf
    · rfl
    · omega
  | result hl =>
    cases h' <;> cases hf
    · omega
    · congr 1; omega
  | primitive _ =>
    cases h' <;> simp only [ir.tree.Form.Primitive.injEq, reduceCtorEq] at hf
    rw [written_operator_injective hf.1, hp]
  | junction _ =>
    cases h' <;> cases hf
    rw [hp]
  | choose _ =>
    cases h' <;> cases hf
    simp only [List.cons.injEq] at hp
    rw [hp.1, branches_injective hp.2]
  | veto =>
    cases h' <;> simp only [ir.tree.Form.Veto.injEq, reduceCtorEq] at hf
    rw [written_veto_injective hf.1, hf.2]
  | isVeto =>
    cases h' <;> cases hf
    simp only [List.cons.injEq, and_true] at hp
    rw [hp]

theorem trees_of_one : TreesUnique := by
  intro count ts Ts Ts' h
  induction h generalizing Ts' with
  | nil =>
    intro h'
    generalize hl : ([] : List ir.tree.Term) = l at h'
    cases h' with
    | nil => rfl
    | term => simp at hl
  | term _ hc ih =>
    intro h'
    obtain ⟨before, parts, T, rfl, h1, h2⟩ := tree_terms_snoc h'
    have he := ih _ h1
    obtain ⟨rfl, rfl⟩ := List.append_inj' he
      ((composes_count hc).trans (composes_count h2).symm)
    rw [composes_unique hc h2]

/-! ## Writing a tree -/

/-- What is pending after these terms, from any terms written before. -/
structure After (count : Nat) (start : alloc.vec.Vec Node) (ts : List ir.tree.Term)
    (w : ir.number.Pending) : Prop where
  before : start.val <+: w.terms.val
  roomy : Roomy w.terms
  height : w.height.val ≤ w.places.val.length
  length : w.places.val.length ≤ ts.length
  trees : Trees ts w.height.val
  written : Small w.terms → ∀ Ts, TreeTerms count ts Ts → ∀ p : Program,
    w.terms.val <+: p.terms.val →
    List.Forall₂ (WrittenTerm p count) (w.places.val.take w.height.val) Ts

@[step]
theorem put_spec (places : alloc.vec.Vec Usize) (height place : Usize)
    (hh : height.val ≤ places.val.length) (hmax : places.val.length < Usize.max) :
    ir.number.put places height place ⦃ r =>
      r.val.take (height.val + 1) = places.val.take height.val ++ [place] ∧
      height.val + 1 ≤ r.val.length ∧ r.val.length ≤ places.val.length + 1 ⦄ := by
  unfold ir.number.put
  dsimp only
  split_ifs with hc
  · have hlt : height.val < places.val.length := by scalar_tac
    step as ⟨x, back, hx, hback⟩
    simp only [hback]
    refine ⟨?_, by simp; omega, by simp⟩
    rw [List.take_add_one]
    simp [hlt, List.take_set_of_le]
  · have he : height.val = places.val.length := by scalar_tac
    step as ⟨r, hr⟩
    rw [hr, he]
    simp

/-- What a term gives on what is pending. -/
def Next (count : Nat) (start : alloc.vec.Vec Node) (ts : List ir.tree.Term) (t : ir.tree.Term) :
    Option ir.number.Pending → Prop
  | some w => After count start (ts ++ [t]) w
  | none => ∀ k, ¬ Trees (ts ++ [t]) k

theorem put_term_spec {count : Nat} {start : alloc.vec.Vec Node} {ts : List ir.tree.Term}
    {w : ir.number.Pending} (h : After count start ts w) (t : ir.tree.Term) (height : Usize)
    (term : Term) (hh : height.val + partCount t.form = w.height.val)
    (hmax : ts.length < Usize.max)
    (hw : ∀ p : Program, ∀ parts T, Composes count t.form parts T →
      List.Forall₂ (WrittenTerm p count)
        ((w.places.val.take w.height.val).drop height.val) parts →
      ∀ (e : Usize) node, p.terms.val[e.val]? = some node → node.term = term →
        WrittenTerm p count e T) :
    ir.number.put_term w height t.ty term ⦃ r => Next count start ts t r ⦄ := by
  have h1 := h.height
  have h2 := h.length
  have h3 := h.roomy
  unfold ir.number.put_term
  step as ⟨n, hp, hr, hn⟩
  step as ⟨places, htake, hle, hlen⟩
  step as ⟨height', hh'⟩
  refine ⟨h.before.trans hp, hr, by simp only; omega, by simp; omega, ?_, ?_⟩
  · simp only [hh']
    exact .term (by rw [hh]; exact h.trees)
  · intro hs Ts hTs p hpre
    obtain ⟨before, parts, T, rfl, hb, hc⟩ := tree_terms_snoc hTs
    have hall := h.written (small_before hp hs) _ hb p (hp.trans hpre)
    obtain ⟨node, hnode, hterm⟩ := hn hs
    have hcount := composes_count hc
    have hlb : before.length = height.val := by
      have := hall.length_eq
      rw [List.length_take, List.length_append] at this
      omega
    have e1 : (before ++ parts).take height.val = before := by rw [← hlb]; exact List.take_left
    have e2 : (before ++ parts).drop height.val = parts := by rw [← hlb]; exact List.drop_left
    have e3 : (w.places.val.take w.height.val).take height.val = w.places.val.take height.val := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hfirst := List.forall₂_take height.val hall
    have hrest := List.forall₂_drop height.val hall
    rw [e1, e3] at hfirst
    rw [e2] at hrest
    simp only [hh', htake]
    exact List.rel_append (R := WrittenTerm p count) hfirst
      (.cons (hw p parts T hc hrest _ node (at_prefix hpre hnode) hterm) .nil)

theorem no_parts {count : Nat} {start : alloc.vec.Vec Node} {ts : List ir.tree.Term}
    {w : ir.number.Pending} (h : After count start ts w) (t : ir.tree.Term)
    (hn : w.height.val < partCount t.form) : Next count start ts t none := by
  intro k hk
  obtain ⟨j, -, hj⟩ := trees_snoc hk
  have := trees_unique h.trees hj
  omega

theorem between_spec (places : Slice Usize) (low high : Usize) (hl : low.val ≤ high.val)
    (hh : high.val ≤ places.val.length) :
    ir.number.between places low high ⦃ r =>
      r.val = (places.val.take high.val).drop low.val ⦄ := by
  unfold ir.number.between ir.number.between_loop
  have hmax := places.property
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => high.val - q.2.val)
    (inv := fun q => low.val ≤ q.2.val ∧ q.2.val ≤ high.val ∧
      q.1.val = (places.val.take q.2.val).drop low.val)
  · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold ir.number.between_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < places.val.length := by scalar_tac
      have hroom : r.val.length < Usize.max := by
        rw [h3, List.length_drop, List.length_take]; omega
      step as ⟨x, hx⟩
      step with pushed_spec r x hroom as ⟨r', hr'⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
      rw [hr', h3, hi', List.take_add_one, List.getElem?_eq_getElem hlt, hx,
        List.drop_append_of_le_length (by rw [List.length_take]; omega)]
      simp
    · simp only [spec_ok]
      have : i.val = high.val := by scalar_tac
      rw [← this]; exact h3
  · refine ⟨Nat.le_refl _, hl, ?_⟩
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val]
    rw [List.drop_of_length_le (by rw [List.length_take]; omega)]

theorem branches_spec (places : Slice Usize) (low count : Usize)
    (h : low.val + 2 * count.val ≤ places.val.length) :
    ir.number.branches places low count ⦃ r => r.val.length = count.val ∧
      ∀ (i : Nat) b, r.val[i]? = some b → places.val[low.val + 2 * i]? = some b.condition ∧
        places.val[low.val + 2 * i + 1]? = some b.body ⦄ := by
  unfold ir.number.branches ir.number.branches_loop
  have hmax := places.property
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Branch × Usize) => count.val - q.2.val)
    (inv := fun q => q.2.val ≤ count.val ∧ q.1.val.length = q.2.val ∧
      ∀ (i : Nat) b, q.1.val[i]? = some b → places.val[low.val + 2 * i]? = some b.condition ∧
        places.val[low.val + 2 * i + 1]? = some b.body)
  · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold ir.number.branches_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < count.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨c, hcv⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨b, hb⟩
      have hroom : r.val.length < Usize.max := by omega
      step with pushed_spec r ⟨c, b⟩ hroom as ⟨r', hr'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, by simp [hr', h2, hi'], ?_, by scalar_tac⟩
      intro j x hx
      rw [hr'] at hx
      rcases Nat.lt_or_ge j i.val with hj | hj
      · rw [List.getElem?_append_left (by omega)] at hx
        exact h3 j x hx
      · rw [List.getElem?_append_right (by omega)] at hx
        have hj' : j - r.val.length = 0 := by
          by_contra hne
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
          simp [hk] at hx
        have : j = i.val := by omega
        subst this
        rw [hj'] at hx
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        have e2 : low.val + 2 * i.val = i2.val := by scalar_tac
        have e5 : low.val + 2 * i.val + 1 = i5.val := by scalar_tac
        rw [e5, e2]
        exact ⟨by rw [hcv]; exact List.getElem?_eq_getElem _,
          by rw [hb]; exact List.getElem?_eq_getElem _⟩
    · simp only [spec_ok]
      have : i.val = count.val := by scalar_tac
      exact ⟨by omega, h3⟩
  · exact ⟨by simp, by simp, by simp⟩

/-- The parts of a choice, one after another. -/
theorem choice_parts {R : Usize → Meaning.Term → Prop} :
    ∀ {bs : List (Meaning.Term × Meaning.Term)} {ps : List Usize},
    List.Forall₂ R ps (bs.flatMap fun b => [b.1, b.2]) →
    ∀ (i : Nat) (x : Meaning.Term × Meaning.Term) (c b : Usize), bs[i]? = some x →
      ps[2 * i]? = some c → ps[2 * i + 1]? = some b → R c x.1 ∧ R b x.2
  | [], _, _, i, x, c, b, hx, _, _ => by simp at hx
  | (_, _) :: bs, _, h, i, x, c, b, hx, hc, hb => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at h
    cases h with
    | cons h1 h =>
      cases h with
      | cons h2 h =>
        cases i with
        | zero =>
          simp at hx hc hb
          subst hx hc hb
          exact ⟨h1, h2⟩
        | succ i =>
          have e : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
          rw [e] at hc hb
          simp only [List.getElem?_cons_succ] at hx hc hb
          exact choice_parts h i x c b hx hc hb

theorem put_next_spec {count : Nat} {start : alloc.vec.Vec Node} {ts : List ir.tree.Term}
    {w : ir.number.Pending} (h : After count start ts w) (t : ir.tree.Term)
    (hmax : ts.length < Usize.max) :
    ir.number.put_next w t ⦃ r => Next count start ts t r ⦄ := by
  have h1 := h.height
  obtain ⟨ty, form⟩ := t
  unfold ir.number.put_next
  simp only
  cases form with
  | Boolean b =>
    unfold ir.number.put_leaf
    exact put_term_spec h ⟨ty, .Boolean b⟩ w.height _ (by simp [partCount]) hmax
      fun p parts T hc _ e node hnode hterm => by
        cases hc; exact .boolean hnode hterm
  | Number q =>
    simp only [rational_clone_eq, bind_ok]
    unfold ir.number.put_leaf
    exact put_term_spec h ⟨ty, .Number q⟩ w.height _ (by simp [partCount]) hmax
      fun p parts T hc _ e node hnode hterm => by
        cases hc; exact .number hnode hterm
  | Read l =>
    unfold ir.number.put_leaf
    exact put_term_spec h ⟨ty, .Read l⟩ w.height _ (by simp [partCount]) hmax
      fun p parts T hc _ e node hnode hterm => by
        cases hc with
        | parameter hl => exact .parameter hnode hterm hl
        | result hl => exact .result hnode hterm hl
  | Binder k =>
    unfold ir.number.put_leaf
    exact put_term_spec h ⟨ty, .Binder k⟩ w.height _ (by simp [partCount]) hmax
      fun p parts T hc _ e node hnode hterm => by
        cases hc; exact .binder hnode hterm
  | Veto kind m =>
    unfold ir.number.put_leaf
    exact put_term_spec h ⟨ty, .Veto kind m⟩ w.height _ (by simp [partCount]) hmax
      fun p parts T hc _ e node hnode hterm => by
        cases hc; exact .veto hnode hterm
  | Primitive op n =>
    unfold ir.number.put_primitive
    simp only
    split_ifs with hc
    · step as ⟨height, hheight⟩
      have hb := between_spec (alloc.vec.Vec.deref w.places) height w.height (by scalar_tac)
        (by rw [deref_val]; exact h1)
      rw [deref_val] at hb
      step with hb as ⟨operands, hops⟩
      refine put_term_spec h ⟨ty, .Primitive op n⟩ height _ (by simp only [partCount]; scalar_tac)
        hmax fun p parts T hcs hall e node hnode hterm => ?_
      rw [← hops] at hall
      cases hcs with
      | primitive hlen =>
        exact .primitive hnode hterm hall.length_eq fun i a x ha hx => by
          obtain ⟨hl', hget⟩ := List.forall₂_iff_get.mp hall
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
          obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hx
          exact hget i hi hi'
    · simp only [spec_ok]
      exact no_parts h _ (by simp only [partCount]; scalar_tac)
  | Junction β n =>
    unfold ir.number.put_junction
    simp only
    split_ifs with hc
    · step as ⟨height, hheight⟩
      have hb := between_spec (alloc.vec.Vec.deref w.places) height w.height (by scalar_tac)
        (by rw [deref_val]; exact h1)
      rw [deref_val] at hb
      step with hb as ⟨operands, hops⟩
      refine put_term_spec h ⟨ty, .Junction β n⟩ height _ (by simp only [partCount]; scalar_tac)
        hmax fun p parts T hcs hall e node hnode hterm => ?_
      rw [← hops] at hall
      cases hcs with
      | junction hlen =>
        exact .junction hnode hterm hall.length_eq fun i a x ha hx => by
          obtain ⟨hl', hget⟩ := List.forall₂_iff_get.mp hall
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
          obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hx
          exact hget i hi hi'
    · simp only [spec_ok]
      exact no_parts h _ (by simp only [partCount]; scalar_tac)
  | Choose n =>
    unfold ir.number.put_choose
    split_ifs with hpos
    · step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      split_ifs with hc
      · step as ⟨i2, hi2⟩
        step as ⟨height, hheight⟩
        step as ⟨d, hd⟩
        step as ⟨i3, hi3⟩
        have hb := branches_spec (alloc.vec.Vec.deref w.places) i3 n
          (by rw [deref_val]; scalar_tac)
        rw [deref_val] at hb
        step with hb as ⟨bs, hlen, hbs⟩
        have hh : height.val + (1 + 2 * n.val) = w.height.val := by scalar_tac
        refine put_term_spec h ⟨ty, .Choose n⟩ height _ (by simpa only [partCount] using hh)
          hmax fun p parts T hcs hall e node hnode hterm => ?_
        cases hcs with
        | @choose _ dT bT hn =>
          have hlt : height.val < (w.places.val.take w.height.val).length := by
            rw [List.length_take]; omega
          rw [List.drop_eq_getElem_cons hlt] at hall
          cases hall with
          | cons hd' hrest =>
            have hd2 : (w.places.val.take w.height.val)[height.val] = d := by
              rw [hd]; simp
            rw [hd2] at hd'
            have hat : ∀ (k : Nat) (u : Usize), k < 2 * n.val →
                w.places.val[i3.val + k]? = some u →
                ((w.places.val.take w.height.val).drop (height.val + 1))[k]? = some u := by
              intro k u hk hu
              rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega)]
              rw [hi3] at hu
              exact hu
            have hboth : ∀ (j : Nat) (b : Branch) (x : Meaning.Term × Meaning.Term),
                bs.val[j]? = some b → bT[j]? = some x →
                WrittenTerm p count b.condition x.1 ∧ WrittenTerm p count b.body x.2 := by
              intro j b x hbj hx
              have hj : j < n.val := by
                have := (List.getElem?_eq_some_iff.mp hx).1; omega
              obtain ⟨h5, h6⟩ := hbs j b hbj
              exact choice_parts hrest j x b.condition b.body hx (hat _ _ (by omega) h5)
                (hat _ _ (by omega) (by rw [← Nat.add_assoc]; exact h6))
            exact .choose hnode hterm hd' (hlen.trans hn)
              (fun j b x hbj hx => (hboth j b x hbj hx).1)
              (fun j b x hbj hx => (hboth j b x hbj hx).2)
      · simp only [spec_ok]
        exact no_parts h _ (by simp only [partCount]; scalar_tac)
    · simp only [spec_ok]
      exact no_parts h _ (by simp only [partCount]; scalar_tac)
  | Probe =>
    unfold ir.number.put_probe
    split_ifs with hpos
    · step as ⟨height, hheight⟩
      step as ⟨a, ha⟩
      have hh : height.val + 1 = w.height.val := by scalar_tac
      refine put_term_spec h ⟨ty, .Probe⟩ height _ (by simpa only [partCount] using hh)
        hmax fun p parts T hcs hall e node hnode hterm => ?_
      cases hcs with
      | isVeto =>
        have hlt : height.val < (w.places.val.take w.height.val).length := by
          rw [List.length_take]; omega
        rw [List.drop_eq_getElem_cons hlt] at hall
        cases hall with
        | cons ha' _ =>
          have ha2 : (w.places.val.take w.height.val)[height.val] = a := by
            rw [ha]; simp
          rw [ha2] at ha'
          exact .isVeto hnode hterm ha'
    · simp only [spec_ok]
      exact no_parts h _ (by simp only [partCount]; scalar_tac)

theorem put_all_spec (count : Nat) (terms : alloc.vec.Vec Node) (scope : Usize)
    (tree : Slice ir.tree.Term) (hr : Roomy terms) : ir.number.put_all terms scope tree ⦃ r => match r with
      | some w => After count terms tree.val w
      | none => ∀ k, ¬ Trees tree.val k ⦄ := by
  unfold ir.number.put_all ir.number.put_all_loop
  have hmax := tree.property
  apply loop.spec_decr_nat
    (measure := fun (q : Option ir.number.Pending × Usize) => tree.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ tree.val.length ∧ match q.1 with
      | some w => After count terms (tree.val.take q.2.val) w
      | none => ∀ k, ¬ Trees tree.val k)
  · rintro ⟨r, i⟩ ⟨hi, h⟩
    simp only at hi h
    unfold ir.number.put_all_loop.body
    dsimp only
    split_ifs with hc
    · have hlt : i.val < tree.val.length := by scalar_tac
      step as ⟨t, ht⟩
      unfold ir.number.then_put
      have htake : tree.val.take (i.val + 1) = tree.val.take i.val ++ [t] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, ht]; simp
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, h, by scalar_tac⟩
      | some w =>
        simp only
        step with put_next_spec h t (by rw [List.length_take]; omega) as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        cases r' with
        | some w' => simp only [hi', htake]; exact hr'
        | none =>
          intro k hk
          rw [← List.take_append_drop (i.val + 1) tree.val] at hk
          obtain ⟨j, hj⟩ := trees_before _ hk
          rw [htake] at hj
          exact hr' j hj
    · simp only [spec_ok]
      have : i.val = tree.val.length := by scalar_tac
      rw [this, List.take_length] at h
      exact h
  · refine ⟨by simp, ?_⟩
    exact ⟨List.prefix_refl _, hr, by simp, by simp, by simpa using Trees.nil,
      fun _ Ts hTs p _ => by
        have := tree_terms_trees hTs
        have hz := trees_unique this (by simpa using Trees.nil)
        rw [List.length_eq_zero_iff.mp hz]
        simp⟩

/-- What writing a tree gives. -/
def Writes (count : Nat) (terms : alloc.vec.Vec Node) (tree : List ir.tree.Term) :
    Option ir.number.Written → Prop
  | some w => Trees tree 1 ∧ terms.val <+: w.terms.val ∧ Roomy w.terms ∧
    (Small w.terms → ∀ T, TreeTerm count tree T → ∀ p : Program,
      w.terms.val <+: p.terms.val → WrittenTerm p count w.place T)
  | none => ¬ Trees tree 1

theorem write_spec (count : Nat) (terms : alloc.vec.Vec Node) (scope : Usize)
    (tree : Slice ir.tree.Term) (hr : Roomy terms) :
    ir.number.write terms scope tree ⦃ r => Writes count terms tree.val r ⦄ := by
  unfold ir.number.write
  step with put_all_spec count terms scope tree hr as ⟨r, h⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact h 1
  | some w =>
    simp only at h ⊢
    unfold ir.number.only
    split_ifs with hone
    · have hh : w.height.val = 1 := by scalar_tac
      have hle := h.height
      step as ⟨place, hplace⟩
      refine ⟨by rw [← hh]; exact h.trees, h.before, h.roomy, fun hs T hT p hpre => ?_⟩
      have hall := h.written hs _ hT p hpre
      have hlt : 0 < (w.places.val.take w.height.val).length := by
        rw [List.length_take]; omega
      obtain ⟨-, hget⟩ := List.forall₂_iff_get.mp hall
      have := hget 0 hlt (by simp)
      simpa [hplace] using this
    · simp only [spec_ok]
      intro hk
      have := trees_unique h.trees hk
      scalar_tac

/-! ## Definitions -/

/-- The default of a parameter is one tree, if there is one. -/
def DefaultWhole (default : Option (alloc.vec.Vec ir.tree.Term)) : Prop :=
  ∀ e, default = some e → Trees e.val 1

/-- What writing the default of a parameter gives. -/
def WritesDefault (count : Nat) (terms : alloc.vec.Vec Node)
    (default : Option (alloc.vec.Vec ir.tree.Term)) : Option ir.number.WrittenDefault → Prop
  | some w => DefaultWhole default ∧ terms.val <+: w.terms.val ∧ Roomy w.terms ∧
    (Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val → ∀ q : Option Meaning.Term,
      (match default, q with
        | none, none => True
        | some e, some t => TreeTerm count e.val t
        | _, _ => False) →
      match w.place, q with
        | none, none => True
        | some e, some t => WrittenTerm p count e t
        | _, _ => False)
  | none => ¬ DefaultWhole default

theorem write_default_spec (count : Nat) (terms : alloc.vec.Vec Node)
    (default : Option (alloc.vec.Vec ir.tree.Term)) (hr : Roomy terms) :
    ir.number.write_default terms default ⦃ r => WritesDefault count terms default r ⦄ := by
  unfold ir.number.write_default
  cases default with
  | none =>
    simp only [spec_ok]
    refine ⟨fun e he => by simp at he, List.prefix_refl _, hr, fun _ p _ q h => ?_⟩
    cases q <;> simp_all
  | some e =>
    simp only
    have hw := write_spec count terms ir.number.SCOPE (alloc.vec.Vec.deref e) hr
    rw [deref_val] at hw
    step with hw as ⟨r, h⟩
    cases r with
    | none =>
      simp only [spec_ok]
      exact fun hd => h (hd e rfl)
    | some w =>
      simp only [spec_ok]
      obtain ⟨ht, hp, hrw, hwr⟩ := h
      refine ⟨fun e' he' => by cases he'; exact ht, hp, hrw, fun hs p hpre q h => ?_⟩
      cases q with
      | none => simp at h
      | some T => exact hwr hs T h p hpre

/-- A list with an element more has this element, or one that it had. -/
theorem snoc_cases {α : Type} {l : List α} {a b : α} {i n : Nat} (hl : l.length = n)
    (h : (l ++ [a])[i]? = some b) : (i < n ∧ l[i]? = some b) ∨ (i = n ∧ b = a) := by
  rcases Nat.lt_or_ge i n with hi | hi
  · rw [List.getElem?_append_left (by omega)] at h
    exact .inl ⟨hi, h⟩
  · rw [List.getElem?_append_right (by omega)] at h
    have h0 : i - l.length = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      simp [hk] at h
    rw [h0] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact .inr ⟨by omega, h.symm⟩

/-- What is written of the predicates of a parameter so far. -/
structure Predicates (count : Nat) (start : alloc.vec.Vec Node) (list : List ir.tree.Predicate)
    (i : Nat) (w : ir.number.WrittenPredicates) : Prop where
  before : start.val <+: w.terms.val
  terms : Roomy w.terms
  length : w.predicates.val.length = i
  whole : ∀ c ∈ list.take i, Trees c.condition.val 1
  written : Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val →
    ∀ (j : Nat) y c, w.predicates.val[j]? = some y → list[j]? = some c →
      y.message = c.message ∧
        ∀ T, TreeTerm count c.condition.val T → WrittenTerm p count y.condition T

/-- What the predicates of a parameter give. -/
def AllPredicates (count : Nat) (start : alloc.vec.Vec Node) (list : List ir.tree.Predicate)
    (i : Nat) : Option ir.number.WrittenPredicates → Prop
  | some w => Predicates count start list i w
  | none => ∃ c ∈ list, ¬ Trees c.condition.val 1

theorem write_predicate_spec (count : Nat) (start : alloc.vec.Vec Node) (scope : Usize)
    (list : List ir.tree.Predicate) (i : Nat) (w : ir.number.WrittenPredicates)
    (c : ir.tree.Predicate) (h : Predicates count start list i w) (hc : list[i]? = some c)
    (hl : list.length ≤ Usize.max) : ir.number.write_predicate w scope c ⦃ r =>
      AllPredicates count start list (i + 1) r ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hc).1
  have hlen := h.length
  unfold ir.number.write_predicate
  have hw := write_spec count w.terms scope (alloc.vec.Vec.deref c.condition) h.terms
  rw [deref_val] at hw
  step with hw as ⟨r, hb⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact ⟨c, List.mem_of_getElem? hc, hb⟩
  | some b =>
    obtain ⟨ht, hp, hr, hw⟩ := hb
    simp only
    step as ⟨ps, hps⟩
    refine ⟨h.before.trans hp, hr, by simp [hps, hlen], ?_, ?_⟩
    · intro y hy
      rw [take_next hc, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h.whole y hy
      · exact ht
    · intro hs p hpp j y c' hy hc'
      rw [hps] at hy
      rcases snoc_cases hlen hy with ⟨_, hy⟩ | ⟨rfl, rfl⟩
      · exact h.written (small_before hp hs) p (hp.trans hpp) j y c' hy hc'
      · rw [hc] at hc'
        cases hc'
        exact ⟨rfl, fun T hT => hw hs T hT p hpp⟩

theorem write_predicates_spec (count : Nat) (terms : alloc.vec.Vec Node) (scope : Usize)
    (list : Slice ir.tree.Predicate) (hr : Roomy terms) :
    ir.number.write_predicates terms scope list ⦃ r =>
      AllPredicates count terms list.val list.val.length r ⦄ := by
  unfold ir.number.write_predicates ir.number.write_predicates_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.number.WrittenPredicates × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllPredicates count terms list.val q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.number.write_predicates_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨c, hcv⟩
      unfold ir.number.then_predicate
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_predicate_spec count terms scope list.val i.val w c hr
          (by simp [hcv, hlt]) list.property as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi']
        exact hr'
    · simp only [spec_ok]
      have : i.val = list.val.length := by scalar_tac
      rw [← this]; exact hr
  · exact ⟨by simp, List.prefix_refl _, hr, by simp, by simp, by simp⟩

/-- The default and the predicates of a parameter are whole. -/
def ParameterWhole (z : ir.tree.Parameter) : Prop :=
  DefaultWhole z.default ∧ ∀ c ∈ z.predicates.val, Trees c.condition.val 1

/-- What writing the default and the predicates of a parameter gives. -/
def WritesRules (count : Nat) (terms : alloc.vec.Vec Node) (z : ir.tree.Parameter) :
    Option ir.number.WrittenRules → Prop
  | some w => ParameterWhole z ∧ terms.val <+: w.terms.val ∧ Roomy w.terms ∧
    (Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val → ∀ q,
      TreeParameter count z q →
      (match w.default, q.default with
        | none, none => True
        | some e, some t => WrittenTerm p count e t
        | _, _ => False) ∧
      List.Forall₂ (fun c r => c.message.val = r.message ∧
        WrittenTerm p count c.condition r.condition) w.predicates.val q.predicates)
  | none => ¬ ParameterWhole z

theorem write_rules_spec (count : Nat) (terms : alloc.vec.Vec Node) (scope : Usize)
    (z : ir.tree.Parameter) (hr : Roomy terms) :
    ir.number.write_rules terms scope z ⦃ r => WritesRules count terms z r ⦄ := by
  unfold ir.number.write_rules
  step with write_default_spec count terms z.default hr as ⟨r, hd⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact fun hw => hd hw.1
  | some d =>
    obtain ⟨hwd, hp1, hr1, hd⟩ := hd
    simp only
    have hps := write_predicates_spec count d.terms scope (alloc.vec.Vec.deref z.predicates) hr1
    rw [deref_val] at hps
    step with hps as ⟨r, hc⟩
    cases r with
    | none =>
      simp only [spec_ok]
      obtain ⟨c, hcm, hct⟩ := hc
      exact fun hw => hct (hw.2 c hcm)
    | some w =>
      have hc : Predicates _ _ _ _ w := hc
      simp only [spec_ok]
      refine ⟨⟨hwd, fun c hcm => hc.whole c (by rw [List.take_length]; exact hcm)⟩,
        hp1.trans hc.before, hc.terms, fun hs p hpp q hq => ⟨?_, ?_⟩⟩
      · exact hd (small_before hc.before hs) p (hc.before.trans hpp) q.default hq.default
      · obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hq.predicates
        refine List.forall₂_iff_get.mpr ⟨hc.length.trans hlen, fun i h1 h2 => ?_⟩
        have hi : i < z.predicates.val.length := by rw [hlen]; exact h2
        obtain ⟨hm, hcond⟩ := hc.written hs p hpp i (w.predicates.val[i]) z.predicates.val[i]
          (by simp) (by simp)
        obtain ⟨hm', hcond'⟩ := hget i hi h2
        exact ⟨by simpa [hm] using hm', hcond _ hcond'⟩

/-- What is written of the parameters of a definition so far. -/
structure Parameters (count : Nat) (list : List ir.tree.Parameter) (x : Nat)
    (w : ir.number.Writing) : Prop where
  terms : Roomy w.terms
  scopes : w.scopes.val.length ≤ ir.number.ROOM.val
  binders : w.«variables».val.length ≤ ir.number.ROOM.val
  outlets : w.outlets.val = []
  length : w.parameters.val.length = x
  whole : ∀ z ∈ list.take x, ParameterWhole z
  written : Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val →
    ∀ (i : Nat) y z q, w.parameters.val[i]? = some y → list[i]? = some z →
      TreeParameter count z q → WrittenParameter p count y q

theorem variables_of_spec (declared : Ty) : ∃ v, ir.number.variables_of declared = ok v := by
  unfold ir.number.variables_of
  have h := pushed_spec (alloc.vec.Vec.new Variable) ⟨declared⟩ (by simp; scalar_tac)
  obtain ⟨v, hv, _⟩ := spec_imp_exists h
  exact ⟨v, by rw [ty_clone, bind_ok]; exact hv⟩

/-- What a parameter gives on those before it. -/
def NextParameter (count : Nat) (list : List ir.tree.Parameter) (x : Nat)
    (terms : alloc.vec.Vec Node) : Option ir.number.Writing → Prop
  | some w => terms.val <+: w.terms.val ∧ Parameters count list (x + 1) w
  | none => ∃ z ∈ list, ¬ ParameterWhole z

theorem write_parameter_spec (count : Nat) (list : List ir.tree.Parameter) (x : Nat)
    (w : ir.number.Writing) (z : ir.tree.Parameter) (h : Parameters count list x w)
    (hz : list[x]? = some z) (hl : list.length ≤ Usize.max) :
    ir.number.write_parameter w z ⦃ r => NextParameter count list x w.terms r ⦄ := by
  have hx : x < list.length := (List.getElem?_eq_some_iff.mp hz).1
  have hlen := h.length
  have hterms := h.terms
  have hscopes := h.scopes
  have hvars := h.binders
  unfold ir.number.write_parameter
  step as ⟨own, hp1, hr1, hw1⟩
  step as ⟨given, hp2, hr2, hw2⟩
  have hd := write_rules_spec count given.terms (alloc.vec.Vec.len w.scopes) z hr2
  step with hd as ⟨r, hd⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact ⟨z, List.mem_of_getElem? hz, hd⟩
  | some d =>
    obtain ⟨hwh, hp3, hr3, hw3⟩ := hd
    simp only [ty_clone]
    step as ⟨scopes, _, hsc, _⟩
    obtain ⟨vs, hvs⟩ := variables_of_spec z.declared
    simp only [hvs]
    step as ⟨vars, _, hvr, _⟩
    step as ⟨ps, hps⟩
    have hpre : w.terms.val <+: d.terms.val := hp1.trans (hp2.trans hp3)
    refine ⟨hpre, hr3, hsc, hvr, h.outlets, by simp [hps, hlen], ?_, ?_⟩
    · intro y hy
      rw [take_next hz, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h.whole y hy
      · exact hwh
    · intro hs p hpp i y z' q hy hz' hq
      rw [hps] at hy
      rcases snoc_cases hlen hy with ⟨_, hy⟩ | ⟨rfl, rfl⟩
      · exact h.written (small_before hpre hs) p (hpre.trans hpp) i y z' q hy hz' hq
      · rw [hz] at hz'
        cases hz'
        obtain ⟨hqd, hqp⟩ := hw3 hs p hpp q hq
        exact ⟨hq.label, hq.declared, hqp, hqd⟩

/-- What the parameters of a definition give. -/
def AllParameters (count : Nat) (list : List ir.tree.Parameter) (x : Nat) :
    Option ir.number.Writing → Prop
  | some w => Parameters count list x w
  | none => ∃ z ∈ list, ¬ ParameterWhole z

theorem write_parameters_spec (count : Nat) (w : ir.number.Writing) (list : Slice ir.tree.Parameter)
    (h : Parameters count list.val 0 w) :
    ir.number.write_parameters w list ⦃ r =>
      AllParameters count list.val list.val.length r ⦄ := by
  unfold ir.number.write_parameters ir.number.write_parameters_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.number.Writing × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllParameters count list.val q.2.val q.1)
  · rintro ⟨r, x⟩ ⟨hx, hr⟩
    simp only at hx hr ⊢
    unfold ir.number.write_parameters_loop.body
    simp only
    split_ifs with hc
    · have hlt : x.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      unfold ir.number.then_parameter
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨x', hx'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_parameter_spec count list.val x.val w z hr (by simp [hz, hlt])
          list.property as ⟨r', hr'⟩
        step as ⟨x', hx'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        cases r' with
        | none => exact hr'
        | some w' => rw [hx']; exact hr'.2
    · simp only [spec_ok]
      have : x.val = list.val.length := by scalar_tac
      rw [← this]; exact hr
  · exact ⟨by simp, h⟩

/-- What is written of the results of a definition so far, after its parameters. -/
structure Outlets (count : Nat) (start : ir.number.Writing) (list : List ir.tree.Outlet) (i : Nat)
    (w : ir.number.Writing) : Prop where
  before : start.terms.val <+: w.terms.val
  terms : Roomy w.terms
  parameters : w.parameters = start.parameters
  length : w.outlets.val.length = i
  whole : ∀ z ∈ list.take i, Trees z.body.val 1
  written : Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val →
    ∀ (j : Nat) y z, w.outlets.val[j]? = some y → list[j]? = some z →
      y.label = z.label ∧ ∀ T, TreeTerm count z.body.val T → WrittenTerm p count y.body T

/-- What the results of a definition give. -/
def AllOutlets (count : Nat) (start : ir.number.Writing) (list : List ir.tree.Outlet) (i : Nat) :
    Option ir.number.Writing → Prop
  | some w => Outlets count start list i w
  | none => ∃ z ∈ list, ¬ Trees z.body.val 1

theorem write_outlet_spec (count : Nat) (start : ir.number.Writing) (list : List ir.tree.Outlet)
    (i : Nat) (w : ir.number.Writing) (z : ir.tree.Outlet) (h : Outlets count start list i w)
    (hz : list[i]? = some z) (hl : list.length ≤ Usize.max) :
    ir.number.write_outlet w z ⦃ r => AllOutlets count start list (i + 1) r ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hz).1
  have hlen := h.length
  unfold ir.number.write_outlet
  have hw := write_spec count w.terms ir.number.SCOPE (alloc.vec.Vec.deref z.body) h.terms
  rw [deref_val] at hw
  step with hw as ⟨r, hb⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact ⟨z, List.mem_of_getElem? hz, hb⟩
  | some b =>
    obtain ⟨ht, hp, hr, hw⟩ := hb
    simp only [ty_clone]
    step as ⟨os, hos⟩
    refine ⟨h.before.trans hp, hr, h.parameters, by simp [hos, hlen], ?_, ?_⟩
    · intro y hy
      rw [take_next hz, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h.whole y hy
      · exact ht
    · intro hs p hpp j y z' hy hz'
      rw [hos] at hy
      rcases snoc_cases hlen hy with ⟨_, hy⟩ | ⟨rfl, rfl⟩
      · exact h.written (small_before hp hs) p (hp.trans hpp) j y z' hy hz'
      · rw [hz] at hz'
        cases hz'
        exact ⟨rfl, fun T hT => hw hs T hT p hpp⟩

theorem write_outlets_spec (count : Nat) (start : ir.number.Writing)
    (list : Slice ir.tree.Outlet) (h : Outlets count start list.val 0 start) :
    ir.number.write_outlets (some start) list ⦃ r =>
      AllOutlets count start list.val list.val.length r ⦄ := by
  unfold ir.number.write_outlets ir.number.write_outlets_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.number.Writing × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllOutlets count start list.val q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.number.write_outlets_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      unfold ir.number.then_outlet
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_outlet_spec count start list.val i.val w z hr (by simp [hz, hlt])
          list.property as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        cases r' with
        | none => exact hr'
        | some w' => rw [hi']; exact hr'
    · simp only [spec_ok]
      have : i.val = list.val.length := by scalar_tac
      rw [← this]; exact hr
  · exact ⟨by simp, h⟩

/-- After a definition is refused, nothing more is written. -/
theorem write_outlets_none (list : Slice ir.tree.Outlet) :
    ir.number.write_outlets none list ⦃ r => r = none ⦄ := by
  unfold ir.number.write_outlets ir.number.write_outlets_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.number.Writing × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ q.1 = none)
  · rintro ⟨r, i⟩ ⟨hi, rfl⟩
    simp only at hi ⊢
    unfold ir.number.write_outlets_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      unfold ir.number.then_outlet
      simp only [bind_ok]
      step as ⟨i', hi'⟩
      exact ⟨by scalar_tac, by scalar_tac⟩
    · simp only [spec_ok]
  · exact ⟨by simp, rfl⟩

/-- What `number` gives. -/
def Numbered (t : ir.tree.Definition) : Option Program → Prop
  | some p => Whole t ∧ ∀ D, TreeDefinition t D →
    p.terms.val.length ≤ planning.sizes.SIZE.val →
    ∃ d, p.definitions.val[p.root.val]? = some d ∧ WrittenDefinition p d D
  | none => ¬ Whole t

theorem number_spec (t : ir.tree.Definition) : ir.number.number t ⦃ r => Numbered t r ⦄ := by
  unfold ir.number.number
  have hscopes : ir.number.first_scopes ⦃ v => v.val.length = 3 ⦄ := by
    unfold ir.number.first_scopes
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    simp [hc, hb, ha]
  have hvars : ir.number.first_variables ⦃ v => v.val.length = 3 ⦄ := by
    unfold ir.number.first_variables
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    simp [hc, hb, ha]
  step with hscopes as ⟨scopes, hsc⟩
  step with hvars as ⟨vars, hvr⟩
  have hps := write_parameters_spec t.parameters.val.length
    ⟨alloc.vec.Vec.new Node, scopes, vars, alloc.vec.Vec.new Parameter, alloc.vec.Vec.new Outlet⟩
    (alloc.vec.Vec.deref t.parameters)
    { terms := by simp [Roomy]
      scopes := by simp [ir.number.ROOM, hsc]
      binders := by simp [ir.number.ROOM, hvr]
      outlets := by simp
      length := by simp
      whole := by simp
      written := by simp }
  rw [deref_val] at hps
  step with hps as ⟨r, hw⟩
  cases r with
  | none =>
    obtain ⟨z, hz, hd⟩ := hw
    step with write_outlets_none (alloc.vec.Vec.deref t.outlets) as ⟨r, hr⟩
    subst hr
    simp only [spec_ok]
    exact fun hwhole => hd ⟨fun e he => hwhole.defaults z hz e he, hwhole.predicates z hz⟩
  | some w =>
    have hw : Parameters _ _ _ w := hw
    have hos := write_outlets_spec t.parameters.val.length w (alloc.vec.Vec.deref t.outlets)
      ⟨List.prefix_refl _, hw.terms, rfl, by simp [hw.outlets], by simp, by simp [hw.outlets]⟩
    rw [deref_val] at hos
    step with hos as ⟨r, hw'⟩
    cases r with
    | none =>
      simp only [spec_ok]
      obtain ⟨z, hz, hb⟩ := hw'
      exact fun hwhole => hb (hwhole.bodies z hz)
    | some w' =>
      have hw' : Outlets _ _ _ _ w' := hw'
      simp only
      unfold ir.number.written
      step as ⟨ds, hds⟩
      have hl : w'.parameters.val.length = t.parameters.val.length := by
        rw [hw'.parameters, hw.length]
      refine ⟨⟨fun z hz => (hw.whole z (by rw [List.take_length]; exact hz)).1,
        fun z hz => (hw.whole z (by rw [List.take_length]; exact hz)).2,
        fun z hz => hw'.whole z (by rw [List.take_length]; exact hz)⟩, fun D hD hs => ?_⟩
      refine ⟨_, by simp [hds]; rfl, ?_, ?_⟩
      · simp only [hl]
        obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hD.parameters
        refine List.forall₂_iff_get.mpr ⟨hl.trans hlen, fun i h1 h2 => ?_⟩
        have hi : i < t.parameters.val.length := by omega
        refine hw.written (small_before hw'.before hs) _ hw'.before i _ t.parameters.val[i] _ ?_ ?_
          (hall i hi h2)
        · rw [← hw'.parameters]; simp
        · simp
      · simp only [hl]
        obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hD.results
        have hlo : w'.outlets.val.length = t.outlets.val.length := hw'.length
        refine List.forall₂_iff_get.mpr ⟨hlo.trans hlen, fun i h1 h2 => ?_⟩
        have hi : i < t.outlets.val.length := by omega
        obtain ⟨hlabel, hbody⟩ := hw'.written hs
          ⟨ds, alloc.vec.Vec.new Family, alloc.vec.Vec.new Implicit, w'.scopes, w'.«variables»,
            w'.terms, 0#usize, alloc.vec.Vec.new Usize⟩ (List.prefix_refl _) i (w'.outlets.val[i])
          t.outlets.val[i] (by simp) (by simp)
        obtain ⟨hl', ht'⟩ := hall i hi h2
        exact ⟨by simpa [hlabel] using hl', hbody _ ht'⟩

theorem meaning_whole : MeaningWhole := fun t D h => by
  refine ⟨fun z hz e he => ?_, fun z hz c hc => ?_, fun z hz => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp h.parameters
    have hd := (hall i hi (by omega)).default
    simp only [List.get_eq_getElem, he] at hd
    split at hd
    · simp_all
    · next e' T h1 _ =>
      cases h1
      exact tree_terms_trees hd
    · exact hd.elim
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp h.parameters
    obtain ⟨hlen', hall'⟩ := List.forall₂_iff_get.mp (hall i hi (by omega)).predicates
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    exact tree_terms_trees (hall' j hj (by rw [← hlen']; exact hj)).2
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp h.results
    exact tree_terms_trees (hall i hi (by omega)).2

theorem number_answers : NumberAnswers := fun t => by
  obtain ⟨r, hr, h⟩ := spec_imp_exists (number_spec t)
  cases r with
  | some p => exact .inl ⟨h.1, p, hr⟩
  | none => exact .inr ⟨h, hr⟩

theorem number_writes : NumberWrites := fun t p D hp hD hs => by
  obtain ⟨r, hr, h⟩ := spec_imp_exists (number_spec t)
  rw [hp] at hr
  obtain rfl : some p = r := by simpa using hr
  exact h.2 D hD hs

theorem tree_means : TreeMeans := by
  intro t p rk limits plan request answer d D σ κ ht h hi ha hD hd hσ hκ
  obtain ⟨-, -, hp, -, -⟩ := plan_accepts h
  have hsized : p.terms.val.length ≤ planning.sizes.SIZE.val := by
    simpa [planning.sizes.SIZE] using hp.size.terms
  obtain ⟨d', hd', hw⟩ := number_writes t p D ht hD hsized
  rw [hd] at hd'
  cases hd'
  exact eval_means p rk limits plan request answer d D σ κ h hi ha hd hw hσ hκ

end Lemma.Proofs
