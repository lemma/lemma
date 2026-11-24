import Proofs.Analyses
import Proofs.Laws
import Proofs.Loops
import Proofs.Written
import Specification.Trees

/-! What `number` writes a tree down as (`core/src/ir/number.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open ir.program Specification

variable {B : List ir.tree.Body} {n : Nat}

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
    (h : Trees n (ts ++ [t]) k) :
    ∃ j, k = j + 1 ∧ Trees n ts (j + partCount t.form) ∧ Refers n t.form := by
  generalize hl : ts ++ [t] = l at h
  cases h with
  | nil => simp at hl
  | term hf h =>
    obtain ⟨rfl, h2⟩ := List.append_inj' hl rfl
    cases h2
    exact ⟨_, rfl, h, hf⟩

theorem trees_unique {ts : List ir.tree.Term} {j k : Nat} (h : Trees n ts j) (h' : Trees n ts k) :
    j = k := by
  induction h generalizing k with
  | nil =>
    generalize hl : ([] : List ir.tree.Term) = l at h'
    cases h' with
    | nil => rfl
    | term => simp at hl
  | term _ _ ih =>
    obtain ⟨m, rfl, hm, -⟩ := trees_snoc h'
    have := ih hm
    omega

/-- Trees begin with trees. -/
theorem trees_before {ts : List ir.tree.Term} (more : List ir.tree.Term) {k : Nat}
    (h : Trees n (ts ++ more) k) : ∃ j, Trees n ts j := by
  induction more using List.reverseRecOn generalizing k with
  | nil => exact ⟨k, by simpa using h⟩
  | append_singleton more t ih =>
    rw [← List.append_assoc] at h
    obtain ⟨j, -, hj, -⟩ := trees_snoc h
    exact ih hj

theorem composes_count {count : Nat} {f : ir.tree.Form} {parts : List Meaning.Term}
    {T : Meaning.Term} (h : Composes B count f parts T) : parts.length = partCount f := by
  cases h with
  | primitive h => simp [partCount, h]
  | junction h => simp [partCount, h]
  | list h => simp [partCount, h]
  | apply h h' =>
    have h1 := congrArg List.length h
    have h2 := congrArg List.length h'
    simp only [List.length_map] at h1 h2
    simp [partCount, h1, h2]
  | choose h => simp [partCount, h, List.length_flatMap, Nat.add_comm, Nat.mul_comm]
  | _ => simp [partCount]

theorem tree_terms_snoc {count : Nat} {ts : List ir.tree.Term} {t : ir.tree.Term}
    {Ts : List Meaning.Term} (h : TreeTerms B count (ts ++ [t]) Ts) : ∃ before parts T,
    Ts = before ++ [T] ∧ TreeTerms B count ts (before ++ parts) ∧
    Composes B count t.form parts T := by
  generalize hl : ts ++ [t] = l at h
  cases h with
  | nil => simp at hl
  | term h hc =>
    obtain ⟨rfl, h2⟩ := List.append_inj' hl rfl
    cases h2
    exact ⟨_, _, _, rfl, h, hc⟩

theorem composes_refers {count : Nat} {f : ir.tree.Form} {parts : List Meaning.Term}
    {T : Meaning.Term} (h : Composes B count f parts T) : Refers B.length f := by
  cases h with
  | each hb => exact (List.getElem?_eq_some_iff.mp hb).1
  | _ => trivial

theorem tree_terms_trees {count : Nat} {ts : List ir.tree.Term} {Ts : List Meaning.Term}
    (h : TreeTerms B count ts Ts) : Trees B.length ts Ts.length := by
  induction h using TreeTerms.rec (motive_1 := fun _ _ _ _ => True) with
  | nil => exact .nil
  | term _ hc ih _ =>
    rw [List.length_append] at ih ⊢
    rw [composes_count hc] at ih
    exact .term (composes_refers hc) ih
  | _ => trivial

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

theorem pairs_injective : ∀ {xs ys : List (Nat × Meaning.Term)},
    xs.map (·.1) = ys.map (·.1) → xs.map (·.2) = ys.map (·.2) → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (_, _) :: _, (_, _) :: _, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    rw [pairs_injective h1 h2]

theorem written_amount_injective {a b : Meaning.Amount} (h : writtenAmount a = writtenAmount b) :
    a = b := by
  cases a <;> cases b <;> simp_all [writtenAmount]

theorem tree_list_unique {op : ir.tree.ListOperator} {a b : Meaning.ListOperator}
    (h : TreeList op a) (h' : TreeList op b) : a = b := by
  generalize hop : op = op' at h'
  cases h with
  | sum =>
    cases h' <;> simp only [ir.tree.ListOperator.Sum.injEq, reduceCtorEq] at hop
    rw [written_amount_injective hop]
  | product =>
    cases h' <;> simp only [ir.tree.ListOperator.Product.injEq, reduceCtorEq] at hop
    rw [written_amount_injective hop]
  | _ => cases h' <;> cases hop; rfl

theorem composes_unique {count : Nat} {f : ir.tree.Form} {parts : List Meaning.Term}
    {T T' : Meaning.Term} (h : Composes B count f parts T) (h' : Composes B count f parts T')
    (hb : ∀ op op' (b : Usize) body e T0, f = .Each op b → T = .each op' e T0 →
      B[b.val]? = some body → ∀ T1, TreeTerms B count body.terms.val [T1] → T0 = T1) : T = T' := by
  generalize hf : f = f' at h'
  generalize hp : parts = parts' at h'
  cases h with
  | boolean => cases h' <;> cases hf; rfl
  | number => cases h' <;> cases hf; rfl
  | ratio => cases h' <;> cases hf; rfl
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
  | list _ =>
    cases h' <;> cases hf
    rw [hp]
  | end' =>
    cases h' <;> cases hf
    simp only [List.cons.injEq, and_true] at hp
    rw [hp]
  | each hbody hop hT =>
    cases h' with
    | each hbody' hop' hT' =>
      cases hf
      simp only [List.cons.injEq, and_true] at hp
      rw [hbody] at hbody'
      obtain rfl := Option.some.inj hbody'
      rw [hp, tree_list_unique hop hop', hb _ _ _ _ _ _ rfl rfl hbody _ hT']
    | _ => cases hf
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
  | self => cases h' <;> cases hf; rfl
  | project =>
    cases h' <;> cases hf
    simp only [List.cons.injEq, and_true] at hp
    rw [hp]
  | implicit => cases h' <;> cases hf; rfl
  | apply hps hgs =>
    cases h' <;> cases hf
    rename_i hps' hgs'
    have h1 := hps.symm.trans hps'
    have hl := congrArg List.length h1
    simp only [List.length_map] at hl
    obtain ⟨h3, h4⟩ := List.append_inj hp (by simpa using hl)
    rw [pairs_injective h1 h3, pairs_injective (hgs.symm.trans hgs') h4]

theorem trees_of_one : TreesUnique := by
  intro B count ts Ts Ts' h
  induction h using TreeTerms.rec (motive_1 := fun f _ T _ => ∀ op op' (b : Usize) body e T0,
    f = .Each op b → T = .each op' e T0 → B[b.val]? = some body →
    ∀ T1, TreeTerms B count body.terms.val [T1] → T0 = T1) generalizing Ts' with
  | nil =>
    intro h'
    generalize hl : ([] : List ir.tree.Term) = l at h'
    cases h' with
    | nil => rfl
    | term => simp at hl
  | term _ hc ih ihc =>
    intro h'
    obtain ⟨before, parts, T, rfl, h1, h2⟩ := tree_terms_snoc h'
    have he := ih _ h1
    obtain ⟨rfl, rfl⟩ := List.append_inj' he
      ((composes_count hc).trans (composes_count h2).symm)
    rw [composes_unique hc h2 ihc]
  | each hbody _ _ ih =>
    rename_i op op' b body e T0 hf hT hb T1 h1
    cases hf
    cases hT
    rw [hbody] at hb
    obtain rfl := Option.some.inj hb
    have := ih _ h1
    simpa using this
  | _ => rename_i hf _ _ _ _; cases hf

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

/-! ## Writing a tree -/

/-- What terms are written in: the bodies that their definition lists, where those are that are
written, and how many parameters it has. -/
structure Context where
  bodies : List ir.tree.Body
  placed : List ir.number.Placed
  count : Nat

/-- The bodies that are written are, among the terms. -/
structure BodiesOk (K : Context) (terms : alloc.vec.Vec Node) : Prop where
  le : K.placed.length ≤ K.bodies.length
  written : Small terms → ∀ (b : Nat) pl body, K.placed[b]? = some pl →
    K.bodies[b]? = some body → ∀ T, TreeTerm K.bodies K.count body.terms.val T → ∀ p : Program,
    terms.val <+: p.terms.val → WrittenTerm p K.count pl.place T

theorem BodiesOk.later {K : Context} {terms terms' : alloc.vec.Vec Node} (h : BodiesOk K terms)
    (hp : terms.val <+: terms'.val) : BodiesOk K terms' :=
  ⟨h.le, fun hs b pl body hb hbody T hT p hpre =>
    h.written (small_before hp hs) b pl body hb hbody T hT p (hp.trans hpre)⟩

/-- What is pending after these terms, from any terms written before. -/
structure After (K : Context) (start : alloc.vec.Vec Node) (ts : List ir.tree.Term)
    (w : ir.number.Pending) : Prop where
  before : start.val <+: w.terms.val
  roomy : Roomy w.terms
  bodies : BodiesOk K w.terms
  height : w.height.val ≤ w.places.val.length
  length : w.places.val.length ≤ ts.length
  trees : Trees K.placed.length ts w.height.val
  written : Small w.terms → ∀ Ts, TreeTerms K.bodies K.count ts Ts → ∀ p : Program,
    w.terms.val <+: p.terms.val →
    List.Forall₂ (WrittenTerm p K.count) (w.places.val.take w.height.val) Ts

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
def Next (K : Context) (start : alloc.vec.Vec Node) (ts : List ir.tree.Term) (t : ir.tree.Term) :
    Option ir.number.Pending → Prop
  | some w => After K start (ts ++ [t]) w
  | none => ∀ k, ¬ Trees K.placed.length (ts ++ [t]) k

theorem put_term_spec {K : Context} {start : alloc.vec.Vec Node} {ts : List ir.tree.Term}
    {w : ir.number.Pending} (h : After K start ts w) (t : ir.tree.Term) (height : Usize)
    (term : Term) (hh : height.val + partCount t.form = w.height.val)
    (href : Refers K.placed.length t.form)
    (hmax : ts.length < Usize.max)
    (hw : ∀ p : Program, Small w.terms → w.terms.val <+: p.terms.val → ∀ parts T, Composes K.bodies K.count t.form parts T →
      List.Forall₂ (WrittenTerm p K.count)
        ((w.places.val.take w.height.val).drop height.val) parts →
      ∀ (e : Usize) node, p.terms.val[e.val]? = some node → node.term = term →
        WrittenTerm p K.count e T) :
    ir.number.put_term w height t.ty term ⦃ r => Next K start ts t r ⦄ := by
  have h1 := h.height
  have h2 := h.length
  have h3 := h.roomy
  unfold ir.number.put_term
  step as ⟨n, hp, hr, hn⟩
  step as ⟨places, htake, hle, hlen⟩
  step as ⟨height', hh'⟩
  refine ⟨h.before.trans hp, hr, h.bodies.later hp, by simp only; omega, by simp; omega, ?_, ?_⟩
  · simp only [hh']
    exact .term href (by rw [hh]; exact h.trees)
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
    exact List.rel_append (R := WrittenTerm p K.count) hfirst
      (.cons (hw p (small_before hp hs) (hp.trans hpre) parts T hc hrest _ node (at_prefix hpre hnode) hterm) .nil)

theorem no_parts {K : Context} {start : alloc.vec.Vec Node} {ts : List ir.tree.Term}
    {w : ir.number.Pending} (h : After K start ts w) (t : ir.tree.Term)
    (hn : w.height.val < partCount t.form) : Next K start ts t none := by
  intro k hk
  obtain ⟨j, -, hj, -⟩ := trees_snoc hk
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

theorem arguments_spec (places : Slice Usize) (low : Usize) (parameters : Slice Usize)
    (h : low.val + parameters.val.length ≤ places.val.length) :
    ir.number.arguments places low parameters ⦃ r => r.val.length = parameters.val.length ∧
      ∀ (i : Nat) b, r.val[i]? = some b → b.literal = false ∧
        parameters.val[i]? = some b.parameter ∧ places.val[low.val + i]? = some b.term ⦄ := by
  unfold ir.number.arguments ir.number.arguments_loop
  have hmax := places.property
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Argument × Usize) => parameters.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ parameters.val.length ∧ q.1.val.length = q.2.val ∧
      ∀ (i : Nat) b, q.1.val[i]? = some b → b.literal = false ∧
        parameters.val[i]? = some b.parameter ∧ places.val[low.val + i]? = some b.term)
  · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold ir.number.arguments_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < parameters.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨i3, hi3⟩
      step as ⟨e, he⟩
      have hroom : r.val.length < Usize.max := by omega
      step with pushed_spec r ⟨x, e, false⟩ hroom as ⟨r', hr'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, by simp [hr', h2, hi'], ?_, by scalar_tac⟩
      intro j b hb
      rw [hr'] at hb
      rcases snoc_cases h2 hb with ⟨_, hb⟩ | ⟨rfl, rfl⟩
      · exact h3 j b hb
      · refine ⟨rfl, by rw [hx]; exact List.getElem?_eq_getElem _, ?_⟩
        rw [← hi3, he]
        exact List.getElem?_eq_getElem _
    · simp only [spec_ok]
      have : i.val = parameters.val.length := by scalar_tac
      exact ⟨by omega, h3⟩
  · exact ⟨by simp, by simp, by simp⟩

theorem providers_spec (places : Slice Usize) (low : Usize) (implicits : Slice Usize)
    (h : low.val + implicits.val.length ≤ places.val.length) :
    ir.number.providers places low implicits ⦃ r => r.val.length = implicits.val.length ∧
      ∀ (i : Nat) b, r.val[i]? = some b → implicits.val[i]? = some b.implicit ∧
        places.val[low.val + i]? = some b.term ⦄ := by
  unfold ir.number.providers ir.number.providers_loop
  have hmax := places.property
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Provider × Usize) => implicits.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ implicits.val.length ∧ q.1.val.length = q.2.val ∧
      ∀ (i : Nat) b, q.1.val[i]? = some b → implicits.val[i]? = some b.implicit ∧
        places.val[low.val + i]? = some b.term)
  · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold ir.number.providers_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < implicits.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨i3, hi3⟩
      step as ⟨e, he⟩
      have hroom : r.val.length < Usize.max := by omega
      step with pushed_spec r ⟨x, e⟩ hroom as ⟨r', hr'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, by simp [hr', h2, hi'], ?_, by scalar_tac⟩
      intro j b hb
      rw [hr'] at hb
      rcases snoc_cases h2 hb with ⟨_, hb⟩ | ⟨rfl, rfl⟩
      · exact h3 j b hb
      · refine ⟨by rw [hx]; exact List.getElem?_eq_getElem _, ?_⟩
        rw [← hi3, he]
        exact List.getElem?_eq_getElem _
    · simp only [spec_ok]
      have : i.val = implicits.val.length := by scalar_tac
      exact ⟨by omega, h3⟩
  · exact ⟨by simp, by simp, by simp⟩

theorem apply_height_spec (height : Usize) (application : ir.tree.Application) :
    ir.number.apply_height height application ⦃ r => match r with
      | some low => low.val + partCount (.Apply application) = height.val
      | none => height.val < partCount (.Apply application) ⦄ := by
  unfold ir.number.apply_height
  simp only [partCount]
  split_ifs with h1
  · step as ⟨i3, hi3⟩
    split_ifs with h2
    · step as ⟨i5, hi5⟩
      step as ⟨i7, hi7⟩
      scalar_tac
    · simp only [spec_ok]
      scalar_tac
  · simp only [spec_ok]
    scalar_tac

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

theorem write_found_spec (terms : alloc.vec.Vec Node) (operator : ir.tree.ListOperator) (ty : Ty)
    (body : ir.number.Placed) (hr : Roomy terms) :
    ir.number.write_found terms operator ty body ⦃ w =>
      terms.val <+: w.terms.val ∧ Roomy w.terms ⦄ := by
  unfold ir.number.write_found
  cases operator with
  | Find =>
    simp only
    step with push_spec terms body.scope ty (.Binder body.element) hr as ⟨w, hp, hrw, _⟩
    exact ⟨hp, hrw⟩
  | _ =>
    simp only [spec_ok]
    exact ⟨List.prefix_refl _, hr⟩

theorem plain_spec (operator : ir.tree.ListOperator) (found : Usize) :
    ir.number.plain operator found ⦃ lo => ∀ op, TreeList operator op → WrittenList lo op ⦄ := by
  unfold ir.number.plain
  cases operator <;> simp only [spec_ok] <;> intro op h
  · cases h; exact .map
  · cases h; exact .filter
  · cases h; exact .sort
  · cases h; exact .find
  · cases h; exact .junction
  · cases h; exact .sum
  · cases h; exact .product

theorem put_next_spec {K : Context} {start : alloc.vec.Vec Node} {ts : List ir.tree.Term}
    {w : ir.number.Pending} (h : After K start ts w) (placed : Slice ir.number.Placed)
    (hplaced : placed.val = K.placed) (t : ir.tree.Term) (hmax : ts.length < Usize.max) :
    ir.number.put_next w placed t ⦃ r => Next K start ts t r ⦄ := by
  have h1 := h.height
  obtain ⟨ty, form⟩ := t
  unfold ir.number.put_next
  simp only
  cases form with
  | Boolean b =>
    unfold ir.number.put_leaf
    exact put_term_spec h ⟨ty, .Boolean b⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .boolean hnode hterm
  | Number q =>
    simp only [rational_clone_eq, bind_ok]
    unfold ir.number.put_leaf
    exact put_term_spec h ⟨ty, .Number q⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .number hnode hterm
  | Ratio q =>
    simp only [rational_clone_eq, bind_ok]
    unfold ir.number.put_leaf
    exact put_term_spec h ⟨ty, .Ratio q⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .ratio hnode hterm
  | Read l =>
    unfold ir.number.put_leaf
    exact put_term_spec h ⟨ty, .Read l⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc with
        | parameter hl => exact .parameter hnode hterm hl
        | result hl => exact .result hnode hterm hl
  | Binder k =>
    unfold ir.number.put_leaf
    exact put_term_spec h ⟨ty, .Binder k⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .binder hnode hterm
  | Veto kind m =>
    unfold ir.number.put_leaf
    exact put_term_spec h ⟨ty, .Veto kind m⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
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
        trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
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
        trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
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
          trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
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
                WrittenTerm p K.count b.condition x.1 ∧ WrittenTerm p K.count b.body x.2 := by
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
        trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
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

  | Own =>
    unfold ir.number.put_leaf
    exact put_term_spec h ⟨ty, .Own⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .self hnode hterm
  | Project label ds =>
    unfold ir.number.put_project
    split_ifs with hpos
    · step as ⟨height, hheight⟩
      step as ⟨a, ha⟩
      have hb := between_spec (alloc.vec.Vec.deref ds) 0#usize
        (Slice.len (alloc.vec.Vec.deref ds)) (by simp) (by simp)
      step with hb as ⟨ds', _⟩
      have hh : height.val + 1 = w.height.val := by scalar_tac
      refine put_term_spec h ⟨ty, .Project label ds⟩ height _ (by simpa only [partCount] using hh)
        trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
      cases hcs with
      | project =>
        have hlt : height.val < (w.places.val.take w.height.val).length := by
          rw [List.length_take]; omega
        rw [List.drop_eq_getElem_cons hlt] at hall
        cases hall with
        | cons ha' _ =>
          have ha2 : (w.places.val.take w.height.val)[height.val] = a := by
            rw [ha]; simp
          rw [ha2] at ha'
          exact .project hnode hterm ha'
    · simp only [spec_ok]
      exact no_parts h _ (by simp only [partCount]; scalar_tac)
  | Implicit g =>
    unfold ir.number.put_leaf
    exact put_term_spec h ⟨ty, .Implicit g⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .implicit hnode hterm
  | Apply application =>
    unfold ir.number.put_apply
    simp only
    step with apply_height_spec w.height application as ⟨r, hr⟩
    cases r with
    | none =>
      simp only [spec_ok]
      exact no_parts h _ hr
    | some height =>
      obtain ⟨f, n, ps, gs⟩ := application
      simp only at hr ⊢
      have hh : height.val + (ps.val.length + gs.val.length) = w.height.val := hr
      step as ⟨middle, hmid⟩
      have hb := arguments_spec (alloc.vec.Vec.deref w.places) height (alloc.vec.Vec.deref ps)
        (by rw [deref_val, deref_val]; omega)
      rw [deref_val, deref_val] at hb
      step with hb as ⟨args', hlen, hargs⟩
      have hb := providers_spec (alloc.vec.Vec.deref w.places) middle (alloc.vec.Vec.deref gs)
        (by rw [deref_val, deref_val]; scalar_tac)
      rw [deref_val, deref_val] at hb
      step with hb as ⟨provs', hlen', hprovs⟩
      refine put_term_spec h ⟨ty, .Apply ⟨f, n, ps, gs⟩⟩ height _
        (by simpa only [partCount] using hh) trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
      cases hcs with
      | @apply _ _ _ _ args providers hps hgs =>
        have hpl : ps.val.length = args.length := by
          have := congrArg List.length hps
          simpa using this
        have hgl : gs.val.length = providers.length := by
          have := congrArg List.length hgs
          simpa using this
        have hmv : middle.val = height.val + ps.val.length := by scalar_tac
        obtain ⟨hl2, hget⟩ := List.forall₂_iff_get.mp hall
        have hat : ∀ (i : Nat) (u : Usize) (T : Meaning.Term),
            i < args.length + providers.length → w.places.val[height.val + i]? = some u →
            (args.map (·.2) ++ providers.map (·.2))[i]? = some T → WrittenTerm p K.count u T := by
          intro i u T hi hu hT
          have h1 : ((w.places.val.take w.height.val).drop height.val)[i]? = some u := by
            rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega)]
            exact hu
          obtain ⟨hi1, he1⟩ := List.getElem?_eq_some_iff.mp h1
          obtain ⟨hi2, he2⟩ := List.getElem?_eq_some_iff.mp hT
          have := hget i hi1 hi2
          simp only [List.get_eq_getElem, he1, he2] at this
          exact this
        have hfirst : ∀ (i : Nat) (b : Argument) (x : Nat × Meaning.Term),
            args'.val[i]? = some b → args[i]? = some x →
            (b.literal = false ∧ b.parameter.val = x.1) ∧ WrittenTerm p K.count b.term x.2 := by
          intro i b x hbi hx
          obtain ⟨hl, hp, hpl'⟩ := hargs i b hbi
          have hi : i < args.length := (List.getElem?_eq_some_iff.mp hx).1
          refine ⟨⟨hl, ?_⟩, hat i _ _ (by omega) hpl' ?_⟩
          · have h1 : (ps.val.map (·.val))[i]? = some b.parameter.val := by
              rw [List.getElem?_map, hp]; rfl
            rw [hps, List.getElem?_map, hx] at h1
            simpa using h1.symm
          · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, hx]
            rfl
        have hsecond : ∀ (i : Nat) (b : Provider) (x : Nat × Meaning.Term),
            provs'.val[i]? = some b → providers[i]? = some x →
            b.implicit.val = x.1 ∧ WrittenTerm p K.count b.term x.2 := by
          intro i b x hbi hx
          obtain ⟨hp, hpl'⟩ := hprovs i b hbi
          have hi : i < providers.length := (List.getElem?_eq_some_iff.mp hx).1
          refine ⟨?_, hat (args.length + i) _ _ (by omega) ?_ ?_⟩
          · have h1 : (gs.val.map (·.val))[i]? = some b.implicit.val := by
              rw [List.getElem?_map, hp]; rfl
            rw [hgs, List.getElem?_map, hx] at h1
            simpa using h1.symm
          · rw [← hpl, ← Nat.add_assoc, ← hmv]
            exact hpl'
          · rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
              List.getElem?_map, hx]
            rfl
        exact .apply (a := ⟨f, n, args', provs'⟩) hnode hterm (hlen.trans hpl)
          (fun i b x hb hx => (hfirst i b x hb hx).1) (fun i b x hb hx => (hfirst i b x hb hx).2)
          (hlen'.trans hgl) (fun i b x hb hx => (hsecond i b x hb hx).1)
          (fun i b x hb hx => (hsecond i b x hb hx).2)
  | List n =>
    unfold ir.number.put_list
    simp only
    split_ifs with hc
    · step as ⟨height, hheight⟩
      have hb := between_spec (alloc.vec.Vec.deref w.places) height w.height (by scalar_tac)
        (by rw [deref_val]; exact h1)
      rw [deref_val] at hb
      step with hb as ⟨elements, hels⟩
      refine put_term_spec h ⟨ty, .List n⟩ height _ (by simp only [partCount]; scalar_tac)
        trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
      rw [← hels] at hall
      cases hcs with
      | list hlen =>
        exact .list hnode hterm hall.length_eq fun i a x ha hx => by
          obtain ⟨hl', hget⟩ := List.forall₂_iff_get.mp hall
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
          obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hx
          exact hget i hi hi'
    · simp only [spec_ok]
      exact no_parts h _ (by simp only [partCount]; scalar_tac)
  | End last =>
    unfold ir.number.put_end
    split_ifs with hpos
    · step as ⟨height, hheight⟩
      step as ⟨a, ha⟩
      have hh : height.val + 1 = w.height.val := by scalar_tac
      refine put_term_spec h ⟨ty, .End last⟩ height _ (by simpa only [partCount] using hh)
        trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
      cases hcs with
      | end' =>
        have hlt : height.val < (w.places.val.take w.height.val).length := by
          rw [List.length_take]; omega
        rw [List.drop_eq_getElem_cons hlt] at hall
        cases hall with
        | cons ha' _ =>
          have ha2 : (w.places.val.take w.height.val)[height.val] = a := by
            rw [ha]; simp
          rw [ha2] at ha'
          exact .end' hnode hterm ha'
    · simp only [spec_ok]
      exact no_parts h _ (by simp only [partCount]; scalar_tac)
  | Each operator body =>
    unfold ir.number.put_each
    simp only
    split_ifs with hpos hbl
    · step as ⟨pl, hpl⟩
      have hlt : body.val < K.placed.length := by rw [← hplaced]; scalar_tac
      have hat : K.placed[body.val]? = some pl := by
        rw [← hplaced, hpl]
        exact List.getElem?_eq_getElem _
      unfold ir.number.put_operator
      step as ⟨height, hheight⟩
      step as ⟨a, ha⟩
      have hh : height.val + 1 = w.height.val := by scalar_tac
      step with write_found_spec w.terms operator ty pl h.roomy as ⟨found, hfp, hfr⟩
      step with plain_spec operator found.place as ⟨lo, hlo⟩
      have hafter : After K start ts { w with terms := found.terms } :=
        ⟨h.before.trans hfp, hfr, h.bodies.later hfp, h.height, h.length, h.trees,
          fun hs Ts hTs p hpre =>
            h.written (small_before hfp hs) Ts hTs p (hfp.trans hpre)⟩
      refine put_term_spec hafter ⟨ty, .Each operator body⟩ height _
        (by simpa only [partCount] using hh) hlt hmax
        fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
      cases hcs with
      | each hbody hop hT =>
        have hlh : height.val < (w.places.val.take w.height.val).length := by
          rw [List.length_take]; omega
        rw [List.drop_eq_getElem_cons hlh] at hall
        cases hall with
        | cons ha' _ =>
          have ha2 : (w.places.val.take w.height.val)[height.val] = a := by
            rw [ha]; simp
          rw [ha2] at ha'
          exact .each hnode hterm (hlo _ hop) ha'
            (hafter.bodies.written hsm body.val pl _ hat hbody _ hT p hpr)
    · simp only [spec_ok]
      intro k hk
      obtain ⟨j, -, -, href⟩ := trees_snoc hk
      have : body.val < K.placed.length := href
      rw [← hplaced] at this
      scalar_tac
    · simp only [spec_ok]
      exact no_parts h _ (by simp only [partCount]; scalar_tac)

theorem put_all_spec (K : Context) (terms : alloc.vec.Vec Node) (scope : Usize)
    (placed : Slice ir.number.Placed) (hplaced : placed.val = K.placed)
    (tree : Slice ir.tree.Term) (hr : Roomy terms) (hb : BodiesOk K terms) :
    ir.number.put_all terms scope placed tree ⦃ r => match r with
      | some w => After K terms tree.val w
      | none => ∀ k, ¬ Trees K.placed.length tree.val k ⦄ := by
  unfold ir.number.put_all ir.number.put_all_loop
  have hmax := tree.property
  apply loop.spec_decr_nat
    (measure := fun (q : Option ir.number.Pending × Usize) => tree.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ tree.val.length ∧ match q.1 with
      | some w => After K terms (tree.val.take q.2.val) w
      | none => ∀ k, ¬ Trees K.placed.length tree.val k)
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
        step with put_next_spec h placed hplaced t (by rw [List.length_take]; omega) as ⟨r', hr'⟩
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
    exact ⟨List.prefix_refl _, hr, hb, by simp, by simp, by simpa using Trees.nil,
      fun _ Ts hTs p _ => by
        have := tree_terms_trees hTs
        have hz := trees_unique this (by simpa using Trees.nil)
        rw [List.length_eq_zero_iff.mp hz]
        simp⟩

/-- What writing a tree gives. -/
def Writes (K : Context) (terms : alloc.vec.Vec Node) (tree : List ir.tree.Term) :
    Option ir.number.Written → Prop
  | some w => Trees K.placed.length tree 1 ∧ terms.val <+: w.terms.val ∧ Roomy w.terms ∧
    (Small w.terms → ∀ T, TreeTerm K.bodies K.count tree T → ∀ p : Program,
      w.terms.val <+: p.terms.val → WrittenTerm p K.count w.place T)
  | none => ¬ Trees K.placed.length tree 1

theorem write_spec (K : Context) (terms : alloc.vec.Vec Node) (scope : Usize)
    (placed : Slice ir.number.Placed) (hplaced : placed.val = K.placed)
    (tree : Slice ir.tree.Term) (hr : Roomy terms) (hb : BodiesOk K terms) :
    ir.number.write terms scope placed tree ⦃ r => Writes K terms tree.val r ⦄ := by
  unfold ir.number.write
  step with put_all_spec K terms scope placed hplaced tree hr hb as ⟨r, h⟩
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
def DefaultWhole (n : Nat) (default : Option (alloc.vec.Vec ir.tree.Term)) : Prop :=
  ∀ e, default = some e → Trees n e.val 1

/-- What writing the default of a parameter gives. -/
def WritesDefault (K : Context) (terms : alloc.vec.Vec Node)
    (default : Option (alloc.vec.Vec ir.tree.Term)) : Option ir.number.WrittenDefault → Prop
  | some w => DefaultWhole K.placed.length default ∧ terms.val <+: w.terms.val ∧ Roomy w.terms ∧
    (Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val → ∀ q : Option Meaning.Term,
      (match default, q with
        | none, none => True
        | some e, some t => TreeTerm K.bodies K.count e.val t
        | _, _ => False) →
      match w.place, q with
        | none, none => True
        | some e, some t => WrittenTerm p K.count e t
        | _, _ => False)
  | none => ¬ DefaultWhole K.placed.length default

theorem write_default_spec (K : Context) (terms : alloc.vec.Vec Node) (scope : Usize)
    (placed : Slice ir.number.Placed) (hplaced : placed.val = K.placed)
    (default : Option (alloc.vec.Vec ir.tree.Term)) (hr : Roomy terms) (hb : BodiesOk K terms) :
    ir.number.write_default terms scope placed default ⦃ r => WritesDefault K terms default r ⦄ := by
  unfold ir.number.write_default
  cases default with
  | none =>
    simp only [spec_ok]
    refine ⟨fun e he => by simp at he, List.prefix_refl _, hr, fun _ p _ q h => ?_⟩
    cases q <;> simp_all
  | some e =>
    simp only
    have hw := write_spec K terms scope placed hplaced (alloc.vec.Vec.deref e) hr hb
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

/-- What is written of the predicates of a parameter so far. -/
structure Predicates (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Predicate)
    (i : Nat) (w : ir.number.WrittenPredicates) : Prop where
  before : start.val <+: w.terms.val
  terms : Roomy w.terms
  length : w.predicates.val.length = i
  whole : ∀ c ∈ list.take i, Trees K.placed.length c.condition.val 1
  written : Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val →
    ∀ (j : Nat) y c, w.predicates.val[j]? = some y → list[j]? = some c →
      y.message = c.message ∧
        ∀ T, TreeTerm K.bodies K.count c.condition.val T → WrittenTerm p K.count y.condition T

/-- What the predicates of a parameter give. -/
def AllPredicates (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Predicate)
    (i : Nat) : Option ir.number.WrittenPredicates → Prop
  | some w => Predicates K start list i w
  | none => ∃ c ∈ list, ¬ Trees K.placed.length c.condition.val 1

theorem write_predicate_spec (K : Context) (start : alloc.vec.Vec Node) (scope : Usize)
    (placed : Slice ir.number.Placed) (hplaced : placed.val = K.placed) (hb : BodiesOk K start)
    (list : List ir.tree.Predicate) (i : Nat) (w : ir.number.WrittenPredicates)
    (c : ir.tree.Predicate) (h : Predicates K start list i w) (hc : list[i]? = some c)
    (hl : list.length ≤ Usize.max) : ir.number.write_predicate w scope placed c ⦃ r =>
      AllPredicates K start list (i + 1) r ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hc).1
  have hlen := h.length
  unfold ir.number.write_predicate
  have hw := write_spec K w.terms scope placed hplaced (alloc.vec.Vec.deref c.condition) h.terms
    (hb.later h.before)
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

theorem write_predicates_spec (K : Context) (terms : alloc.vec.Vec Node) (scope : Usize)
    (placed : Slice ir.number.Placed) (hplaced : placed.val = K.placed)
    (list : Slice ir.tree.Predicate) (hr : Roomy terms) (hb : BodiesOk K terms) :
    ir.number.write_predicates terms scope placed list ⦃ r =>
      AllPredicates K terms list.val list.val.length r ⦄ := by
  unfold ir.number.write_predicates ir.number.write_predicates_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.number.WrittenPredicates × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllPredicates K terms list.val q.2.val q.1)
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
        step with write_predicate_spec K terms scope placed hplaced hb list.val i.val w c hr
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
def ParameterWhole (n : Nat) (z : ir.tree.Parameter) : Prop :=
  DefaultWhole n z.default ∧ ∀ c ∈ z.predicates.val, Trees n c.condition.val 1

/-- What writing the default and the predicates of a parameter gives. -/
def WritesRules (K : Context) (terms : alloc.vec.Vec Node) (z : ir.tree.Parameter) :
    Option ir.number.WrittenRules → Prop
  | some w => ParameterWhole K.placed.length z ∧ terms.val <+: w.terms.val ∧ Roomy w.terms ∧
    (Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val → ∀ q,
      TreeParameter K.bodies K.count z q →
      (match w.default, q.default with
        | none, none => True
        | some e, some t => WrittenTerm p K.count e t
        | _, _ => False) ∧
      List.Forall₂ (fun c r => c.message.val = r.message ∧
        WrittenTerm p K.count c.condition r.condition) w.predicates.val q.predicates)
  | none => ¬ ParameterWhole K.placed.length z

theorem write_rules_spec (K : Context) (terms : alloc.vec.Vec Node) (site : ir.number.Site)
    (own : Usize) (hplaced : site.bodies.val = K.placed) (z : ir.tree.Parameter) (hr : Roomy terms)
    (hb : BodiesOk K terms) : ir.number.write_rules terms site own z ⦃ r => WritesRules K terms z r ⦄ := by
  unfold ir.number.write_rules
  step with write_default_spec K terms site.scope site.bodies hplaced z.default hr hb as ⟨r, hd⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact fun hw => hd hw.1
  | some d =>
    obtain ⟨hwd, hp1, hr1, hd⟩ := hd
    simp only
    have hps := write_predicates_spec K d.terms own site.bodies hplaced
      (alloc.vec.Vec.deref z.predicates) hr1 (hb.later hp1)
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
structure Parameters (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Parameter)
    (x : Nat) (w : ir.number.Writing) : Prop where
  before : start.val <+: w.terms.val
  terms : Roomy w.terms
  scopes : w.scopes.val.length ≤ ir.number.ROOM.val
  binders : w.«variables».val.length ≤ ir.number.ROOM.val
  outlets : w.outlets.val = []
  length : w.parameters.val.length = x
  whole : ∀ z ∈ list.take x, ParameterWhole K.placed.length z
  written : Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val →
    ∀ (i : Nat) y z q, w.parameters.val[i]? = some y → list[i]? = some z →
      TreeParameter K.bodies K.count z q → WrittenParameter p K.count y q

theorem variables_of_spec (declared : Ty) : ∃ v, ir.number.variables_of declared = ok v := by
  unfold ir.number.variables_of
  have h := pushed_spec (alloc.vec.Vec.new Variable) ⟨declared⟩ (by simp; scalar_tac)
  obtain ⟨v, hv, _⟩ := spec_imp_exists h
  exact ⟨v, by rw [ty_clone, bind_ok]; exact hv⟩

/-- What the parameters of a definition give. -/
def AllParameters (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Parameter)
    (x : Nat) : Option ir.number.Writing → Prop
  | some w => Parameters K start list x w
  | none => ∃ z ∈ list, ¬ ParameterWhole K.placed.length z

theorem write_parameter_spec (K : Context) (start : alloc.vec.Vec Node) (site : ir.number.Site)
    (hplaced : site.bodies.val = K.placed) (hb : BodiesOk K start)
    (list : List ir.tree.Parameter) (x : Nat) (w : ir.number.Writing) (z : ir.tree.Parameter)
    (h : Parameters K start list x w)
    (hz : list[x]? = some z) (hl : list.length ≤ Usize.max) :
    ir.number.write_parameter w site z ⦃ r => AllParameters K start list (x + 1) r ⦄ := by
  have hx : x < list.length := (List.getElem?_eq_some_iff.mp hz).1
  have hlen := h.length
  have hterms := h.terms
  have hscopes := h.scopes
  have hvars := h.binders
  unfold ir.number.write_parameter
  step as ⟨own, hp1, hr1, hw1⟩
  step as ⟨given, hp2, hr2, hw2⟩
  have hd := write_rules_spec K given.terms site (alloc.vec.Vec.len w.scopes) hplaced z hr2
    (hb.later (h.before.trans (hp1.trans hp2)))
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
    refine ⟨h.before.trans hpre, hr3, hsc, hvr, h.outlets, by simp [hps, hlen], ?_, ?_⟩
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
        exact ⟨hq.label, hq.declared, hq.list, hq.rows, hqp, hqd⟩

theorem write_parameters_spec (K : Context) (start : alloc.vec.Vec Node) (site : ir.number.Site)
    (hplaced : site.bodies.val = K.placed) (hb : BodiesOk K start)
    (w : ir.number.Writing) (list : Slice ir.tree.Parameter)
    (h : Parameters K start list.val 0 w) :
    ir.number.write_parameters w site list ⦃ r =>
      AllParameters K start list.val list.val.length r ⦄ := by
  unfold ir.number.write_parameters ir.number.write_parameters_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.number.Writing × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllParameters K start list.val q.2.val q.1)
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
        step with write_parameter_spec K start site hplaced hb list.val x.val w z hr (by simp [hz, hlt])
          list.property as ⟨r', hr'⟩
        step as ⟨x', hx'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hx']
        exact hr'
    · simp only [spec_ok]
      have : x.val = list.val.length := by scalar_tac
      rw [← this]; exact hr
  · exact ⟨by simp, h⟩

/-- What is written of the results of a definition so far, after its parameters. -/
structure Outlets (K : Context) (start : ir.number.Writing) (list : List ir.tree.Outlet) (i : Nat)
    (w : ir.number.Writing) : Prop where
  before : start.terms.val <+: w.terms.val
  scopes : w.scopes = start.scopes
  binders : w.«variables» = start.«variables»
  terms : Roomy w.terms
  parameters : w.parameters = start.parameters
  length : w.outlets.val.length = i
  whole : ∀ z ∈ list.take i, Trees K.placed.length z.body.val 1
  written : Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val →
    ∀ (j : Nat) y z, w.outlets.val[j]? = some y → list[j]? = some z →
      y.label = z.label ∧ ∀ T, TreeTerm K.bodies K.count z.body.val T → WrittenTerm p K.count y.body T

/-- What the results of a definition give. -/
def AllOutlets (K : Context) (start : ir.number.Writing) (list : List ir.tree.Outlet) (i : Nat) :
    Option ir.number.Writing → Prop
  | some w => Outlets K start list i w
  | none => ∃ z ∈ list, ¬ Trees K.placed.length z.body.val 1

theorem write_outlet_spec (K : Context) (start : ir.number.Writing) (site : ir.number.Site)
    (hplaced : site.bodies.val = K.placed) (hbo : BodiesOk K start.terms)
    (list : List ir.tree.Outlet)
    (i : Nat) (w : ir.number.Writing) (z : ir.tree.Outlet) (h : Outlets K start list i w)
    (hz : list[i]? = some z) (hl : list.length ≤ Usize.max) :
    ir.number.write_outlet w site z ⦃ r => AllOutlets K start list (i + 1) r ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hz).1
  have hlen := h.length
  unfold ir.number.write_outlet
  have hw := write_spec K w.terms site.scope site.bodies hplaced (alloc.vec.Vec.deref z.body) h.terms
    (hbo.later h.before)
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
    refine ⟨h.before.trans hp, h.scopes, h.binders, hr, h.parameters, by simp [hos, hlen], ?_, ?_⟩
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

theorem write_outlets_spec (K : Context) (start : ir.number.Writing) (site : ir.number.Site)
    (hplaced : site.bodies.val = K.placed) (hbo : BodiesOk K start.terms)
    (list : Slice ir.tree.Outlet) (h : Outlets K start list.val 0 start) :
    ir.number.write_outlets (some start) site list ⦃ r =>
      AllOutlets K start list.val list.val.length r ⦄ := by
  unfold ir.number.write_outlets ir.number.write_outlets_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.number.Writing × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllOutlets K start list.val q.2.val q.1)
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
        step with write_outlet_spec K start site hplaced hbo list.val i.val w z hr (by simp [hz, hlt])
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
theorem write_outlets_none (site : ir.number.Site) (list : Slice ir.tree.Outlet) :
    ir.number.write_outlets none site list ⦃ r => r = none ⦄ := by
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

/-- What is written of the providers of a definition so far. -/
structure Providers (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Provider)
    (i : Nat) (w : ir.number.WrittenProviders) : Prop where
  before : start.val <+: w.terms.val
  terms : Roomy w.terms
  length : w.providers.val.length = i
  whole : ∀ b ∈ list.take i, Trees K.placed.length b.term.val 1
  written : Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val →
    ∀ (j : Nat) y b, w.providers.val[j]? = some y → list[j]? = some b →
      y.implicit = b.implicit ∧
        ∀ T, TreeTerm K.bodies K.count b.term.val T → WrittenTerm p K.count y.term T

/-- What the providers of a definition give. -/
def AllProviders (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Provider)
    (i : Nat) : Option ir.number.WrittenProviders → Prop
  | some w => Providers K start list i w
  | none => ∃ b ∈ list, ¬ Trees K.placed.length b.term.val 1

theorem write_provider_spec (K : Context) (start : alloc.vec.Vec Node) (scope : Usize)
    (placed : Slice ir.number.Placed) (hplaced : placed.val = K.placed) (hbo : BodiesOk K start)
    (list : List ir.tree.Provider) (i : Nat) (w : ir.number.WrittenProviders)
    (b : ir.tree.Provider) (h : Providers K start list i w) (hb : list[i]? = some b)
    (hl : list.length ≤ Usize.max) : ir.number.write_provider w scope placed b ⦃ r =>
      AllProviders K start list (i + 1) r ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hb).1
  have hlen := h.length
  unfold ir.number.write_provider
  have hw := write_spec K w.terms scope placed hplaced (alloc.vec.Vec.deref b.term) h.terms
    (hbo.later h.before)
  rw [deref_val] at hw
  step with hw as ⟨r, hr⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact ⟨b, List.mem_of_getElem? hb, hr⟩
  | some e =>
    obtain ⟨ht, hp, hr, hw⟩ := hr
    simp only
    step as ⟨ps, hps⟩
    refine ⟨h.before.trans hp, hr, by simp [hps, hlen], ?_, ?_⟩
    · intro y hy
      rw [take_next hb, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h.whole y hy
      · exact ht
    · intro hs p hpp j y b' hy hb'
      rw [hps] at hy
      rcases snoc_cases hlen hy with ⟨_, hy⟩ | ⟨rfl, rfl⟩
      · exact h.written (small_before hp hs) p (hp.trans hpp) j y b' hy hb'
      · rw [hb] at hb'
        cases hb'
        exact ⟨rfl, fun T hT => hw hs T hT p hpp⟩

theorem write_providers_spec (K : Context) (terms : alloc.vec.Vec Node) (scope : Usize)
    (placed : Slice ir.number.Placed) (hplaced : placed.val = K.placed)
    (list : Slice ir.tree.Provider) (hr : Roomy terms) (hbo : BodiesOk K terms) :
    ir.number.write_providers terms scope placed list ⦃ r =>
      AllProviders K terms list.val list.val.length r ⦄ := by
  unfold ir.number.write_providers ir.number.write_providers_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.number.WrittenProviders × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllProviders K terms list.val q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.number.write_providers_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨b, hbv⟩
      unfold ir.number.then_provider
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_provider_spec K terms scope placed hplaced hbo list.val i.val w b hr
          (by simp [hbv, hlt]) list.property as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi']
        exact hr'
    · simp only [spec_ok]
      have : i.val = list.val.length := by scalar_tac
      rw [← this]; exact hr
  · exact ⟨by simp, List.prefix_refl _, hr, by simp, by simp, by simp⟩

/-- What is written of the implicit parameters of a program so far. -/
structure Implicits (list : List ir.tree.Implicit) (i : Nat) (w : ir.number.WrittenImplicits) :
    Prop where
  terms : Roomy w.terms
  length : w.implicits.val.length = i
  whole : ∀ z ∈ list.take i, Trees 0 z.root.val 1
  written : Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val →
    ∀ (j : Nat) y z T, w.implicits.val[j]? = some y → list[j]? = some z →
      TreeTerm [] 0 z.root.val T → WrittenTerm p 0 y.root T

/-- What the implicit parameters of a program give. -/
def AllImplicits (list : List ir.tree.Implicit) (i : Nat) :
    Option ir.number.WrittenImplicits → Prop
  | some w => Implicits list i w
  | none => ∃ z ∈ list, ¬ Trees 0 z.root.val 1

theorem write_implicit_spec (list : List ir.tree.Implicit) (i : Nat)
    (w : ir.number.WrittenImplicits) (z : ir.tree.Implicit) (h : Implicits list i w)
    (hz : list[i]? = some z) (hl : list.length ≤ Usize.max) :
    ir.number.write_implicit w z ⦃ r => AllImplicits list (i + 1) r ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hz).1
  have hlen := h.length
  unfold ir.number.write_implicit
  have hempty : (Array.to_slice (Std.Array.empty ir.number.Placed)).val = [] := by
    have : (Std.Array.empty ir.number.Placed).val = [] :=
      List.length_eq_zero_iff.mp (Std.Array.empty ir.number.Placed).property
    simp [this]
  have hw := write_spec ⟨[], [], 0⟩ w.terms ir.number.ROOT _ hempty (alloc.vec.Vec.deref z.root)
    h.terms ⟨by simp, fun _ b pl body hb => by simp at hb⟩
  simp only [lift, bind_ok]
  rw [deref_val] at hw
  step with hw as ⟨r, hr⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact ⟨z, List.mem_of_getElem? hz, hr⟩
  | some e =>
    obtain ⟨ht, hp, hr, hw⟩ := hr
    simp only [ty_clone]
    step as ⟨ps, hps⟩
    refine ⟨hr, by simp [hps, hlen], ?_, ?_⟩
    · intro y hy
      rw [take_next hz, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h.whole y hy
      · exact ht
    · intro hs p hpp j y z' T hy hz' hT
      rw [hps] at hy
      rcases snoc_cases hlen hy with ⟨_, hy⟩ | ⟨rfl, rfl⟩
      · exact h.written (small_before hp hs) p (hp.trans hpp) j y z' T hy hz' hT
      · rw [hz] at hz'
        cases hz'
        exact hw hs T hT p hpp

theorem write_implicits_spec (list : Slice ir.tree.Implicit) :
    ir.number.write_implicits list ⦃ r => AllImplicits list.val list.val.length r ⦄ := by
  unfold ir.number.write_implicits ir.number.write_implicits_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.number.WrittenImplicits × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllImplicits list.val q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.number.write_implicits_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      unfold ir.number.then_implicit
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_implicit_spec list.val i.val w z hr (by simp [hz, hlt])
          list.property as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi']
        exact hr'
    · simp only [spec_ok]
      have : i.val = list.val.length := by scalar_tac
      rw [← this]; exact hr
  · exact ⟨by simp, by simp [Roomy], by simp, by simp, by simp⟩

/-! ## Programs -/

theorem applications_from_spec (terms : Slice Node) (first : Usize)
    (hf : first.val ≤ terms.val.length) :
    ∃ v, ir.number.applications_from terms first = ok v := by
  have h : ir.number.applications_from terms first ⦃ fun _ => True ⦄ := by
    unfold ir.number.applications_from ir.number.applications_from_loop
    have hmax := terms.property
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec Usize × Usize) => terms.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ terms.val.length ∧ q.1.val.length ≤ q.2.val)
    · rintro ⟨r, e⟩ ⟨he, hl⟩
      simp only at he hl
      unfold ir.number.applications_from_loop.body
      simp only
      split_ifs with hc
      · have hlt : e.val < terms.val.length := by scalar_tac
        step as ⟨node, hnode⟩
        have hb : ∃ b, ir.number.is_apply node = ok b := by
          unfold ir.number.is_apply
          cases node.term <;> exact ⟨_, rfl⟩
        obtain ⟨b, hb⟩ := hb
        rw [hb]
        simp only [bind_ok]
        cases b with
        | true =>
          simp only [ite_true]
          step as ⟨r', hr'⟩
          step as ⟨e', he'⟩
          exact ⟨by scalar_tac, by simp [hr', he']; omega, by scalar_tac⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, bind_ok]
          step as ⟨e', he'⟩
          exact ⟨by scalar_tac, by omega, by scalar_tac⟩
      · simp only [spec_ok]
    · exact ⟨hf, by simp⟩
  obtain ⟨v, hv, _⟩ := spec_imp_exists h
  exact ⟨v, hv⟩

theorem operators_from_spec (terms : Slice Node) (first : Usize)
    (hf : first.val ≤ terms.val.length) :
    ∃ v, ir.number.operators_from terms first = ok v := by
  have h : ir.number.operators_from terms first ⦃ fun _ => True ⦄ := by
    unfold ir.number.operators_from ir.number.operators_from_loop
    have hmax := terms.property
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec Usize × Usize) => terms.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ terms.val.length ∧ q.1.val.length ≤ q.2.val)
    · rintro ⟨r, e⟩ ⟨he, hl⟩
      simp only at he hl
      unfold ir.number.operators_from_loop.body
      simp only
      split_ifs with hc
      · have hlt : e.val < terms.val.length := by scalar_tac
        step as ⟨node, hnode⟩
        have hb : ∃ b, ir.number.is_each node = ok b := by
          unfold ir.number.is_each
          cases node.term <;> exact ⟨_, rfl⟩
        obtain ⟨b, hb⟩ := hb
        rw [hb]
        simp only [bind_ok]
        cases b with
        | true =>
          simp only [ite_true]
          step as ⟨r', hr'⟩
          step as ⟨e', he'⟩
          exact ⟨by scalar_tac, by simp [hr', he']; omega, by scalar_tac⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, bind_ok]
          step as ⟨e', he'⟩
          exact ⟨by scalar_tac, by omega, by scalar_tac⟩
      · simp only [spec_ok]
    · exact ⟨hf, by simp⟩
  obtain ⟨v, hv, _⟩ := spec_imp_exists h
  exact ⟨v, hv⟩

theorem capped_spec (a b : Usize) : ∃ r, ir.number.capped a b = ok r := by
  have h : ir.number.capped a b ⦃ fun _ => True ⦄ := by
    unfold ir.number.capped
    simp only [ir.number.ROOM]
    split_ifs
    · step as ⟨r, _⟩
    · simp only [spec_ok]
    · simp only [spec_ok]
  obtain ⟨r, hr, _⟩ := spec_imp_exists h
  exact ⟨r, hr⟩

theorem element_of_spec (body : ir.tree.Body) : ∃ r, ir.number.element_of body = ok r := by
  have h : ir.number.element_of body ⦃ fun _ => True ⦄ := by
    unfold ir.number.element_of
    simp only [alloc.vec.Vec.is_empty, bind_ok]
    split_ifs with hc
    · simp only [spec_ok]
    · have : 0 < body.variables.val.length := by
        have : body.variables.val.length ≠ 0 := by simpa using hc
        omega
      step as ⟨r, _⟩
  obtain ⟨r, hr, _⟩ := spec_imp_exists h
  exact ⟨r, hr⟩

/-- What is written of the bodies of a definition so far. -/
structure Bodies (count : Nat) (start : alloc.vec.Vec Node) (list : List ir.tree.Body) (i : Nat)
    (w : ir.number.WrittenBodies) : Prop where
  before : start.val <+: w.terms.val
  terms : Roomy w.terms
  length : w.bodies.val.length = i
  whole : ∀ (j : Nat) body, j < i → list[j]? = some body → Trees j body.terms.val 1
  ok : BodiesOk ⟨list, w.bodies.val, count⟩ w.terms

/-- What the bodies of a definition give. -/
def AllBodies (count : Nat) (start : alloc.vec.Vec Node) (list : List ir.tree.Body) (i : Nat) :
    Option ir.number.WrittenBodies → Prop
  | some w => Bodies count start list i w
  | none => ∃ (j : Nat) (body : ir.tree.Body), list[j]? = some body ∧
      ¬ Trees j body.terms.val 1

theorem write_body_spec (count : Nat) (start : alloc.vec.Vec Node) (first : Usize)
    (list : Slice ir.tree.Body) (i : Nat) (w : ir.number.WrittenBodies) (z : ir.tree.Body)
    (h : Bodies count start list.val i w) (hz : list.val[i]? = some z) :
    ir.number.write_body w first (Slice.len list) z ⦃ r =>
      AllBodies count start list.val (i + 1) r ⦄ := by
  have hi : i < list.val.length := (List.getElem?_eq_some_iff.mp hz).1
  have hlen := h.length
  have hmax := list.property
  unfold ir.number.write_body
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  obtain ⟨scope, hscope⟩ := capped_spec first i2
  simp only [hscope, bind_ok]
  have hw := write_spec ⟨list.val, w.bodies.val, count⟩ w.terms scope
    (alloc.vec.Vec.deref w.bodies) (by rw [deref_val]) (alloc.vec.Vec.deref z.terms) h.terms h.ok
  rw [deref_val] at hw
  step with hw as ⟨r, hr⟩
  cases r with
  | none =>
    simp only [spec_ok]
    refine ⟨i, z, hz, ?_⟩
    rw [← hlen]
    exact hr
  | some e =>
    obtain ⟨ht, hp, hr, hw⟩ := hr
    simp only at ht
    rw [hlen] at ht
    obtain ⟨el, hel⟩ := element_of_spec z
    simp only [hel, bind_ok]
    step as ⟨ps, hps⟩
    refine ⟨h.before.trans hp, hr, by simp [hps, hlen], ?_, ?_, ?_⟩
    · intro j body hj hbody
      rcases Nat.lt_or_ge j i with hlt | hge
      · exact h.whole j body hlt hbody
      · obtain rfl : j = i := by omega
        rw [hz] at hbody
        obtain rfl := Option.some.inj hbody
        exact ht
    · simp [hps, hlen]
      omega
    · intro hs b pl body hb hbody T hT p hpre
      simp only [hps] at hb
      rcases snoc_cases hlen hb with ⟨_, hb⟩ | ⟨rfl, rfl⟩
      · exact (h.ok.later hp).written hs b pl body hb hbody T hT p hpre
      · simp only at hbody
        rw [hz] at hbody
        obtain rfl := Option.some.inj hbody
        exact hw hs T hT p hpre

theorem write_bodies_spec (count : Nat) (terms : alloc.vec.Vec Node) (first : Usize)
    (list : Slice ir.tree.Body) (hr : Roomy terms) :
    ir.number.write_bodies terms first list ⦃ r =>
      AllBodies count terms list.val list.val.length r ⦄ := by
  unfold ir.number.write_bodies ir.number.write_bodies_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.number.WrittenBodies × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllBodies count terms list.val q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.number.write_bodies_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      unfold ir.number.then_body
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_body_spec count terms first list i.val w z hr (by simp [hz, hlt])
          as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi']
        exact hr'
    · simp only [spec_ok]
      have : i.val = list.val.length := by scalar_tac
      rw [← this]; exact hr
  · refine ⟨by simp, List.prefix_refl _, hr, by simp, ?_, by simp, ?_⟩
    · intro j body hj
      simp at hj
    · intro _ b pl body hb
      simp at hb

theorem variables_from_spec (types : Slice Ty) : ∃ v, ir.number.variables_from types = ok v := by
  have h : ir.number.variables_from types ⦃ fun _ => True ⦄ := by
    unfold ir.number.variables_from ir.number.variables_from_loop
    have hmax := types.property
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec Variable × Usize) => types.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ types.val.length ∧ q.1.val.length ≤ q.2.val)
    · rintro ⟨r, i⟩ ⟨hi, hl⟩
      simp only at hi hl
      unfold ir.number.variables_from_loop.body
      simp only
      split_ifs with hc
      · have hlt : i.val < types.val.length := by scalar_tac
        step as ⟨ty, hty⟩
        simp only [ty_clone]
        step as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, by simp [hr', hi']; omega, by scalar_tac⟩
      · simp only [spec_ok]
    · exact ⟨by simp, by simp⟩
  obtain ⟨v, hv, _⟩ := spec_imp_exists h
  exact ⟨v, hv⟩

/-- No more scopes and lists of variables than there is room for. -/
def ScopesRoomy (s : ir.number.Scopes) : Prop :=
  s.scopes.val.length ≤ ir.number.ROOM.val ∧ s.«variables».val.length ≤ ir.number.ROOM.val

theorem with_bodies_spec (scopes : ir.number.Scopes) (d : Usize) (operators : Slice Usize)
    (bodies : Slice ir.tree.Body) (hs : ScopesRoomy scopes) :
    ir.number.with_bodies scopes d operators bodies ⦃ r => ScopesRoomy r ⦄ := by
  unfold ir.number.with_bodies ir.number.with_bodies_loop
  apply loop.spec_decr_nat
    (measure := fun (q : ir.number.Scopes × Usize) => q.2.val)
    (inv := fun q => q.2.val ≤ bodies.val.length ∧ ScopesRoomy q.1)
  · rintro ⟨s, left⟩ ⟨hl, hs1, hs2⟩
    simp only at hl hs1 hs2
    unfold ir.number.with_bodies_loop.body
    simp only
    split_ifs with hc
    · step as ⟨left1, hleft⟩
      split_ifs with ho
      · step as ⟨e, he⟩
        step as ⟨v, _, hv, _⟩
        step as ⟨b, hb⟩
        obtain ⟨vs, hvs⟩ := variables_from_spec (alloc.vec.Vec.deref b.variables)
        simp only [hvs, bind_ok]
        step as ⟨v2, _, hv2, _⟩
        exact ⟨by scalar_tac, ⟨hv, hv2⟩, by scalar_tac⟩
      · simp only [spec_ok]
        exact ⟨by scalar_tac, ⟨hs1, hs2⟩, by scalar_tac⟩
    · simp only [spec_ok]
      exact ⟨hs1, hs2⟩
  · exact ⟨by simp, hs⟩

theorem with_scopes_spec (scopes : ir.number.Scopes) (d : Usize) (hs : ScopesRoomy scopes) :
    ir.number.with_scopes scopes d ⦃ r => ScopesRoomy r ⦄ := by
  obtain ⟨h1, h2⟩ := hs
  unfold ir.number.with_scopes
  step as ⟨s1, _, hs1, _⟩
  step as ⟨v1, _, hv1, _⟩
  step as ⟨s2, _, hs2, _⟩
  step as ⟨v2, _, hv2, _⟩
  exact ⟨hs2, hv2⟩

/-- What is written of a program so far. -/
structure Definitions (start : alloc.vec.Vec Node) (list : List ir.tree.Definition) (i : Nat)
    (w : ir.number.Numbering) : Prop where
  before : start.val <+: w.terms.val
  terms : Roomy w.terms
  scopes : w.scopes.val.length ≤ ir.number.ROOM.val
  binders : w.«variables».val.length ≤ ir.number.ROOM.val
  length : w.definitions.val.length = i
  whole : ∀ z ∈ list.take i, DefinitionWhole z
  written : Small w.terms → ∀ p : Program, w.terms.val <+: p.terms.val →
    ∀ (j : Nat) y z D, w.definitions.val[j]? = some y → list[j]? = some z →
      TreeDefinition z D → WrittenDefinition p y D

/-- What the definitions of a program give. -/
def AllDefinitions (start : alloc.vec.Vec Node) (list : List ir.tree.Definition) (i : Nat) :
    Option ir.number.Numbering → Prop
  | some w => Definitions start list i w
  | none => ∃ z ∈ list, ¬ DefinitionWhole z

theorem write_rest_spec (start terms : alloc.vec.Vec Node) (list : List ir.tree.Definition)
    (i : Nat) (definitions : alloc.vec.Vec Definition) (scopes : ir.number.Scopes)
    (wb : ir.number.WrittenBodies) (first : Usize) (z : ir.tree.Definition)
    (hstart : start.val <+: terms.val) (hs : ScopesRoomy scopes) (hlen : definitions.val.length = i)
    (hwhole : ∀ z ∈ list.take i, DefinitionWhole z)
    (hwritten : Small terms → ∀ p : Program, terms.val <+: p.terms.val →
      ∀ (j : Nat) y z D, definitions.val[j]? = some y → list[j]? = some z →
        TreeDefinition z D → WrittenDefinition p y D)
    (hb : Bodies z.parameters.val.length terms z.bodies.val z.bodies.val.length wb)
    (hfirst : first.val ≤ terms.val.length) (hz : list[i]? = some z)
    (hl : list.length ≤ Usize.max) :
    ir.number.write_rest definitions scopes wb first z ⦃ r =>
      AllDefinitions start list (i + 1) r ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hz).1
  unfold ir.number.write_rest
  have hroom : scopes.scopes.val.length < Usize.max := by
    have := hs.1
    simp only [ir.number.ROOM] at this
    scalar_tac
  step with with_scopes_spec scopes (alloc.vec.Vec.len definitions) hs as ⟨s2, hs2⟩
  have hplaced : (alloc.vec.Vec.deref wb.bodies).val = wb.bodies.val := deref_val _
  have hn : wb.bodies.val.length = z.bodies.val.length := hb.length
  have hps := write_parameters_spec ⟨z.bodies.val, wb.bodies.val, z.parameters.val.length⟩ wb.terms
    ⟨alloc.vec.Vec.len definitions, alloc.vec.Vec.len scopes.scopes, alloc.vec.Vec.deref wb.bodies⟩
    hplaced hb.ok
    ⟨wb.terms, s2.scopes, s2.«variables», alloc.vec.Vec.new Parameter, alloc.vec.Vec.new Outlet⟩
    (alloc.vec.Vec.deref z.parameters)
    { before := List.prefix_refl _
      terms := hb.terms
      scopes := hs2.1
      binders := hs2.2
      outlets := by simp
      length := by simp
      whole := by simp
      written := by simp }
  rw [deref_val] at hps
  step with hps as ⟨r, hw⟩
  cases r with
  | none =>
    obtain ⟨x, hx, hd⟩ := hw
    simp only [hn] at hd
    step with write_outlets_none
      ⟨alloc.vec.Vec.len definitions, alloc.vec.Vec.len scopes.scopes,
        alloc.vec.Vec.deref wb.bodies⟩ (alloc.vec.Vec.deref z.outlets) as ⟨r, hr⟩
    subst hr
    simp only [spec_ok]
    exact ⟨z, List.mem_of_getElem? hz, fun hwhole =>
      hd ⟨fun e he => hwhole.defaults x hx e he, hwhole.predicates x hx⟩⟩
  | some wp =>
    have hw : Parameters _ _ _ _ wp := hw
    have hos := write_outlets_spec ⟨z.bodies.val, wb.bodies.val, z.parameters.val.length⟩ wp
      ⟨alloc.vec.Vec.len definitions, alloc.vec.Vec.len scopes.scopes,
        alloc.vec.Vec.deref wb.bodies⟩ hplaced (hb.ok.later hw.before)
      (alloc.vec.Vec.deref z.outlets)
      ⟨List.prefix_refl _, rfl, rfl, hw.terms, rfl, by simp [hw.outlets], by simp,
        by simp [hw.outlets]⟩
    rw [deref_val] at hos
    step with hos as ⟨r, hw'⟩
    cases r with
    | none =>
      simp only [spec_ok]
      obtain ⟨x, hx, hbx⟩ := hw'
      simp only [hn] at hbx
      exact ⟨z, List.mem_of_getElem? hz, fun hwhole => hbx (hwhole.bodies x hx)⟩
    | some wo =>
      have hw' : Outlets _ _ _ _ wo := hw'
      simp only
      unfold ir.number.with_definition
      step as ⟨i1, hi1⟩
      have hprov := write_providers_spec ⟨z.bodies.val, wb.bodies.val, z.parameters.val.length⟩
        wo.terms i1 (alloc.vec.Vec.deref wb.bodies) hplaced
        (alloc.vec.Vec.deref z.providers) hw'.terms (hb.ok.later (hw.before.trans hw'.before))
      rw [deref_val] at hprov
      step with hprov as ⟨r, hv⟩
      cases r with
      | none =>
        simp only [spec_ok]
        obtain ⟨b, hbm, hbt⟩ := hv
        simp only [hn] at hbt
        exact ⟨z, List.mem_of_getElem? hz, fun hwhole => hbt (hwhole.providers b hbm)⟩
      | some wv =>
        have hv : Providers _ _ _ _ wv := hv
        simp only
        have hpre' : wp.terms.val <+: wv.terms.val := hw'.before.trans hv.before
        have hpre : terms.val <+: wv.terms.val := hb.before.trans (hw.before.trans hpre')
        have hle : first.val ≤ (alloc.vec.Vec.deref wv.terms).val.length := by
          rw [deref_val]
          exact hfirst.trans hpre.length_le
        obtain ⟨ops, hops⟩ := operators_from_spec (alloc.vec.Vec.deref wv.terms) first hle
        obtain ⟨apps, happs⟩ := applications_from_spec (alloc.vec.Vec.deref wv.terms) first hle
        simp only [hops, bind_ok]
        step with with_bodies_spec ⟨wo.scopes, wo.«variables»⟩ (alloc.vec.Vec.len definitions)
          (alloc.vec.Vec.deref ops) (alloc.vec.Vec.deref z.bodies)
          ⟨by rw [hw'.scopes]; exact hw.scopes, by rw [hw'.binders]; exact hw.binders⟩ as ⟨s3, hs3⟩
        simp only [happs, bind_ok]
        step as ⟨ds, hds⟩
        have hl1 : wo.parameters.val.length = z.parameters.val.length := by
          rw [hw'.parameters, hw.length]
        refine ⟨hstart.trans hpre, hv.terms, hs3.1, hs3.2, by simp [hds, hlen], ?_, ?_⟩
        · intro y hy
          rw [take_next hz, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hwhole y hy
          · have h1 := fun x hx => hw.whole x (by rw [List.take_length]; exact hx)
            have h2 := fun x hx => hw'.whole x (by rw [List.take_length]; exact hx)
            have h3 := fun x hx => hv.whole x (by rw [List.take_length]; exact hx)
            simp only [hn] at h1 h2 h3
            exact ⟨fun j body hbody => hb.whole j body
                (List.getElem?_eq_some_iff.mp hbody).1 hbody,
              fun x hx => (h1 x hx).1, fun x hx => (h1 x hx).2, h2, h3⟩
        · intro hsm p hpp j y z' D hy hz' hD
          rw [hds] at hy
          rcases snoc_cases hlen hy with ⟨_, hy⟩ | ⟨rfl, rfl⟩
          · exact hwritten (small_before hpre hsm) p (hpre.trans hpp) j y z' D hy hz' hD
          · rw [hz] at hz'
            cases hz'
            have hso := small_before hv.before hsm
            refine ⟨?_, ?_, ?_⟩
            · simp only [hl1]
              obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hD.providers
              refine List.forall₂_iff_get.mpr ⟨hv.length.trans hlen, fun i h1 h2 => ?_⟩
              have hi : i < z.providers.val.length := by omega
              obtain ⟨himp, hbody⟩ := hv.written hsm p hpp i (wv.providers.val[i])
                z.providers.val[i] (by simp) (by simp)
              obtain ⟨hl', ht'⟩ := hall i hi h2
              exact ⟨by simpa [himp] using hl', hbody _ ht'⟩
            · simp only [hl1]
              obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hD.parameters
              refine List.forall₂_iff_get.mpr ⟨hl1.trans hlen, fun i h1 h2 => ?_⟩
              have hi : i < z.parameters.val.length := by omega
              refine hw.written (small_before hpre' hsm) p (hpre'.trans hpp) i _
                z.parameters.val[i] _ ?_ ?_ (hall i hi h2)
              · rw [← hw'.parameters]; simp
              · simp
            · simp only [hl1]
              obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hD.results
              have hlo : wo.outlets.val.length = z.outlets.val.length := hw'.length
              refine List.forall₂_iff_get.mpr ⟨hlo.trans hlen, fun i h1 h2 => ?_⟩
              have hi : i < z.outlets.val.length := by omega
              obtain ⟨hlabel, hbody⟩ := hw'.written hso p (hv.before.trans hpp) i
                (wo.outlets.val[i]) z.outlets.val[i] (by simp) (by simp)
              obtain ⟨hl', ht'⟩ := hall i hi h2
              exact ⟨by simpa [hlabel] using hl', hbody _ ht'⟩

theorem write_definition_spec (start : alloc.vec.Vec Node) (list : List ir.tree.Definition) (i : Nat)
    (w : ir.number.Numbering) (z : ir.tree.Definition) (h : Definitions start list i w)
    (hz : list[i]? = some z) (hl : list.length ≤ Usize.max) :
    ir.number.write_definition w z ⦃ r => AllDefinitions start list (i + 1) r ⦄ := by
  unfold ir.number.write_definition
  obtain ⟨c1, hc1⟩ := capped_spec (alloc.vec.Vec.len w.scopes) 2#usize
  obtain ⟨c2, hc2⟩ := capped_spec c1 (alloc.vec.Vec.len z.parameters)
  simp only [hc1, hc2, bind_ok]
  have hb := write_bodies_spec z.parameters.val.length w.terms c2 (alloc.vec.Vec.deref z.bodies)
    h.terms
  rw [deref_val] at hb
  step with hb as ⟨r, hb⟩
  cases r with
  | none =>
    simp only [spec_ok]
    obtain ⟨j, body, hbody, ht⟩ := hb
    exact ⟨z, List.mem_of_getElem? hz, fun hwhole => ht (hwhole.operators j body hbody)⟩
  | some wb =>
    exact write_rest_spec start w.terms list i w.definitions ⟨w.scopes, w.«variables»⟩ wb
      (alloc.vec.Vec.len w.terms) z h.before ⟨h.scopes, h.binders⟩ h.length h.whole h.written hb
      (by simp) hz hl

theorem write_definitions_spec (start : alloc.vec.Vec Node) (w : ir.number.Numbering)
    (list : Slice ir.tree.Definition) (h : Definitions start list.val 0 w) :
    ir.number.write_definitions w list ⦃ r => AllDefinitions start list.val list.val.length r ⦄ := by
  unfold ir.number.write_definitions ir.number.write_definitions_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.number.Numbering × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllDefinitions start list.val q.2.val q.1)
  · rintro ⟨r, d⟩ ⟨hd, hr⟩
    simp only at hd hr ⊢
    unfold ir.number.write_definitions_loop.body
    simp only
    split_ifs with hc
    · have hlt : d.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      unfold ir.number.then_definition
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨d', hd'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_definition_spec start list.val d.val w z hr (by simp [hz, hlt])
          list.property as ⟨r', hr'⟩
        step as ⟨d', hd'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hd']
        exact hr'
    · simp only [spec_ok]
      have : d.val = list.val.length := by scalar_tac
      rw [← this]; exact hr
  · exact ⟨by simp, h⟩

/-- What `number` gives. -/
def Numbered (t : ir.tree.Program) : Option Program → Prop
  | some p => Whole t ∧ ∀ P, TreeProgram t P →
    p.terms.val.length ≤ planning.sizes.SIZE.val → WrittenProgram p P
  | none => ¬ Whole t

theorem number_after_spec (first : ir.number.WrittenImplicits) (t : ir.tree.Program)
    (h : Implicits t.implicits.val t.implicits.val.length first) :
    ir.number.number_after first t ⦃ r => Numbered t r ⦄ := by
  unfold ir.number.number_after
  obtain ⟨apps, happs⟩ := applications_from_spec (alloc.vec.Vec.deref first.terms) 0#usize
    (by simp)
  simp only [happs, bind_ok]
  step as ⟨scopes, hsc⟩
  step as ⟨vars, hvr⟩
  have hds := write_definitions_spec first.terms
    ⟨first.terms, scopes, vars, alloc.vec.Vec.new Definition⟩
    (alloc.vec.Vec.deref t.definitions)
    { before := List.prefix_refl _
      terms := h.terms
      scopes := by simp [ir.number.ROOM, hsc]
      binders := by simp [ir.number.ROOM, hvr]
      length := by simp
      whole := by simp
      written := by simp }
  rw [deref_val] at hds
  step with hds as ⟨r, hw⟩
  cases r with
  | none =>
    simp only [spec_ok]
    obtain ⟨z, hz, hd⟩ := hw
    exact fun hwhole => hd (hwhole.definitions z hz)
  | some w =>
    have hw : Definitions _ _ _ w := hw
    simp only
    unfold ir.number.written
    simp only [spec_ok]
    refine ⟨⟨fun z hz => h.whole z (by rw [List.take_length]; exact hz),
      fun z hz => hw.whole z (by rw [List.take_length]; exact hz)⟩, fun P hP hs => ?_⟩
    obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hP.definitions
    obtain ⟨hlen', hall'⟩ := List.forall₂_iff_get.mp hP.implicits
    refine ⟨hP.root, List.forall₂_iff_get.mpr ⟨h.length.trans hlen', fun i h1 h2 => ?_⟩,
      List.forall₂_iff_get.mpr ⟨hw.length.trans hlen, fun i h1 h2 => ?_⟩⟩
    · have hi : i < t.implicits.val.length := by omega
      exact h.written (small_before hw.before hs) _ hw.before i _ t.implicits.val[i] _ (by simp)
        (by simp) (hall' i hi h2)
    · have hi : i < t.definitions.val.length := by omega
      exact hw.written hs _ (List.prefix_refl _) i _ t.definitions.val[i] _ (by simp) (by simp)
        (hall i hi h2)

theorem number_spec (t : ir.tree.Program) : ir.number.number t ⦃ r => Numbered t r ⦄ := by
  unfold ir.number.number
  have hi := write_implicits_spec (alloc.vec.Vec.deref t.implicits)
  rw [deref_val] at hi
  step with hi as ⟨r, h⟩
  cases r with
  | none =>
    simp only [spec_ok]
    obtain ⟨z, hz, hd⟩ := h
    exact fun hwhole => hd (hwhole.implicits z hz)
  | some first => exact number_after_spec first t h

theorem definition_whole {t : ir.tree.Definition} {D : Meaning.Definition}
    (h : TreeDefinition t D) : DefinitionWhole t := by
  refine ⟨h.operators, fun z hz e he => ?_, fun z hz c hc => ?_, fun z hz => ?_, fun z hz => ?_⟩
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
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp h.providers
    exact tree_terms_trees (hall i hi (by omega)).2

theorem meaning_whole : MeaningWhole := fun t P h => by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp h.implicits
    exact tree_terms_trees (hall i hi (by omega))
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp h.definitions
    exact definition_whole (hall i hi (by omega))

theorem number_answers : NumberAnswers := fun t => by
  obtain ⟨r, hr, h⟩ := spec_imp_exists (number_spec t)
  cases r with
  | some p => exact .inl ⟨h.1, p, hr⟩
  | none => exact .inr ⟨h, hr⟩

theorem number_writes : NumberWrites := fun t p P hp hP hs => by
  obtain ⟨r, hr, h⟩ := spec_imp_exists (number_spec t)
  rw [hp] at hr
  obtain rfl : some p = r := by simpa using hr
  exact h.2 P hP hs

theorem tree_means : TreeMeans := by
  intro t p rk limits plan request answer P σ ht h hi ha hP hσ
  obtain ⟨-, -, hp, -, -⟩ := plan_accepts h
  have hsized : p.terms.val.length ≤ planning.sizes.SIZE.val := by
    simpa [planning.sizes.SIZE] using hp.size.terms
  exact eval_means p rk limits plan request answer P σ h hi ha (number_writes t p P ht hP hsized) hσ

end Lemma.Proofs
