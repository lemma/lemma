import Proofs.Analyses
import Proofs.Laws
import Proofs.Loops
import Proofs.Written
import Specification.Trees

/-! What numbering writes a tree down as (`core/src/ir/numbering.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open ir.program Specification

variable {ds : List ir.tree.Definition} {before n : Nat} {S : TreeSite}

/-! ## Copies -/

theorem usizes_clone (v : alloc.vec.Vec Usize) :
    alloc.vec.CloneVec.clone core.clone.CloneUsize v = ok v := vec_clone (fun _ => rfl) v

theorem points_clone (v : alloc.vec.Vec U32) :
    alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := vec_clone (fun _ => rfl) v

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
def Roomy (terms : alloc.vec.Vec Node) : Prop := terms.val.length ≤ ir.numbering.ROOM.val

theorem small_before {a b : alloc.vec.Vec Node} (h : a.val <+: b.val) (hb : Small b) : Small a :=
  Nat.le_trans h.length_le hb

@[step]
theorem added_spec {α : Type} (v : alloc.vec.Vec α) (a : α)
    (h : v.val.length ≤ ir.numbering.ROOM.val) :
    ir.numbering.added v a ⦃ r => v.val <+: r.val ∧ r.val.length ≤ ir.numbering.ROOM.val ∧
      (r.val.length ≤ planning.sizes.SIZE.val → r.val = v.val ++ [a]) ∧
      r.val.length ≤ v.val.length + 1 ⦄ := by
  unfold ir.numbering.added
  simp only [ir.numbering.ROOM, planning.sizes.SIZE] at *
  split_ifs with hc
  · step as ⟨r, hr⟩
    refine ⟨hr ▸ List.prefix_append _ _, by simp [hr]; scalar_tac, fun _ => hr, by simp [hr]⟩
  · simp only [spec_ok]
    exact ⟨List.prefix_refl _, h, fun hs => by scalar_tac, by omega⟩

@[step]
theorem push_spec (terms : alloc.vec.Vec Node) (scope : Usize) (ty : Ty) (term : Term)
    (h : Roomy terms) : ir.numbering.push terms scope ty term ⦃ w =>
      terms.val <+: w.terms.val ∧ Roomy w.terms ∧
      (Small w.terms → w.terms.val.length = terms.val.length + 1 ∧
        ∃ node, w.terms.val[w.place.val]? = some node ∧ node.term = term) ⦄ := by
  unfold ir.numbering.push
  simp only [ty_clone]
  unfold Roomy at h
  step as ⟨r, hp, hr, hs⟩
  refine ⟨hp, hr, ?_⟩
  intro hsm
  refine ⟨by simp [hs hsm], ⟨scope, ty, term⟩, ?_, rfl⟩
  simp [hs hsm]

theorem at_prefix {α : Type} {a b : List α} (h : a <+: b) {i : Nat} {x : α}
    (hi : a[i]? = some x) : b[i]? = some x := by
  obtain ⟨c, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
  exact hi


/-! ## Postfix -/

theorem trees_snoc {ts : List ir.tree.Term} {t : ir.tree.Term} {k : Nat}
    (h : Trees ds before n (ts ++ [t]) k) :
    ∃ j, k = j + 1 ∧ Trees ds before n ts (j + partCount t.form) ∧ Refers ds before n t.form := by
  generalize hl : ts ++ [t] = l at h
  cases h with
  | nil => simp at hl
  | term hf h =>
    obtain ⟨rfl, h2⟩ := List.append_inj' hl rfl
    cases h2
    exact ⟨_, rfl, h, hf⟩

theorem trees_unique {ts : List ir.tree.Term} {j k : Nat} (h : Trees ds before n ts j)
    (h' : Trees ds before n ts k) : j = k := by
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
    (h : Trees ds before n (ts ++ more) k) : ∃ j, Trees ds before n ts j := by
  induction more using List.reverseRecOn generalizing k with
  | nil => exact ⟨k, by simpa using h⟩
  | append_singleton more t ih =>
    rw [← List.append_assoc] at h
    obtain ⟨j, -, hj, -⟩ := trees_snoc h
    exact ih hj

/-- The arguments without a literal. -/
theorem open_arguments {xs : List ir.tree.Argument} {args : List (Nat × Bool × Meaning.Term)}
    (h : xs.map (fun x => (x.parameter.val, x.literal.isSome)) =
      args.map (fun a => (a.1, a.2.1))) :
    xs.countP (·.literal.isNone) = (args.filter fun a => !a.2.1).length := by
  have := congrArg (List.countP fun y : Nat × Bool => !y.2) h
  rw [List.countP_map, List.countP_map] at this
  rw [← List.countP_eq_length_filter]
  simpa [Function.comp_def] using this

theorem composes_count {f : ir.tree.Form} {parts : List Meaning.Term}
    {T : Meaning.Term} (h : Composes S f parts T) : parts.length = partCount f := by
  cases h with
  | primitive h => simp [partCount, h]
  | junction h => simp [partCount, h]
  | list h => simp [partCount, h]
  | keep h => simp [partCount, h]
  | quantity h => simp [partCount, h]
  | owned h => simp [partCount, h]
  | fresh _ h h' => simp [partCount, h, h']
  | freshOwned _ h h' => simp [partCount, h, h']
  | total h => simp [partCount, h]
  | totalOwned h => simp [partCount, h]
  | apply h h' =>
    have h2 := congrArg List.length h'
    simp only [List.length_map] at h2
    simp [partCount, open_arguments h, h2]
  | choose h => simp [partCount, h, List.length_flatMap, Nat.add_comm, Nat.mul_comm]
  | _ => simp [partCount]

theorem tree_terms_snoc {ts : List ir.tree.Term} {t : ir.tree.Term}
    {Ts : List Meaning.Term} (h : TreeTerms S (ts ++ [t]) Ts) : ∃ others parts T,
    Ts = others ++ [T] ∧ TreeTerms S ts (others ++ parts) ∧
    Composes S t.form parts T := by
  generalize hl : ts ++ [t] = l at h
  cases h with
  | nil => simp at hl
  | term h hc =>
    obtain ⟨rfl, h2⟩ := List.append_inj' hl rfl
    cases h2
    exact ⟨_, _, _, rfl, h, hc⟩

theorem composes_refers {f : ir.tree.Form} {parts : List Meaning.Term}
    {T : Meaning.Term} (h : Composes S f parts T) :
    Refers S.definitions S.before S.bodies.length f := by
  cases h with
  | each hb => exact (List.getElem?_eq_some_iff.mp hb).1
  | total _ hb => exact (List.getElem?_eq_some_iff.mp hb).1
  | totalOwned _ hb => exact (List.getElem?_eq_some_iff.mp hb).1
  | apply _ _ hr => exact hr
  | _ => trivial

theorem tree_terms_trees {ts : List ir.tree.Term} {Ts : List Meaning.Term}
    (h : TreeTerms S ts Ts) : Trees S.definitions S.before S.bodies.length ts Ts.length := by
  induction h using TreeTerms.rec (motive_1 := fun _ _ _ _ _ => True) with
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

/-- Arguments are the same when their parameters, the parts and the literal arguments are. -/
theorem arguments_unique : ∀ {xs ys : List (Nat × Bool × Meaning.Term)},
    xs.map (fun a => (a.1, a.2.1)) = ys.map (fun a => (a.1, a.2.1)) →
    (xs.filter fun a => !a.2.1).map (·.2.2) = (ys.filter fun a => !a.2.1).map (·.2.2) →
    (∀ (i : Nat) (a b : Nat × Bool × Meaning.Term), xs[i]? = some a → ys[i]? = some b →
      a.2.1 = true → a.2.2 = b.2.2) → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | (x, l, t) :: xs, (y, l', t') :: ys, h1, h2, h3 => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h1
    obtain ⟨⟨rfl, rfl⟩, h1⟩ := h1
    have hr := fun i a b => h3 (i + 1) a b
    simp only [List.getElem?_cons_succ] at hr
    cases l with
    | true =>
      have h0 := h3 0 _ _ rfl rfl rfl
      simp only at h0
      simp only [List.filter_cons, Bool.not_true, Bool.false_eq_true, ite_false] at h2
      rw [h0, arguments_unique h1 h2 hr]
    | false =>
      simp only [List.filter_cons, Bool.not_false, ite_true, List.map_cons, List.cons.injEq] at h2
      rw [h2.1, arguments_unique h1 h2.2 hr]

/-- The body of an operator is one term at most, and so is a literal argument. -/
structure OneBody (S : TreeSite) (f : ir.tree.Form) (T : Meaning.Term) : Prop where
  each : ∀ op op' (b : Usize) body e T0, f = .Each op b → T = .each op' e T0 →
    S.bodies[b.val]? = some body → ∀ T1, TreeTerms S body.terms.val [T1] → T0 = T1
  sum : ∀ (s : ir.tree.Sum) F ω body e T0, f = .Sum s → T = .total F ω e T0 →
    S.bodies[s.body.val]? = some body → ∀ T1, TreeTerms S body.terms.val [T1] → T0 = T1
  literal : ∀ g n xs gs args providers, f = .Apply ⟨g, n, xs, gs⟩ →
    T = .apply g.val n.val args providers →
    ∀ (i : Nat) (x : ir.tree.Argument) (a : Nat × Bool × Meaning.Term) (k : Usize)
      (d : ir.tree.Definition) (l : ir.tree.Literal), xs.val[i]? = some x → args[i]? = some a →
      x.literal = some k → S.definitions[g.val]? = some d → d.literals.val[k.val]? = some l →
      ∀ T1, TreeTerms (siteOf S.definitions g.val d) l.terms.val [T1] → a.2.2 = T1

theorem composes_unique {f : ir.tree.Form} {parts : List Meaning.Term} {T T' : Meaning.Term}
    (h : Composes S f parts T) (h' : Composes S f parts T') (hb : OneBody S f T) : T = T' := by
  generalize hf : f = f' at h'
  generalize hp : parts = parts' at h'
  cases h with
  | boolean => cases h' <;> cases hf; rfl
  | number => cases h' <;> cases hf; rfl
  | ratio => cases h' <;> cases hf; rfl
  | text => cases h' <;> cases hf; rfl
  | date => cases h' <;> cases hf; rfl
  | time => cases h' <;> cases hf; rfl
  | instant => cases h' <;> cases hf; rfl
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
      rw [hp, tree_list_unique hop hop', hb.each _ _ _ _ _ _ rfl rfl hbody _ hT']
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
  | quantity h =>
    cases h' with
    | quantity _ => cases hf; rfl
    | owned h2 => cases hf; rw [h] at h2; cases h2
    | _ => cases hf
  | owned h =>
    cases h' with
    | quantity h2 => cases hf; rw [h] at h2; cases h2
    | owned _ =>
      cases hf
      simp only [List.cons.injEq, and_true] at hp
      rw [hp]
    | _ => cases hf
  | magnitude =>
    cases h' <;> cases hf
    simp only [List.cons.injEq, and_true] at hp
    rw [hp]
  | keep _ =>
    cases h' <;> simp only [ir.tree.Form.Keep.injEq, reduceCtorEq] at hf
    rw [written_operator_injective hf.1, hf.2.2, hp]
  | fresh ho _ h =>
    cases h' with
    | fresh ho2 _ _ =>
      cases hf
      rw [written_operator_injective (ho.symm.trans ho2), hp]
    | freshOwned _ _ h2 => cases hf; rw [h] at h2; cases h2
    | _ => cases hf
  | freshOwned ho _ h =>
    cases h' with
    | fresh _ _ h2 => cases hf; rw [h] at h2; cases h2
    | freshOwned ho2 _ _ =>
      cases hf
      simp only [List.cons.injEq] at hp
      rw [written_operator_injective (ho.symm.trans ho2), hp.1, hp.2]
    | _ => cases hf
  | total h hbody hT =>
    cases h' with
    | total _ hbody' hT' =>
      cases hf
      simp only [List.cons.injEq, and_true] at hp
      rw [hbody] at hbody'
      obtain rfl := Option.some.inj hbody'
      rw [hp, hb.sum _ _ _ _ _ _ rfl rfl hbody _ hT']
    | totalOwned h2 _ _ => cases hf; rw [h] at h2; cases h2
    | _ => cases hf
  | totalOwned h hbody hT =>
    cases h' with
    | total h2 _ _ => cases hf; rw [h] at h2; cases h2
    | totalOwned _ hbody' hT' =>
      cases hf
      simp only [List.cons.injEq, and_true] at hp
      rw [hbody] at hbody'
      obtain rfl := Option.some.inj hbody'
      rw [hp.1, hp.2, hb.sum _ _ _ _ _ _ rfl rfl hbody _ hT']
    | _ => cases hf
  | self => cases h' <;> cases hf; rfl
  | project =>
    cases h' <;> cases hf
    simp only [List.cons.injEq, and_true] at hp
    rw [hp]
  | implicit => cases h' <;> cases hf; rfl
  | apply hps hgs hr hl =>
    cases h' with
    | apply hps' hgs' hr' hl' =>
      cases hf
      have h1 := hps.symm.trans hps'
      have hc := (open_arguments hps).symm.trans (open_arguments hps')
      obtain ⟨h3, h4⟩ := List.append_inj hp (by simpa using hc)
      rw [pairs_injective (hgs.symm.trans hgs') h4, arguments_unique h1 h3 ?_]
      intro i a b ha hb' hlit
      have hx := congrArg (fun l => l[i]?) hps
      simp only [List.getElem?_map, ha, Option.map_some] at hx
      obtain ⟨x, hxi, hxa⟩ := Option.map_eq_some_iff.mp hx
      simp only [Prod.mk.injEq] at hxa
      rw [hlit] at hxa
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hxa.2
      obtain ⟨-, d, hd, hkd⟩ := hr x (List.mem_of_getElem? hxi) k hk
      have hkl := List.getElem?_eq_getElem hkd
      exact hb.literal _ _ _ _ _ _ rfl rfl i x a k d _ hxi ha hk hd hkl _
        (hl' i x b k d _ hxi hb' hk hd hkl)
    | _ => cases hf

theorem trees_of_one : TreesUnique := by
  intro S ts Ts Ts' h
  induction h using TreeTerms.rec (motive_1 := fun S f _ T _ => OneBody S f T)
    generalizing Ts' with
  | nil =>
    intro h'
    generalize hl : ([] : List ir.tree.Term) = l at h'
    cases h' with
    | nil => rfl
    | term => simp at hl
  | term _ hc ih ihc =>
    intro h'
    obtain ⟨others, parts, T, rfl, h1, h2⟩ := tree_terms_snoc h'
    have he := ih _ h1
    obtain ⟨rfl, rfl⟩ := List.append_inj' he
      ((composes_count hc).trans (composes_count h2).symm)
    rw [composes_unique hc h2 ihc]
  | each hbody _ _ ih =>
    refine ⟨fun op op' b body e T0 hf hT hb T1 h1 => ?_, fun s _ _ _ _ _ hf => (by cases hf),
      fun _ _ _ _ _ _ hf => (by cases hf)⟩
    cases hf
    cases hT
    rw [hbody] at hb
    obtain rfl := Option.some.inj hb
    simpa using ih _ h1
  | total _ hbody _ ih =>
    refine ⟨fun op op' b body e T0 hf => (by cases hf), fun s _ _ _ _ _ hf hT hb T1 h1 => ?_,
      fun _ _ _ _ _ _ hf => (by cases hf)⟩
    cases hf
    cases hT
    rw [hbody] at hb
    obtain rfl := Option.some.inj hb
    simpa using ih _ h1
  | totalOwned _ hbody _ ih =>
    refine ⟨fun op op' b body e T0 hf => (by cases hf), fun s _ _ _ _ _ hf hT hb T1 h1 => ?_,
      fun _ _ _ _ _ _ hf => (by cases hf)⟩
    cases hf
    cases hT
    rw [hbody] at hb
    obtain rfl := Option.some.inj hb
    simpa using ih _ h1
  | apply _ _ _ _ ih =>
    refine ⟨fun _ _ _ _ _ _ hf => (by cases hf), fun _ _ _ _ _ _ hf => (by cases hf),
      fun g n xs gs args providers hf hT i x a k d l hx ha hk hd hl T1 h1 => ?_⟩
    cases hf
    cases hT
    simpa using ih i x a k d l hx ha hk hd hl _ h1
  | _ => exact ⟨fun _ _ _ _ _ _ hf => (by cases hf), fun _ _ _ _ _ _ hf => (by cases hf),
      fun _ _ _ _ _ _ hf => (by cases hf)⟩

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

/-- A program has these terms, and more, and definitions with the parameters of these. -/
structure Continues (ds : List ir.tree.Definition) (terms : alloc.vec.Vec Node) (p : Program) :
    Prop where
  terms : terms.val <+: p.terms.val
  counts : ∀ (j : Nat) y z, p.definitions.val[j]? = some y → ds[j]? = some z →
    y.parameters.val.length = z.parameters.val.length

theorem Continues.earlier {terms terms' : alloc.vec.Vec Node} {p : Program}
    (h : Continues ds terms' p) (hp : terms.val <+: terms'.val) : Continues ds terms p :=
  ⟨hp.trans h.terms, h.counts⟩

/-- What terms are written in: where they are in their tree, where those bodies are that are
written, and where the literal arguments of the definitions before theirs are. -/
structure Context where
  site : TreeSite
  placed : List ir.numbering.Placed
  literals : List (alloc.vec.Vec Usize)

/-- Terms are so many trees, with the bodies that are written. -/
abbrev Context.Trees (K : Context) (ts : List ir.tree.Term) (k : Nat) : Prop :=
  Specification.Trees K.site.definitions K.site.before K.placed.length ts k

/-- The program knows what terms are written in. -/
structure Knows (K : Context) (known : ir.numbering.Known) : Prop where
  bodies : known.bodies.val = K.placed
  literals : known.literals.val = K.literals

/-- The literal arguments of the first definitions are written, among the terms. -/
structure LiteralsOk (ds : List ir.tree.Definition) (before : Nat)
    (literals : List (alloc.vec.Vec Usize)) (terms : alloc.vec.Vec Node) : Prop where
  length : literals.length = before
  counts : ∀ (f : Nat) ps, literals[f]? = some ps → ∃ d, ds[f]? = some d ∧
    ps.val.length = d.literals.val.length
  written : Small terms → ∀ (f : Nat) ps d (k : Nat) e l, literals[f]? = some ps →
    ds[f]? = some d → ps.val[k]? = some e → d.literals.val[k]? = some l →
    ∀ T, TreeTerm (siteOf ds f d) l.terms.val T → ∀ p : Program, Continues ds terms p →
    WrittenTerm p d.parameters.val.length e T

theorem LiteralsOk.later {literals : List (alloc.vec.Vec Usize)}
    {terms terms' : alloc.vec.Vec Node} (h : LiteralsOk ds before literals terms)
    (hp : terms.val <+: terms'.val) : LiteralsOk ds before literals terms' :=
  ⟨h.length, h.counts, fun hs f ps d k e l h1 h2 h3 h4 T hT p hpre =>
    h.written (small_before hp hs) f ps d k e l h1 h2 h3 h4 T hT p (hpre.earlier hp)⟩

/-- The literal arguments exist that are written. -/
theorem LiteralsOk.exists {literals : List (alloc.vec.Vec Usize)} {terms : alloc.vec.Vec Node}
    (h : LiteralsOk ds before literals terms) (f k : Nat) :
    LiteralAt ds before f k ↔ ∃ ps, literals[f]? = some ps ∧ k < ps.val.length := by
  constructor
  · rintro ⟨hf, d, hd, hk⟩
    have hp := List.getElem?_eq_getElem (l := literals) (i := f) (by rw [h.length]; exact hf)
    obtain ⟨d', hd', hl⟩ := h.counts f _ hp
    rw [hd] at hd'
    obtain rfl := Option.some.inj hd'
    exact ⟨_, hp, by omega⟩
  · rintro ⟨ps, hp, hk⟩
    obtain ⟨d, hd, hl⟩ := h.counts f ps hp
    exact ⟨by rw [← h.length]; exact (List.getElem?_eq_some_iff.mp hp).1, d, hd, by omega⟩

/-- What terms are written in is written, among the terms. -/
structure BodiesOk (K : Context) (terms : alloc.vec.Vec Node) : Prop where
  le : K.placed.length ≤ K.site.bodies.length
  written : Small terms → ∀ (b : Nat) pl body, K.placed[b]? = some pl →
    K.site.bodies[b]? = some body → ∀ T, TreeTerm K.site body.terms.val T → ∀ p : Program,
    Continues K.site.definitions terms p → WrittenTerm p K.site.count pl.place T
  literals : LiteralsOk K.site.definitions K.site.before K.literals terms

theorem BodiesOk.later {K : Context} {terms terms' : alloc.vec.Vec Node} (h : BodiesOk K terms)
    (hp : terms.val <+: terms'.val) : BodiesOk K terms' :=
  ⟨h.le, fun hs b pl body hb hbody T hT p hpre =>
    h.written (small_before hp hs) b pl body hb hbody T hT p (hpre.earlier hp),
    h.literals.later hp⟩

/-- What is pending after these terms, from any terms written before. -/
structure After (K : Context) (start : alloc.vec.Vec Node) (ts : List ir.tree.Term)
    (w : ir.numbering.Pending) : Prop where
  before : start.val <+: w.terms.val
  roomy : Roomy w.terms
  bodies : BodiesOk K w.terms
  height : w.height.val ≤ w.places.val.length
  length : w.places.val.length ≤ ts.length
  trees : K.Trees ts w.height.val
  grows : Small w.terms → start.val.length + ts.length ≤ w.terms.val.length
  written : Small w.terms → ∀ Ts, TreeTerms K.site ts Ts → ∀ p : Program,
    Continues K.site.definitions w.terms p →
    List.Forall₂ (WrittenTerm p K.site.count) (w.places.val.take w.height.val) Ts

@[step]
theorem put_spec (places : alloc.vec.Vec Usize) (height place : Usize)
    (hh : height.val ≤ places.val.length) (hmax : places.val.length < Usize.max) :
    ir.numbering.put places height place ⦃ r =>
      r.val.take (height.val + 1) = places.val.take height.val ++ [place] ∧
      height.val + 1 ≤ r.val.length ∧ r.val.length ≤ places.val.length + 1 ⦄ := by
  unfold ir.numbering.put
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
    Option ir.numbering.Pending → Prop
  | some w => After K start (ts ++ [t]) w
  | none => ∀ k, ¬ K.Trees (ts ++ [t]) k

theorem put_term_spec {K : Context} {start : alloc.vec.Vec Node} {ts : List ir.tree.Term}
    {w : ir.numbering.Pending} (h : After K start ts w) (t : ir.tree.Term) (height : Usize)
    (term : Term) (hh : height.val + partCount t.form = w.height.val)
    (href : Refers K.site.definitions K.site.before K.placed.length t.form)
    (hmax : ts.length < Usize.max)
    (hw : ∀ p : Program, Small w.terms → Continues K.site.definitions w.terms p →
      ∀ parts T, Composes K.site t.form parts T →
      List.Forall₂ (WrittenTerm p K.site.count)
        ((w.places.val.take w.height.val).drop height.val) parts →
      ∀ (e : Usize) node, p.terms.val[e.val]? = some node → node.term = term →
        WrittenTerm p K.site.count e T) :
    ir.numbering.put_term w height t.ty term ⦃ r => Next K start ts t r ⦄ := by
  have h1 := h.height
  have h2 := h.length
  have h3 := h.roomy
  unfold ir.numbering.put_term
  step as ⟨n, hp, hr, hn⟩
  step as ⟨places, htake, hle, hlen⟩
  step as ⟨height', hh'⟩
  refine ⟨h.before.trans hp, hr, h.bodies.later hp, by simp only; omega, by simp; omega, ?_, ?_, ?_⟩
  · simp only [hh']
    exact .term href (by rw [hh]; exact h.trees)
  · intro hs
    have hg1 := h.grows (small_before hp hs)
    have hg2 : n.terms.val.length = w.terms.val.length + 1 := (hn hs).1
    simp only [List.length_append, List.length_singleton]
    omega
  · intro hs Ts hTs p hpre
    obtain ⟨others, parts, T, rfl, hb, hc⟩ := tree_terms_snoc hTs
    have hall := h.written (small_before hp hs) _ hb p (hpre.earlier hp)
    obtain ⟨-, node, hnode, hterm⟩ := hn hs
    have hcount := composes_count hc
    have hlb : others.length = height.val := by
      have := hall.length_eq
      rw [List.length_take, List.length_append] at this
      omega
    have e1 : (others ++ parts).take height.val = others := by rw [← hlb]; exact List.take_left
    have e2 : (others ++ parts).drop height.val = parts := by rw [← hlb]; exact List.drop_left
    have e3 : (w.places.val.take w.height.val).take height.val = w.places.val.take height.val := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hfirst := List.forall₂_take height.val hall
    have hrest := List.forall₂_drop height.val hall
    rw [e1, e3] at hfirst
    rw [e2] at hrest
    simp only [hh', htake]
    exact List.rel_append (R := WrittenTerm p K.site.count) hfirst
      (.cons (hw p (small_before hp hs) (hpre.earlier hp) parts T hc hrest _ node
        (at_prefix hpre.terms hnode) hterm) .nil)

theorem no_parts {K : Context} {start : alloc.vec.Vec Node} {ts : List ir.tree.Term}
    {w : ir.numbering.Pending} (h : After K start ts w) (t : ir.tree.Term)
    (hn : w.height.val < partCount t.form) : Next K start ts t none := by
  intro k hk
  obtain ⟨j, -, hj, -⟩ := trees_snoc hk
  have := trees_unique h.trees hj
  omega

theorem between_spec (places : Slice Usize) (low high : Usize) (hl : low.val ≤ high.val)
    (hh : high.val ≤ places.val.length) :
    ir.numbering.between places low high ⦃ r =>
      r.val = (places.val.take high.val).drop low.val ⦄ := by
  unfold ir.numbering.between ir.numbering.between_loop
  have hmax := places.property
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => high.val - q.2.val)
    (inv := fun q => low.val ≤ q.2.val ∧ q.2.val ≤ high.val ∧
      q.1.val = (places.val.take q.2.val).drop low.val)
  · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold ir.numbering.between_loop.body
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
    ir.numbering.branches places low count ⦃ r => r.val.length = count.val ∧
      ∀ (i : Nat) b, r.val[i]? = some b → places.val[low.val + 2 * i]? = some b.condition ∧
        places.val[low.val + 2 * i + 1]? = some b.body ⦄ := by
  unfold ir.numbering.branches ir.numbering.branches_loop
  have hmax := places.property
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Branch × Usize) => count.val - q.2.val)
    (inv := fun q => q.2.val ≤ count.val ∧ q.1.val.length = q.2.val ∧
      ∀ (i : Nat) b, q.1.val[i]? = some b → places.val[low.val + 2 * i]? = some b.condition ∧
        places.val[low.val + 2 * i + 1]? = some b.body)
  · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold ir.numbering.branches_loop.body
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

/-- Where a literal argument is, if it is written. -/
theorem literal_at_spec (literals : Slice (alloc.vec.Vec Usize)) (f k : Usize) :
    ir.numbering.literal_at literals f k ⦃ r => match r with
      | some e => ∃ ps, literals.val[f.val]? = some ps ∧ ps.val[k.val]? = some e
      | none => ¬ ∃ ps, literals.val[f.val]? = some ps ∧ k.val < ps.val.length ⦄ := by
  unfold ir.numbering.literal_at
  simp only
  split_ifs with hf
  · have hlt : f.val < literals.val.length := by scalar_tac
    step as ⟨ps, hps⟩
    have hat : literals.val[f.val]? = some ps := by rw [hps]; exact List.getElem?_eq_getElem _
    split_ifs with hk
    · step as ⟨e, he⟩
      exact ⟨ps, hat, by rw [he]; exact List.getElem?_eq_getElem _⟩
    · simp only [spec_ok]
      rintro ⟨ps', hps', hk'⟩
      rw [hat] at hps'
      obtain rfl := Option.some.inj hps'
      scalar_tac
  · simp only [spec_ok]
    rintro ⟨ps, hps, -⟩
    have := (List.getElem?_eq_some_iff.mp hps).1
    scalar_tac

/-- The first arguments of an application, bound to places. -/
structure BoundTo (places : List Usize) (low : Nat) (literals : List (alloc.vec.Vec Usize)) (f : Nat)
    (xs : List ir.tree.Argument) (m : Nat) (b : ir.numbering.Bound) : Prop where
  length : b.arguments.val.length = m
  next : b.next.val = low + (xs.take m).countP (·.literal.isNone)
  part : ∀ (i : Nat) c x, b.arguments.val[i]? = some c → xs[i]? = some x →
    c.parameter = x.parameter ∧ c.literal = x.literal.isSome
  place : ∀ (i : Nat) c x, b.arguments.val[i]? = some c → xs[i]? = some x → x.literal = none →
    places[low + (xs.take i).countP (·.literal.isNone)]? = some c.term
  literal : ∀ (i : Nat) c x k, b.arguments.val[i]? = some c → xs[i]? = some x →
    x.literal = some k → ∃ ps, literals[f]? = some ps ∧ ps.val[k.val]? = some c.term

/-- What binding the first arguments gives. -/
def BindsFirst (places : List Usize) (low : Nat) (literals : List (alloc.vec.Vec Usize)) (f : Nat)
    (xs : List ir.tree.Argument) (m : Nat) : Option ir.numbering.Bound → Prop
  | some b => BoundTo places low literals f xs m b
  | none => ∃ x ∈ xs, ∃ k, x.literal = some k ∧
      ¬ ∃ ps, literals[f]? = some ps ∧ k.val < ps.val.length

theorem bind_argument_spec (places : Slice Usize) (low : Nat)
    (literals : Slice (alloc.vec.Vec Usize)) (f : Usize) (xs : List ir.tree.Argument) (m : Nat) (b : ir.numbering.Bound) (x : ir.tree.Argument)
    (hx : xs[m]? = some x) (hmax : xs.length ≤ Usize.max)
    (hroom : low + xs.countP (·.literal.isNone) ≤ places.val.length)
    (h : BoundTo places.val low literals.val f.val xs m b) :
    ir.numbering.bind b places literals f x ⦃ r =>
      BindsFirst places.val low literals.val f.val xs (m + 1) r ⦄ := by
  have hm : m < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  have hlen := h.length
  have hnext := h.next
  have hcount : (xs.take (m + 1)).countP (·.literal.isNone) ≤ xs.countP (·.literal.isNone) :=
    (List.take_sublist _ _).countP_le
  rw [take_next hx, List.countP_append, List.countP_singleton] at hcount
  unfold ir.numbering.bind
  cases hl : x.literal with
  | none =>
    simp only [hl, Option.isNone_none, ite_true] at hcount ⊢
    unfold ir.numbering.bind_part
    have hlt : b.next.val < places.val.length := by omega
    step as ⟨e, he⟩
    step with pushed_spec b.arguments ⟨x.parameter, e, false⟩ (by omega) as ⟨v, hv⟩
    step as ⟨n, hn⟩
    refine ⟨by simp [hv, hlen], ?_, ?_, ?_, ?_⟩
    · rw [take_next hx, List.countP_append, List.countP_singleton]
      simp only [hl, Option.isNone_none, ite_true]
      omega
    · intro i c y hc hy
      simp only [hv] at hc
      rcases snoc_cases hlen hc with ⟨_, hc⟩ | ⟨rfl, rfl⟩
      · exact h.part i c y hc hy
      · rw [hx] at hy
        obtain rfl := Option.some.inj hy
        exact ⟨rfl, by simp [hl]⟩
    · intro i c y hc hy hn'
      simp only [hv] at hc
      rcases snoc_cases hlen hc with ⟨_, hc⟩ | ⟨rfl, rfl⟩
      · exact h.place i c y hc hy hn'
      · rw [← hnext, he]
        exact List.getElem?_eq_getElem _
    · intro i c y k hc hy hk
      simp only [hv] at hc
      rcases snoc_cases hlen hc with ⟨_, hc⟩ | ⟨rfl, rfl⟩
      · exact h.literal i c y k hc hy hk
      · rw [hx] at hy
        obtain rfl := Option.some.inj hy
        rw [hl] at hk
        cases hk
  | some k =>
    simp only
    step with literal_at_spec literals f k as ⟨r, hr⟩
    unfold ir.numbering.bind_literal
    cases r with
    | none =>
      simp only [spec_ok]
      exact ⟨x, List.mem_of_getElem? hx, k, hl, hr⟩
    | some e =>
      simp only
      step with pushed_spec b.arguments ⟨x.parameter, e, true⟩ (by omega) as ⟨v, hv⟩
      refine ⟨by simp [hv, hlen], ?_, ?_, ?_, ?_⟩
      · rw [take_next hx, List.countP_append, List.countP_singleton]
        simp [hl, hnext]
      · intro i c y hc hy
        simp only [hv] at hc
        rcases snoc_cases hlen hc with ⟨_, hc⟩ | ⟨rfl, rfl⟩
        · exact h.part i c y hc hy
        · rw [hx] at hy
          obtain rfl := Option.some.inj hy
          exact ⟨rfl, by simp [hl]⟩
      · intro i c y hc hy hn'
        simp only [hv] at hc
        rcases snoc_cases hlen hc with ⟨_, hc⟩ | ⟨rfl, rfl⟩
        · exact h.place i c y hc hy hn'
        · rw [hx] at hy
          obtain rfl := Option.some.inj hy
          rw [hl] at hn'
          cases hn'
      · intro i c y k' hc hy hk
        simp only [hv] at hc
        rcases snoc_cases hlen hc with ⟨_, hc⟩ | ⟨rfl, rfl⟩
        · exact h.literal i c y k' hc hy hk
        · rw [hx] at hy
          obtain rfl := Option.some.inj hy
          rw [hl] at hk
          obtain rfl := Option.some.inj hk
          exact hr

theorem arguments_spec (places : Slice Usize) (low : Usize)
    (literals : Slice (alloc.vec.Vec Usize)) (a : ir.tree.Application)
    (hroom : low.val + a.arguments.val.countP (·.literal.isNone) ≤ places.val.length) :
    ir.numbering.arguments places low literals a ⦃ r =>
      BindsFirst places.val low.val literals.val a.definition.val a.arguments.val
        a.arguments.val.length r ⦄ := by
  unfold ir.numbering.arguments ir.numbering.arguments_loop
  have hmax := a.arguments.property
  apply loop.spec_decr_nat
    (measure := fun (q : Option ir.numbering.Bound × Usize) => a.arguments.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ a.arguments.val.length ∧
      BindsFirst places.val low.val literals.val a.definition.val a.arguments.val q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.arguments_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < a.arguments.val.length := by scalar_tac
      step as ⟨x, hx⟩
      unfold ir.numbering.then_bind
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some b =>
        simp only
        step with bind_argument_spec places low.val literals a.definition a.arguments.val i.val b x
          (by rw [hx]; exact List.getElem?_eq_getElem _) hmax hroom hr as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi']
        exact hr'
    · simp only [spec_ok]
      have : i.val = a.arguments.val.length := by scalar_tac
      rw [← this]; exact hr
  · exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- The element of a list among those that are kept. -/
theorem filter_at {α : Type} (f : α → Bool) : ∀ (l : List α) (i : Nat) (a : α), l[i]? = some a →
    f a = true → (l.filter f)[(l.take i).countP f]? = some a
  | [], i, a, h, _ => by simp at h
  | x :: l, 0, a, h, hf => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [hf]
  | x :: l, i + 1, a, h, hf => by
    simp only [List.getElem?_cons_succ] at h
    have ih := filter_at f l i a h hf
    cases hx : f x with
    | true => simp [hx, ih]
    | false => simp [hx, ih]

/-- So many of the first arguments have no literal. -/
theorem open_before {xs : List ir.tree.Argument} {args : List (Nat × Bool × Meaning.Term)}
    (h : xs.map (fun x => (x.parameter.val, x.literal.isSome)) =
      args.map (fun a => (a.1, a.2.1))) (i : Nat) :
    (xs.take i).countP (·.literal.isNone) = (args.take i).countP fun a => !a.2.1 := by
  have h' : (xs.take i).map (fun x => (x.parameter.val, x.literal.isSome)) =
      (args.take i).map (fun a => (a.1, a.2.1)) := by
    rw [List.map_take, h, List.map_take]
  rw [open_arguments h', List.countP_eq_length_filter]

theorem providers_spec (places : Slice Usize) (low : Usize) (implicits : Slice Usize)
    (h : low.val + implicits.val.length ≤ places.val.length) :
    ir.numbering.providers places low implicits ⦃ r => r.val.length = implicits.val.length ∧
      ∀ (i : Nat) b, r.val[i]? = some b → implicits.val[i]? = some b.implicit ∧
        places.val[low.val + i]? = some b.term ⦄ := by
  unfold ir.numbering.providers ir.numbering.providers_loop
  have hmax := places.property
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Provider × Usize) => implicits.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ implicits.val.length ∧ q.1.val.length = q.2.val ∧
      ∀ (i : Nat) b, q.1.val[i]? = some b → implicits.val[i]? = some b.implicit ∧
        places.val[low.val + i]? = some b.term)
  · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold ir.numbering.providers_loop.body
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

theorem parts_in_spec (xs : Slice ir.tree.Argument) :
    ir.numbering.parts_in xs ⦃ r => r.val = xs.val.countP (·.literal.isNone) ⦄ := by
  unfold ir.numbering.parts_in ir.numbering.parts_in_loop
  have hmax := xs.property
  apply loop.spec_decr_nat
    (measure := fun (q : Usize × Usize) => xs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ xs.val.length ∧
      q.1.val = (xs.val.take q.2.val).countP (·.literal.isNone))
  · rintro ⟨c, i⟩ ⟨hi, h⟩
    simp only at hi h
    unfold ir.numbering.parts_in_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < xs.val.length := by scalar_tac
      have hle : c.val ≤ i.val := by
        rw [h]
        exact List.countP_le_length.trans (by rw [List.length_take]; omega)
      step as ⟨x, hx⟩
      have htake := take_next (l := xs.val) (i := i.val) (x := x)
        (by rw [hx]; exact List.getElem?_eq_getElem _)
      unfold ir.numbering.is_part
      simp only [bind_ok]
      cases hl : x.literal with
      | none =>
        simp only [core.option.Option.is_none, ite_true, Option.isNone_none]
        step as ⟨c', hc'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi', htake, List.countP_append, List.countP_singleton, ← h]
        simp [hl, hc']
      | some k =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false,
          bind_ok]
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi', htake, List.countP_append, List.countP_singleton, ← h]
        simp [hl]
    · simp only [spec_ok]
      have : i.val = xs.val.length := by scalar_tac
      rw [this, List.take_length] at h
      exact h
  · exact ⟨by simp, by simp⟩

theorem apply_height_spec (height : Usize) (application : ir.tree.Application) :
    ir.numbering.apply_height height application ⦃ r => match r with
      | some low => low.val + partCount (.Apply application) = height.val
      | none => height.val < partCount (.Apply application) ⦄ := by
  unfold ir.numbering.apply_height
  simp only [partCount]
  have hp := parts_in_spec (alloc.vec.Vec.deref application.arguments)
  rw [deref_val] at hp
  step with hp as ⟨parts, hparts⟩
  rw [← hparts]
  split_ifs with h1
  · step as ⟨i1, hi1⟩
    split_ifs with h2
    · step as ⟨i3, hi3⟩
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

theorem quantity_eq (q : ir.tree.Quantity) (owner : Option Usize) : ir.numbering.quantity q owner =
    ok (.Quantity ⟨q.number, q.family, q.unit, owner⟩) := by
  unfold ir.numbering.quantity
  simp [rational_clone_eq]

/-- The only part of a term is what is pending on top. -/
theorem one_part {p : Program} {count : Nat} {places : alloc.vec.Vec Usize} {top height a : Usize}
    {e : Meaning.Term} {es : List Meaning.Term} (hle : top.val ≤ places.val.length)
    (hh : height.val + 1 = top.val) (ha : a = places.val[height.val]'(by omega))
    (hall : List.Forall₂ (WrittenTerm p count) ((places.val.take top.val).drop height.val)
      (e :: es)) : WrittenTerm p count a e := by
  have hlt : height.val < (places.val.take top.val).length := by
    rw [List.length_take]; omega
  rw [List.drop_eq_getElem_cons hlt] at hall
  cases hall with
  | cons ha' _ =>
    have ha2 : (places.val.take top.val)[height.val] = a := by
      rw [ha]; simp
    rw [ha2] at ha'
    exact ha'

theorem write_found_spec (terms : alloc.vec.Vec Node) (operator : ir.tree.ListOperator) (ty : Ty)
    (body : ir.numbering.Placed) (hr : Roomy terms) :
    ir.numbering.write_found terms operator ty body ⦃ w =>
      terms.val <+: w.terms.val ∧ Roomy w.terms ⦄ := by
  unfold ir.numbering.write_found
  cases operator with
  | Find =>
    simp only
    step with push_spec terms body.scope ty (.Binder body.element) hr as ⟨w, hp, hrw, _⟩
    exact ⟨hp, hrw⟩
  | _ =>
    simp only [spec_ok]
    exact ⟨List.prefix_refl _, hr⟩

theorem plain_spec (operator : ir.tree.ListOperator) (found : Usize) :
    ir.numbering.plain operator found ⦃ lo => ∀ op, TreeList operator op → WrittenList lo op ⦄ := by
  unfold ir.numbering.plain
  cases operator <;> simp only [spec_ok] <;> intro op h
  · cases h; exact .map
  · cases h; exact .filter
  · cases h; exact .sort
  · cases h; exact .find
  · cases h; exact .junction
  · cases h; exact .sum
  · cases h; exact .product
  · cases h; exact .unique
  · cases h; exact .index

theorem put_next_spec {K : Context} {start : alloc.vec.Vec Node} {ts : List ir.tree.Term}
    {w : ir.numbering.Pending} (h : After K start ts w) (known : ir.numbering.Known)
    (hknown : Knows K known) (t : ir.tree.Term) (hmax : ts.length < Usize.max) :
    ir.numbering.put_next w known t ⦃ r => Next K start ts t r ⦄ := by
  have h1 := h.height
  obtain ⟨ty, form⟩ := t
  unfold ir.numbering.put_next
  simp only
  cases form with
  | Boolean b =>
    unfold ir.numbering.put_leaf
    exact put_term_spec h ⟨ty, .Boolean b⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .boolean hnode hterm
  | Number q =>
    simp only [rational_clone_eq, bind_ok]
    unfold ir.numbering.put_leaf
    exact put_term_spec h ⟨ty, .Number q⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .number hnode hterm
  | Ratio q =>
    simp only [rational_clone_eq, bind_ok]
    unfold ir.numbering.put_leaf
    exact put_term_spec h ⟨ty, .Ratio q⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .ratio hnode hterm
  | Text points =>
    simp only [points_clone, bind_ok]
    unfold ir.numbering.put_leaf
    exact put_term_spec h ⟨ty, .Text points⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .text hnode hterm
  | Date d =>
    unfold ir.numbering.put_leaf
    exact put_term_spec h ⟨ty, .Date d⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .date hnode hterm
  | Time t =>
    unfold ir.numbering.put_leaf
    exact put_term_spec h ⟨ty, .Time t⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .time hnode hterm
  | Instant =>
    unfold ir.numbering.put_leaf
    exact put_term_spec h ⟨ty, .Instant⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .instant hnode hterm
  | Read l =>
    unfold ir.numbering.put_leaf
    exact put_term_spec h ⟨ty, .Read l⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc with
        | parameter hl => exact .parameter hnode hterm hl
        | result hl => exact .result hnode hterm hl
  | Binder k =>
    unfold ir.numbering.put_leaf
    exact put_term_spec h ⟨ty, .Binder k⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .binder hnode hterm
  | Veto kind m =>
    unfold ir.numbering.put_leaf
    exact put_term_spec h ⟨ty, .Veto kind m⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .veto hnode hterm
  | Primitive op n =>
    unfold ir.numbering.put_primitive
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
    unfold ir.numbering.put_junction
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
    unfold ir.numbering.put_choose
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
        | @choose _ _ dT bT hn =>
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
                WrittenTerm p K.site.count b.condition x.1 ∧
                  WrittenTerm p K.site.count b.body x.2 := by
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
    unfold ir.numbering.put_probe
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
    unfold ir.numbering.put_leaf
    exact put_term_spec h ⟨ty, .Own⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .self hnode hterm
  | Project label ds =>
    unfold ir.numbering.put_project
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
    unfold ir.numbering.put_leaf
    exact put_term_spec h ⟨ty, .Implicit g⟩ w.height _ (by simp [partCount]) trivial hmax
      fun p _ _ parts T hc _ e node hnode hterm => by
        cases hc; exact .implicit hnode hterm
  | Apply application =>
    unfold ir.numbering.put_apply
    simp only
    step with apply_height_spec w.height application as ⟨r, hr⟩
    cases r with
    | none =>
      simp only [spec_ok]
      exact no_parts h _ hr
    | some height =>
      obtain ⟨f, n, xs, gs⟩ := application
      simp only at hr ⊢
      have hh : height.val + (xs.val.countP (·.literal.isNone) + gs.val.length) = w.height.val := hr
      have hb := arguments_spec (alloc.vec.Vec.deref w.places) height known.literals ⟨f, n, xs, gs⟩
        (by rw [deref_val]; simp only; omega)
      rw [deref_val, hknown.literals] at hb
      step with hb as ⟨r, hbound⟩
      unfold ir.numbering.put_bound
      cases r with
      | none =>
        simp only [spec_ok]
        intro k hk
        obtain ⟨j, -, -, href⟩ := trees_snoc hk
        obtain ⟨x, hx, l, hl, hno⟩ := hbound
        exact hno ((h.bodies.literals.exists _ _).mp (href x hx l hl))
      | some b =>
        have hbound : BoundTo _ _ _ _ _ _ b := hbound
        have hnext := hbound.next
        simp only [List.take_length] at hnext
        simp only
        have hb := providers_spec (alloc.vec.Vec.deref w.places) b.next (alloc.vec.Vec.deref gs)
          (by rw [deref_val, deref_val]; omega)
        rw [deref_val, deref_val] at hb
        step with hb as ⟨provs', hlen', hprovs⟩
        have hrefers : Refers K.site.definitions K.site.before K.placed.length
            (.Apply ⟨f, n, xs, gs⟩) := by
          intro x hx l hl
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
          have hi2 := (List.getElem?_eq_some_iff.mp hi).1
          have hc := List.getElem?_eq_getElem (l := b.arguments.val) (i := i)
            (by rw [hbound.length]; exact hi2)
          obtain ⟨ps, hps, hpl⟩ := hbound.literal i _ x l hc hi hl
          exact (h.bodies.literals.exists _ _).mpr
            ⟨ps, hps, (List.getElem?_eq_some_iff.mp hpl).1⟩
        refine put_term_spec h ⟨ty, .Apply ⟨f, n, xs, gs⟩⟩ height _
          (by simpa only [partCount] using hh) hrefers hmax
          fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
        cases hcs with
        | @apply _ _ _ _ _ args providers hxs hgs hrf hlits =>
          have hxl : xs.val.length = args.length := by
            have := congrArg List.length hxs
            simpa using this
          have hgl : gs.val.length = providers.length := by
            have := congrArg List.length hgs
            simpa using this
          have hopen := open_arguments hxs
          obtain ⟨hl2, hget⟩ := List.forall₂_iff_get.mp hall
          have hat : ∀ (i : Nat) (u : Usize) (T : Meaning.Term),
              i < (args.filter fun a => !a.2.1).length + providers.length →
              w.places.val[height.val + i]? = some u →
              ((args.filter fun a => !a.2.1).map (·.2.2) ++ providers.map (·.2))[i]? = some T →
              WrittenTerm p K.site.count u T := by
            intro i u T hi hu hT
            have h1 : ((w.places.val.take w.height.val).drop height.val)[i]? = some u := by
              rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega)]
              exact hu
            obtain ⟨hi1, he1⟩ := List.getElem?_eq_some_iff.mp h1
            obtain ⟨hi2, he2⟩ := List.getElem?_eq_some_iff.mp hT
            have := hget i hi1 hi2
            simp only [List.get_eq_getElem, he1, he2] at this
            exact this
          have hsame : ∀ (i : Nat) (a : Nat × Bool × Meaning.Term), args[i]? = some a →
              ∃ x, xs.val[i]? = some x ∧ x.parameter.val = a.1 ∧ x.literal.isSome = a.2.1 := by
            intro i a ha
            have hx := congrArg (fun l => l[i]?) hxs
            simp only [List.getElem?_map, ha, Option.map_some] at hx
            obtain ⟨x, hxi, hxa⟩ := Option.map_eq_some_iff.mp hx
            simp only [Prod.mk.injEq] at hxa
            exact ⟨x, hxi, hxa⟩
          have hsecond : ∀ (i : Nat) (c : Provider) (x : Nat × Meaning.Term),
              provs'.val[i]? = some c → providers[i]? = some x →
              c.implicit.val = x.1 ∧ WrittenTerm p K.site.count c.term x.2 := by
            intro i c x hbi hx
            obtain ⟨hp, hpl'⟩ := hprovs i c hbi
            have hi : i < providers.length := (List.getElem?_eq_some_iff.mp hx).1
            refine ⟨?_, hat ((args.filter fun a => !a.2.1).length + i) _ _ (by omega) ?_ ?_⟩
            · have h1 : (gs.val.map (·.val))[i]? = some c.implicit.val := by
                rw [List.getElem?_map, hp]; rfl
              rw [hgs, List.getElem?_map, hx] at h1
              simpa using h1.symm
            · rw [← hopen, ← Nat.add_assoc, ← hnext]
              exact hpl'
            · rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
                List.getElem?_map, hx]
              rfl
          refine .apply (a := ⟨f, n, b.arguments, provs'⟩) hnode hterm (hbound.length.trans hxl)
            (fun i c a hc ha => ?_) (fun i c a hc ha hf => ?_)
            (fun i c a hc ha ht definition hdef => ?_) (hlen'.trans hgl)
            (fun i b x hb hx => (hsecond i b x hb hx).1) (fun i b x hb hx => (hsecond i b x hb hx).2)
          · obtain ⟨x, hx, hxp, hxl⟩ := hsame i a ha
            obtain ⟨hp1, hp2⟩ := hbound.part i c x hc hx
            exact ⟨hp2.trans hxl, by rw [hp1]; exact hxp⟩
          · obtain ⟨x, hx, -, hxl⟩ := hsame i a ha
            rw [hf] at hxl
            have hnone : x.literal = none := by
              cases hx0 : x.literal with
              | none => rfl
              | some _ => rw [hx0] at hxl; cases hxl
            have hplace := hbound.place i c x hc hx hnone
            have hfil := filter_at (fun a : Nat × Bool × Meaning.Term => !a.2.1) args i a ha
              (by simp [hf])
            rw [open_before hxs i] at hplace
            have hlt := (List.getElem?_eq_some_iff.mp hfil).1
            refine hat _ _ _ (by omega) hplace ?_
            rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hfil]
            rfl
          · obtain ⟨x, hx, -, hxl⟩ := hsame i a ha
            rw [ht] at hxl
            obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hxl
            obtain ⟨-, d, hd, hkd⟩ := hrf x (List.mem_of_getElem? hx) k hk
            have hkl := List.getElem?_eq_getElem hkd
            obtain ⟨ps, hps, hpl⟩ := hbound.literal i c x k hc hx hk
            simp only at hdef
            rw [hpr.counts _ _ _ hdef hd]
            exact h.bodies.literals.written hsm _ ps d k.val c.term _ hps hd hpl hkl a.2.2
              (hlits i x a k d _ hx ha hk hd hkl) p hpr
  | List n =>
    unfold ir.numbering.put_list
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
    unfold ir.numbering.put_end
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
  | Quantity q =>
    unfold ir.numbering.put_quantity
    cases hown : q.owned with
    | true =>
      simp only [hown, reduceIte]
      split_ifs with hpos
      · step as ⟨height, hheight⟩
        step as ⟨a, ha⟩
        simp only [quantity_eq, bind_ok]
        have hh : height.val + 1 = w.height.val := by scalar_tac
        refine put_term_spec h ⟨ty, .Quantity q⟩ height _
          (by simpa only [partCount, hown, reduceIte] using hh)
          trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
        cases hcs with
        | quantity hq => rw [hown] at hq; cases hq
        | owned _ =>
          have hone := one_part h1 hh ha hall
          exact .owned hnode hterm rfl hone
      · simp only [spec_ok]
        exact no_parts h _ (by simp only [partCount, hown, reduceIte]; scalar_tac)
    | false =>
      simp only [hown, Bool.false_eq_true, reduceIte, quantity_eq, bind_ok]
      refine put_term_spec h ⟨ty, .Quantity q⟩ w.height _ (by simp [partCount, hown])
        trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
      cases hcs with
      | quantity _ => exact .quantity hnode hterm rfl
      | owned hq => rw [hq] at hown; cases hown
  | Magnitude F u =>
    unfold ir.numbering.put_magnitude
    split_ifs with hpos
    · step as ⟨height, hheight⟩
      step as ⟨a, ha⟩
      have hh : height.val + 1 = w.height.val := by scalar_tac
      refine put_term_spec h ⟨ty, .Magnitude F u⟩ height _ (by simpa only [partCount] using hh)
        trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
      cases hcs with
      | magnitude =>
        exact .magnitude (m := ⟨a, F, u⟩) hnode hterm (one_part h1 hh ha hall)
    · simp only [spec_ok]
      exact no_parts h _ (by simp only [partCount]; scalar_tac)
  | Keep op n j =>
    unfold ir.numbering.put_keep
    simp only
    split_ifs with hc
    · step as ⟨height, hheight⟩
      have hb := between_spec (alloc.vec.Vec.deref w.places) height w.height (by scalar_tac)
        (by rw [deref_val]; exact h1)
      rw [deref_val] at hb
      step with hb as ⟨operands, hops⟩
      refine put_term_spec h ⟨ty, .Keep op n j⟩ height _ (by simp only [partCount]; scalar_tac)
        trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
      rw [← hops] at hall
      cases hcs with
      | keep hlen =>
        exact .keep hnode hterm hall.length_eq fun i a x ha hx => by
          obtain ⟨hl', hget⟩ := List.forall₂_iff_get.mp hall
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
          obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hx
          exact hget i hi hi'
    · simp only [spec_ok]
      exact no_parts h _ (by simp only [partCount]; scalar_tac)
  | Fresh f =>
    unfold ir.numbering.put_fresh
    simp only
    split_ifs with hc
    · step as ⟨height, hheight⟩
      have hb := between_spec (alloc.vec.Vec.deref w.places) height w.height (by scalar_tac)
        (by rw [deref_val]; exact h1)
      rw [deref_val] at hb
      step with hb as ⟨operands, hops⟩
      have hh : height.val + f.operands.val = w.height.val := by scalar_tac
      unfold ir.numbering.put_made
      split_ifs with hown hpos
      · step as ⟨low, hlow⟩
        step as ⟨a, ha⟩
        have hl1 : low.val + 1 = height.val := by scalar_tac
        refine put_term_spec h ⟨ty, .Fresh f⟩ low _
          (by simp only [partCount, hown, ite_true]; omega)
          trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
        cases hcs with
        | fresh _ _ hf => rw [hown] at hf; cases hf
        | freshOwned hop hlen _ =>
          rw [hop] at hterm
          have hlt : low.val < (w.places.val.take w.height.val).length := by
            rw [List.length_take]; omega
          rw [List.drop_eq_getElem_cons hlt] at hall
          cases hall with
          | cons ha' hrest =>
            have ha2 : (w.places.val.take w.height.val)[low.val] = a := by
              rw [ha]; simp
            rw [ha2] at ha'
            rw [hl1, ← hops] at hrest
            exact .freshOwned hnode hterm hrest.length_eq ha' fun i b x hb hx => by
              obtain ⟨hl', hget⟩ := List.forall₂_iff_get.mp hrest
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hb
              obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hx
              exact hget i hi hi'
      · simp only [spec_ok]
        exact no_parts h _ (by simp only [partCount, hown, ite_true]; scalar_tac)
      · refine put_term_spec h ⟨ty, .Fresh f⟩ height _
          (by simp [partCount, hown]; omega)
          trivial hmax fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
        cases hcs with
        | fresh hop hlen _ =>
          rw [hop] at hterm
          rw [← hops] at hall
          exact .fresh hnode hterm hall.length_eq fun i b x hb hx => by
            obtain ⟨hl', hget⟩ := List.forall₂_iff_get.mp hall
            obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hb
            obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hx
            exact hget i hi hi'
        | freshOwned _ _ hf => rw [hf] at hown; exact absurd rfl hown
    · simp only [spec_ok]
      exact no_parts h _ (by simp only [partCount]; split_ifs <;> scalar_tac)
  | Sum s =>
    unfold ir.numbering.put_sum
    simp only
    split_ifs with hbl
    · step as ⟨pl, hpl⟩
      have hlt : s.body.val < K.placed.length := by rw [← hknown.bodies]; scalar_tac
      have hatp : K.placed[s.body.val]? = some pl := by
        rw [← hknown.bodies, hpl]
        exact List.getElem?_eq_getElem _
      unfold ir.numbering.put_placed_sum
      split_ifs with hown hpos hpos
      · step as ⟨height, hheight⟩
        step as ⟨i1, hi1⟩
        step as ⟨o, ho⟩
        unfold ir.numbering.put_total
        step as ⟨a, ha⟩
        have hh : height.val + 2 = w.height.val := by scalar_tac
        refine put_term_spec h ⟨ty, .Sum s⟩ height _
          (by simp only [partCount, hown, ite_true]; exact hh) hlt hmax
          fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
        cases hcs with
        | total hs => rw [hown] at hs; cases hs
        | totalOwned _ hbody hT =>
          have hlt1 : height.val < (w.places.val.take w.height.val).length := by
            rw [List.length_take]; omega
          have hlt2 : height.val + 1 < (w.places.val.take w.height.val).length := by
            rw [List.length_take]; omega
          rw [List.drop_eq_getElem_cons hlt1, List.drop_eq_getElem_cons hlt2] at hall
          cases hall with
          | cons ha' hrest =>
            cases hrest with
            | cons ho' _ =>
              have ha2 : (w.places.val.take w.height.val)[height.val] = a := by
                rw [ha]; simp
              have ho2 : (w.places.val.take w.height.val)[height.val + 1] = o := by
                rw [ho]; simp [hi1]
              rw [ha2] at ha'
              rw [ho2] at ho'
              exact .totalOwned hnode hterm rfl ho' ha'
                (h.bodies.written hsm s.body.val pl _ hatp hbody _ hT p hpr)
      · simp only [spec_ok]
        exact no_parts h _ (by simp only [partCount, hown, ite_true]; scalar_tac)
      · step as ⟨height, hheight⟩
        unfold ir.numbering.put_total
        step as ⟨a, ha⟩
        have hh : height.val + 1 = w.height.val := by scalar_tac
        refine put_term_spec h ⟨ty, .Sum s⟩ height _
          (by simp [partCount, hown]; exact hh) hlt hmax
          fun p hsm hpr parts T hcs hall e node hnode hterm => ?_
        cases hcs with
        | total _ hbody hT =>
          exact .total hnode hterm rfl (one_part h1 hh ha hall)
            (h.bodies.written hsm s.body.val pl _ hatp hbody _ hT p hpr)
        | totalOwned hs => rw [hs] at hown; exact absurd rfl hown
      · simp only [spec_ok]
        exact no_parts h _ (by simp [partCount, hown]; scalar_tac)
    · simp only [spec_ok]
      intro k hk
      obtain ⟨j, -, -, href⟩ := trees_snoc hk
      have : s.body.val < K.placed.length := href
      rw [← hknown.bodies] at this
      scalar_tac
  | Each operator body =>
    unfold ir.numbering.put_each
    simp only
    split_ifs with hpos hbl
    · step as ⟨pl, hpl⟩
      have hlt : body.val < K.placed.length := by rw [← hknown.bodies]; scalar_tac
      have hat : K.placed[body.val]? = some pl := by
        rw [← hknown.bodies, hpl]
        exact List.getElem?_eq_getElem _
      unfold ir.numbering.put_operator
      step as ⟨height, hheight⟩
      step as ⟨a, ha⟩
      have hh : height.val + 1 = w.height.val := by scalar_tac
      step with write_found_spec w.terms operator ty pl h.roomy as ⟨found, hfp, hfr⟩
      step with plain_spec operator found.place as ⟨lo, hlo⟩
      have hafter : After K start ts { w with terms := found.terms } :=
        ⟨h.before.trans hfp, hfr, h.bodies.later hfp, h.height, h.length, h.trees,
          fun hs => (h.grows (small_before hfp hs)).trans hfp.length_le,
          fun hs Ts hTs p hpre =>
            h.written (small_before hfp hs) Ts hTs p (hpre.earlier hfp)⟩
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
      rw [← hknown.bodies] at this
      scalar_tac
    · simp only [spec_ok]
      exact no_parts h _ (by simp only [partCount]; scalar_tac)

theorem put_all_spec (K : Context) (terms : alloc.vec.Vec Node) (scope : Usize)
    (known : ir.numbering.Known) (hknown : Knows K known)
    (tree : Slice ir.tree.Term) (hr : Roomy terms) (hb : BodiesOk K terms) :
    ir.numbering.put_all terms scope known tree ⦃ r => match r with
      | some w => After K terms tree.val w
      | none => ∀ k, ¬ K.Trees tree.val k ⦄ := by
  unfold ir.numbering.put_all ir.numbering.put_all_loop
  have hmax := tree.property
  apply loop.spec_decr_nat
    (measure := fun (q : Option ir.numbering.Pending × Usize) => tree.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ tree.val.length ∧ match q.1 with
      | some w => After K terms (tree.val.take q.2.val) w
      | none => ∀ k, ¬ K.Trees tree.val k)
  · rintro ⟨r, i⟩ ⟨hi, h⟩
    simp only at hi h
    unfold ir.numbering.put_all_loop.body
    dsimp only
    split_ifs with hc
    · have hlt : i.val < tree.val.length := by scalar_tac
      step as ⟨t, ht⟩
      unfold ir.numbering.then_put
      have htake : tree.val.take (i.val + 1) = tree.val.take i.val ++ [t] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, ht]; simp
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, h, by scalar_tac⟩
      | some w =>
        simp only
        step with put_next_spec h known hknown t (by rw [List.length_take]; omega) as ⟨r', hr'⟩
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
    exact ⟨List.prefix_refl _, hr, hb, by simp, by simp, by simpa using Trees.nil, by simp,
      fun _ Ts hTs p _ => by
        have := tree_terms_trees hTs
        have hz := trees_unique this (by simpa using Trees.nil)
        rw [List.length_eq_zero_iff.mp hz]
        simp⟩

/-- What writing a tree gives. -/
def Writes (K : Context) (terms : alloc.vec.Vec Node) (tree : List ir.tree.Term) :
    Option ir.numbering.Written → Prop
  | some w => K.Trees tree 1 ∧ terms.val <+: w.terms.val ∧ Roomy w.terms ∧
    (Small w.terms → terms.val.length < w.terms.val.length) ∧
    (Small w.terms → ∀ T, TreeTerm K.site tree T → ∀ p : Program,
      Continues K.site.definitions w.terms p → WrittenTerm p K.site.count w.place T)
  | none => ¬ K.Trees tree 1

theorem write_spec (K : Context) (terms : alloc.vec.Vec Node) (scope : Usize)
    (known : ir.numbering.Known) (hknown : Knows K known)
    (tree : Slice ir.tree.Term) (hr : Roomy terms) (hb : BodiesOk K terms) :
    ir.numbering.write terms scope known tree ⦃ r => Writes K terms tree.val r ⦄ := by
  unfold ir.numbering.write
  step with put_all_spec K terms scope known hknown tree hr hb as ⟨r, h⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact h 1
  | some w =>
    simp only at h ⊢
    unfold ir.numbering.only
    split_ifs with hone
    · have hh : w.height.val = 1 := by scalar_tac
      have hle := h.height
      step as ⟨place, hplace⟩
      have hne : tree.val ≠ [] := by
        intro hnil
        have ht := h.trees
        rw [hnil, hh] at ht
        have := trees_unique ht .nil
        omega
      have hpos := List.length_pos_iff.mpr hne
      refine ⟨by rw [← hh]; exact h.trees, h.before, h.roomy, fun hs => ?_, fun hs T hT p hpre => ?_⟩
      · have := h.grows hs
        simp only
        omega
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
def DefaultWhole (K : Context) (default : Option (alloc.vec.Vec ir.tree.Term)) : Prop :=
  ∀ e, default = some e → K.Trees e.val 1

/-- What writing the default of a parameter gives. -/
def WritesDefault (K : Context) (terms : alloc.vec.Vec Node)
    (default : Option (alloc.vec.Vec ir.tree.Term)) : Option ir.numbering.WrittenDefault → Prop
  | some w => DefaultWhole K default ∧ terms.val <+: w.terms.val ∧ Roomy w.terms ∧
    (Small w.terms → ∀ p : Program, Continues K.site.definitions w.terms p →
      ∀ q : Option Meaning.Term,
      (match default, q with
        | none, none => True
        | some e, some t => TreeTerm K.site e.val t
        | _, _ => False) →
      match w.place, q with
        | none, none => True
        | some e, some t => WrittenTerm p K.site.count e t
        | _, _ => False)
  | none => ¬ DefaultWhole K default

theorem write_default_spec (K : Context) (terms : alloc.vec.Vec Node) (scope : Usize)
    (known : ir.numbering.Known) (hknown : Knows K known)
    (default : Option (alloc.vec.Vec ir.tree.Term)) (hr : Roomy terms) (hb : BodiesOk K terms) :
    ir.numbering.write_default terms scope known default ⦃ r => WritesDefault K terms default r ⦄ := by
  unfold ir.numbering.write_default
  cases default with
  | none =>
    simp only [spec_ok]
    refine ⟨fun e he => by simp at he, List.prefix_refl _, hr, fun _ p _ q h => ?_⟩
    cases q <;> simp_all
  | some e =>
    simp only
    have hw := write_spec K terms scope known hknown (alloc.vec.Vec.deref e) hr hb
    rw [deref_val] at hw
    step with hw as ⟨r, h⟩
    cases r with
    | none =>
      simp only [spec_ok]
      exact fun hd => h (hd e rfl)
    | some w =>
      simp only [spec_ok]
      obtain ⟨ht, hp, hrw, -, hwr⟩ := h
      refine ⟨fun e' he' => by cases he'; exact ht, hp, hrw, fun hs p hpre q h => ?_⟩
      cases q with
      | none => simp at h
      | some T => exact hwr hs T h p hpre

/-- What is written of the predicates of a parameter so far. -/
structure Predicates (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Predicate)
    (i : Nat) (w : ir.numbering.WrittenPredicates) : Prop where
  before : start.val <+: w.terms.val
  terms : Roomy w.terms
  length : w.predicates.val.length = i
  whole : ∀ c ∈ list.take i, K.Trees c.condition.val 1
  written : Small w.terms → ∀ p : Program, Continues K.site.definitions w.terms p →
    ∀ (j : Nat) y c, w.predicates.val[j]? = some y → list[j]? = some c →
      y.message = c.message ∧
        ∀ T, TreeTerm K.site c.condition.val T → WrittenTerm p K.site.count y.condition T

/-- What the predicates of a parameter give. -/
def AllPredicates (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Predicate)
    (i : Nat) : Option ir.numbering.WrittenPredicates → Prop
  | some w => Predicates K start list i w
  | none => ∃ c ∈ list, ¬ K.Trees c.condition.val 1

theorem write_predicate_spec (K : Context) (start : alloc.vec.Vec Node) (scope : Usize)
    (known : ir.numbering.Known) (hknown : Knows K known) (hb : BodiesOk K start)
    (list : List ir.tree.Predicate) (i : Nat) (w : ir.numbering.WrittenPredicates)
    (c : ir.tree.Predicate) (h : Predicates K start list i w) (hc : list[i]? = some c)
    (hl : list.length ≤ Usize.max) : ir.numbering.write_predicate w scope known c ⦃ r =>
      AllPredicates K start list (i + 1) r ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hc).1
  have hlen := h.length
  unfold ir.numbering.write_predicate
  have hw := write_spec K w.terms scope known hknown (alloc.vec.Vec.deref c.condition) h.terms
    (hb.later h.before)
  rw [deref_val] at hw
  step with hw as ⟨r, hb⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact ⟨c, List.mem_of_getElem? hc, hb⟩
  | some b =>
    obtain ⟨ht, hp, hr, -, hw⟩ := hb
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
      · exact h.written (small_before hp hs) p (hpp.earlier hp) j y c' hy hc'
      · rw [hc] at hc'
        cases hc'
        exact ⟨rfl, fun T hT => hw hs T hT p hpp⟩

theorem write_predicates_spec (K : Context) (terms : alloc.vec.Vec Node) (scope : Usize)
    (known : ir.numbering.Known) (hknown : Knows K known)
    (list : Slice ir.tree.Predicate) (hr : Roomy terms) (hb : BodiesOk K terms) :
    ir.numbering.write_predicates terms scope known list ⦃ r =>
      AllPredicates K terms list.val list.val.length r ⦄ := by
  unfold ir.numbering.write_predicates ir.numbering.write_predicates_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.numbering.WrittenPredicates × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllPredicates K terms list.val q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.write_predicates_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨c, hcv⟩
      unfold ir.numbering.then_predicate
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_predicate_spec K terms scope known hknown hb list.val i.val w c hr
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
def ParameterWhole (K : Context) (z : ir.tree.Parameter) : Prop :=
  DefaultWhole K z.default ∧ DefaultWhole K z.owner ∧
    ∀ c ∈ z.predicates.val, K.Trees c.condition.val 1

/-- What writing the default and the predicates of a parameter gives. -/
def WritesRules (K : Context) (terms : alloc.vec.Vec Node) (z : ir.tree.Parameter) :
    Option ir.numbering.WrittenRules → Prop
  | some w => ParameterWhole K z ∧ terms.val <+: w.terms.val ∧ Roomy w.terms ∧
    (Small w.terms → ∀ p : Program, Continues K.site.definitions w.terms p → ∀ q,
      TreeParameter K.site z q →
      (match w.default, q.default with
        | none, none => True
        | some e, some t => WrittenTerm p K.site.count e t
        | _, _ => False) ∧
      (match measureOf z.declared, q.measure with
        | none, none => True
        | some m, some (F, ω) => m.family.val = F ∧ match w.owner, ω with
          | none, none => True
          | some e, some t => WrittenTerm p K.site.count e t
          | _, _ => False
        | _, _ => False) ∧
      List.Forall₂ (fun c r => c.message.val = r.message ∧
        WrittenTerm p K.site.count c.condition r.condition) w.predicates.val q.predicates)
  | none => ¬ ParameterWhole K z

theorem write_rules_spec (K : Context) (terms : alloc.vec.Vec Node) (site : ir.numbering.Site)
    (own : Usize) (hknown : Knows K site.known) (z : ir.tree.Parameter) (hr : Roomy terms)
    (hb : BodiesOk K terms) :
    ir.numbering.write_rules terms site own z ⦃ r => WritesRules K terms z r ⦄ := by
  unfold ir.numbering.write_rules
  step with write_default_spec K terms site.scope site.known hknown z.default hr hb as ⟨r, hd⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact fun hw => hd hw.1
  | some d =>
    obtain ⟨hwd, hp1, hr1, hd⟩ := hd
    simp only
    unfold ir.numbering.write_owner
    step with write_default_spec K d.terms site.scope site.known hknown z.owner hr1
      (hb.later hp1) as ⟨r, ho⟩
    cases r with
    | none =>
      simp only [spec_ok]
      exact fun hw => ho hw.2.1
    | some o =>
      obtain ⟨hwo, hp2, hr2, ho⟩ := ho
      simp only
      have hps := write_predicates_spec K o.terms own site.known hknown
        (alloc.vec.Vec.deref z.predicates) hr2 (hb.later (hp1.trans hp2))
      rw [deref_val] at hps
      step with hps as ⟨r, hc⟩
      cases r with
      | none =>
        simp only [spec_ok]
        obtain ⟨c, hcm, hct⟩ := hc
        exact fun hw => hct (hw.2.2 c hcm)
      | some w =>
        have hc : Predicates _ _ _ _ w := hc
        simp only [spec_ok]
        refine ⟨⟨hwd, hwo, fun c hcm => hc.whole c (by rw [List.take_length]; exact hcm)⟩,
          hp1.trans (hp2.trans hc.before), hc.terms, fun hs p hpp q hq => ⟨?_, ?_, ?_⟩⟩
        · exact hd (small_before (hp2.trans hc.before) hs) p (hpp.earlier (hp2.trans hc.before))
            q.default hq.default
        · have hm := hq.measure
          cases hmo : measureOf z.declared with
          | none =>
            rw [hmo] at hm
            cases hqm : q.measure with
            | none => trivial
            | some Fω => rw [hqm] at hm; exact hm
          | some m =>
            rw [hmo] at hm
            cases hqm : q.measure with
            | none => rw [hqm] at hm; exact hm
            | some Fω =>
              obtain ⟨F, ω⟩ := Fω
              rw [hqm] at hm
              exact ⟨hm.1, ho (small_before hc.before hs) p (hpp.earlier hc.before) ω hm.2⟩
        · obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hq.predicates
          refine List.forall₂_iff_get.mpr ⟨hc.length.trans hlen, fun i h1 h2 => ?_⟩
          have hi : i < z.predicates.val.length := by rw [hlen]; exact h2
          obtain ⟨hm, hcond⟩ := hc.written hs p hpp i (w.predicates.val[i]) z.predicates.val[i]
            (by simp) (by simp)
          obtain ⟨hm', hcond'⟩ := hget i hi h2
          exact ⟨by simpa [hm] using hm', hcond _ hcond'⟩

/-- What is written of the parameters of a definition so far. -/
structure Parameters (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Parameter)
    (x : Nat) (w : ir.numbering.Writing) : Prop where
  before : start.val <+: w.terms.val
  terms : Roomy w.terms
  scopes : w.scopes.val.length ≤ ir.numbering.ROOM.val
  binders : w.«variables».val.length ≤ ir.numbering.ROOM.val
  outlets : w.outlets.val = []
  length : w.parameters.val.length = x
  whole : ∀ z ∈ list.take x, ParameterWhole K z
  written : Small w.terms → ∀ p : Program, Continues K.site.definitions w.terms p →
    ∀ (i : Nat) y z q, w.parameters.val[i]? = some y → list[i]? = some z →
      TreeParameter K.site z q → WrittenParameter p K.site.count y q

theorem variables_of_spec (declared : Ty) : ∃ v, ir.numbering.variables_of declared = ok v := by
  unfold ir.numbering.variables_of
  have h := pushed_spec (alloc.vec.Vec.new Variable) ⟨declared⟩ (by simp; scalar_tac)
  obtain ⟨v, hv, _⟩ := spec_imp_exists h
  exact ⟨v, by rw [ty_clone, bind_ok]; exact hv⟩

/-- What the parameters of a definition give. -/
def AllParameters (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Parameter)
    (x : Nat) : Option ir.numbering.Writing → Prop
  | some w => Parameters K start list x w
  | none => ∃ z ∈ list, ¬ ParameterWhole K z

theorem write_parameter_spec (K : Context) (start : alloc.vec.Vec Node) (site : ir.numbering.Site)
    (hknown : Knows K site.known) (hb : BodiesOk K start)
    (list : List ir.tree.Parameter) (x : Nat) (w : ir.numbering.Writing) (z : ir.tree.Parameter)
    (h : Parameters K start list x w)
    (hz : list[x]? = some z) (hl : list.length ≤ Usize.max) :
    ir.numbering.write_parameter w site z ⦃ r => AllParameters K start list (x + 1) r ⦄ := by
  have hx : x < list.length := (List.getElem?_eq_some_iff.mp hz).1
  have hlen := h.length
  have hterms := h.terms
  have hscopes := h.scopes
  have hvars := h.binders
  unfold ir.numbering.write_parameter
  step as ⟨own, hp1, hr1, hw1⟩
  step as ⟨given, hp2, hr2, hw2⟩
  have hd := write_rules_spec K given.terms site (alloc.vec.Vec.len w.scopes) hknown z hr2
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
      · exact h.written (small_before hpre hs) p (hpp.earlier hpre) i y z' q hy hz' hq
      · rw [hz] at hz'
        cases hz'
        obtain ⟨hqd, hqm, hqp⟩ := hw3 hs p hpp q hq
        exact ⟨hq.label, hqm, hq.list, hq.rows, hqp, hqd⟩

theorem write_parameters_spec (K : Context) (start : alloc.vec.Vec Node) (site : ir.numbering.Site)
    (hknown : Knows K site.known) (hb : BodiesOk K start)
    (w : ir.numbering.Writing) (list : Slice ir.tree.Parameter)
    (h : Parameters K start list.val 0 w) :
    ir.numbering.write_parameters w site list ⦃ r =>
      AllParameters K start list.val list.val.length r ⦄ := by
  unfold ir.numbering.write_parameters ir.numbering.write_parameters_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.numbering.Writing × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllParameters K start list.val q.2.val q.1)
  · rintro ⟨r, x⟩ ⟨hx, hr⟩
    simp only at hx hr ⊢
    unfold ir.numbering.write_parameters_loop.body
    simp only
    split_ifs with hc
    · have hlt : x.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      unfold ir.numbering.then_parameter
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨x', hx'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_parameter_spec K start site hknown hb list.val x.val w z hr
          (by simp [hz, hlt]) list.property as ⟨r', hr'⟩
        step as ⟨x', hx'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hx']
        exact hr'
    · simp only [spec_ok]
      have : x.val = list.val.length := by scalar_tac
      rw [← this]; exact hr
  · exact ⟨by simp, h⟩

/-- What is written of the results of a definition so far, after its parameters. -/
structure Outlets (K : Context) (start : ir.numbering.Writing) (list : List ir.tree.Outlet) (i : Nat)
    (w : ir.numbering.Writing) : Prop where
  before : start.terms.val <+: w.terms.val
  scopes : w.scopes = start.scopes
  binders : w.«variables» = start.«variables»
  terms : Roomy w.terms
  parameters : w.parameters = start.parameters
  length : w.outlets.val.length = i
  whole : ∀ z ∈ list.take i, K.Trees z.body.val 1
  written : Small w.terms → ∀ p : Program, Continues K.site.definitions w.terms p →
    ∀ (j : Nat) y z, w.outlets.val[j]? = some y → list[j]? = some z →
      y.label = z.label ∧ ∀ T, TreeTerm K.site z.body.val T → WrittenTerm p K.site.count y.body T

/-- What the results of a definition give. -/
def AllOutlets (K : Context) (start : ir.numbering.Writing) (list : List ir.tree.Outlet) (i : Nat) :
    Option ir.numbering.Writing → Prop
  | some w => Outlets K start list i w
  | none => ∃ z ∈ list, ¬ K.Trees z.body.val 1

theorem write_outlet_spec (K : Context) (start : ir.numbering.Writing) (site : ir.numbering.Site)
    (hknown : Knows K site.known) (hbo : BodiesOk K start.terms)
    (list : List ir.tree.Outlet)
    (i : Nat) (w : ir.numbering.Writing) (z : ir.tree.Outlet) (h : Outlets K start list i w)
    (hz : list[i]? = some z) (hl : list.length ≤ Usize.max) :
    ir.numbering.write_outlet w site z ⦃ r => AllOutlets K start list (i + 1) r ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hz).1
  have hlen := h.length
  unfold ir.numbering.write_outlet
  have hw := write_spec K w.terms site.scope site.known hknown (alloc.vec.Vec.deref z.body) h.terms
    (hbo.later h.before)
  rw [deref_val] at hw
  step with hw as ⟨r, hb⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact ⟨z, List.mem_of_getElem? hz, hb⟩
  | some b =>
    obtain ⟨ht, hp, hr, -, hw⟩ := hb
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
      · exact h.written (small_before hp hs) p (hpp.earlier hp) j y z' hy hz'
      · rw [hz] at hz'
        cases hz'
        exact ⟨rfl, fun T hT => hw hs T hT p hpp⟩

theorem write_outlets_spec (K : Context) (start : ir.numbering.Writing) (site : ir.numbering.Site)
    (hknown : Knows K site.known) (hbo : BodiesOk K start.terms)
    (list : Slice ir.tree.Outlet) (h : Outlets K start list.val 0 start) :
    ir.numbering.write_outlets (some start) site list ⦃ r =>
      AllOutlets K start list.val list.val.length r ⦄ := by
  unfold ir.numbering.write_outlets ir.numbering.write_outlets_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.numbering.Writing × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllOutlets K start list.val q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.write_outlets_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      unfold ir.numbering.then_outlet
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_outlet_spec K start site hknown hbo list.val i.val w z hr (by simp [hz, hlt])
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
theorem write_outlets_none (site : ir.numbering.Site) (list : Slice ir.tree.Outlet) :
    ir.numbering.write_outlets none site list ⦃ r => r = none ⦄ := by
  unfold ir.numbering.write_outlets ir.numbering.write_outlets_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.numbering.Writing × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ q.1 = none)
  · rintro ⟨r, i⟩ ⟨hi, rfl⟩
    simp only at hi ⊢
    unfold ir.numbering.write_outlets_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      unfold ir.numbering.then_outlet
      simp only [bind_ok]
      step as ⟨i', hi'⟩
      exact ⟨by scalar_tac, by scalar_tac⟩
    · simp only [spec_ok]
  · exact ⟨by simp, rfl⟩

/-- What is written of the providers of a definition so far. -/
structure Providers (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Provider)
    (i : Nat) (w : ir.numbering.WrittenProviders) : Prop where
  before : start.val <+: w.terms.val
  terms : Roomy w.terms
  length : w.providers.val.length = i
  whole : ∀ b ∈ list.take i, K.Trees b.term.val 1
  written : Small w.terms → ∀ p : Program, Continues K.site.definitions w.terms p →
    ∀ (j : Nat) y b, w.providers.val[j]? = some y → list[j]? = some b →
      y.implicit = b.implicit ∧
        ∀ T, TreeTerm K.site b.term.val T → WrittenTerm p K.site.count y.term T

/-- What the providers of a definition give. -/
def AllProviders (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Provider)
    (i : Nat) : Option ir.numbering.WrittenProviders → Prop
  | some w => Providers K start list i w
  | none => ∃ b ∈ list, ¬ K.Trees b.term.val 1

theorem write_provider_spec (K : Context) (start : alloc.vec.Vec Node) (scope : Usize)
    (known : ir.numbering.Known) (hknown : Knows K known) (hbo : BodiesOk K start)
    (list : List ir.tree.Provider) (i : Nat) (w : ir.numbering.WrittenProviders)
    (b : ir.tree.Provider) (h : Providers K start list i w) (hb : list[i]? = some b)
    (hl : list.length ≤ Usize.max) : ir.numbering.write_provider w scope known b ⦃ r =>
      AllProviders K start list (i + 1) r ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hb).1
  have hlen := h.length
  unfold ir.numbering.write_provider
  have hw := write_spec K w.terms scope known hknown (alloc.vec.Vec.deref b.term) h.terms
    (hbo.later h.before)
  rw [deref_val] at hw
  step with hw as ⟨r, hr⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact ⟨b, List.mem_of_getElem? hb, hr⟩
  | some e =>
    obtain ⟨ht, hp, hr, -, hw⟩ := hr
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
      · exact h.written (small_before hp hs) p (hpp.earlier hp) j y b' hy hb'
      · rw [hb] at hb'
        cases hb'
        exact ⟨rfl, fun T hT => hw hs T hT p hpp⟩

theorem write_providers_spec (K : Context) (terms : alloc.vec.Vec Node) (scope : Usize)
    (known : ir.numbering.Known) (hknown : Knows K known)
    (list : Slice ir.tree.Provider) (hr : Roomy terms) (hbo : BodiesOk K terms) :
    ir.numbering.write_providers terms scope known list ⦃ r =>
      AllProviders K terms list.val list.val.length r ⦄ := by
  unfold ir.numbering.write_providers ir.numbering.write_providers_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.numbering.WrittenProviders × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllProviders K terms list.val q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.write_providers_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨b, hbv⟩
      unfold ir.numbering.then_provider
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_provider_spec K terms scope known hknown hbo list.val i.val w b hr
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
structure Implicits (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Implicit)
    (i : Nat) (w : ir.numbering.WrittenImplicits) : Prop where
  before : start.val <+: w.terms.val
  terms : Roomy w.terms
  length : w.implicits.val.length = i
  whole : ∀ z ∈ list.take i, K.Trees z.root.val 1
  written : Small w.terms → ∀ p : Program, Continues K.site.definitions w.terms p →
    ∀ (j : Nat) y z T, w.implicits.val[j]? = some y → list[j]? = some z →
      TreeTerm K.site z.root.val T → WrittenTerm p K.site.count y.root T

/-- What the implicit parameters of a program give. -/
def AllImplicits (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Implicit)
    (i : Nat) : Option ir.numbering.WrittenImplicits → Prop
  | some w => Implicits K start list i w
  | none => ∃ z ∈ list, ¬ K.Trees z.root.val 1

theorem write_implicit_spec (K : Context) (start : alloc.vec.Vec Node) (known : ir.numbering.Known)
    (hknown : Knows K known) (hbo : BodiesOk K start) (list : List ir.tree.Implicit) (i : Nat)
    (w : ir.numbering.WrittenImplicits) (z : ir.tree.Implicit) (h : Implicits K start list i w)
    (hz : list[i]? = some z) (hl : list.length ≤ Usize.max) :
    ir.numbering.write_implicit w known z ⦃ r => AllImplicits K start list (i + 1) r ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hz).1
  have hlen := h.length
  unfold ir.numbering.write_implicit
  have hw := write_spec K w.terms ir.numbering.ROOT known hknown (alloc.vec.Vec.deref z.root)
    h.terms (hbo.later h.before)
  rw [deref_val] at hw
  step with hw as ⟨r, hr⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact ⟨z, List.mem_of_getElem? hz, hr⟩
  | some e =>
    obtain ⟨ht, hp, hr, -, hw⟩ := hr
    simp only [ty_clone]
    step as ⟨ps, hps⟩
    refine ⟨h.before.trans hp, hr, by simp [hps, hlen], ?_, ?_⟩
    · intro y hy
      rw [take_next hz, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h.whole y hy
      · exact ht
    · intro hs p hpp j y z' T hy hz' hT
      rw [hps] at hy
      rcases snoc_cases hlen hy with ⟨_, hy⟩ | ⟨rfl, rfl⟩
      · exact h.written (small_before hp hs) p (hpp.earlier hp) j y z' T hy hz' hT
      · rw [hz] at hz'
        cases hz'
        exact hw hs T hT p hpp

theorem write_implicits_spec (K : Context) (terms : alloc.vec.Vec Node)
    (literals : Slice (alloc.vec.Vec Usize)) (hplaced : K.placed = [])
    (hliterals : literals.val = K.literals) (list : Slice ir.tree.Implicit) (hr : Roomy terms)
    (hbo : BodiesOk K terms) : ir.numbering.write_implicits terms literals list ⦃ r =>
      AllImplicits K terms list.val list.val.length r ⦄ := by
  unfold ir.numbering.write_implicits ir.numbering.write_implicits_loop
  have hempty : (Array.to_slice (Std.Array.empty ir.numbering.Placed)).val = [] := by
    have : (Std.Array.empty ir.numbering.Placed).val = [] :=
      List.length_eq_zero_iff.mp (Std.Array.empty ir.numbering.Placed).property
    simp [this]
  simp only [lift, bind_ok]
  have hknown : Knows K ⟨Array.to_slice (Std.Array.empty ir.numbering.Placed), literals⟩ :=
    ⟨hempty.trans hplaced.symm, hliterals⟩
  apply loop.spec_decr_nat (measure := fun (q : Option ir.numbering.WrittenImplicits × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllImplicits K terms list.val q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.write_implicits_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      unfold ir.numbering.then_implicit
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_implicit_spec K terms _ hknown hbo list.val i.val w z hr
          (by simp [hz, hlt]) list.property as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi']
        exact hr'
    · simp only [spec_ok]
      have : i.val = list.val.length := by scalar_tac
      rw [← this]; exact hr
  · exact ⟨by simp, List.prefix_refl _, hr, by simp, by simp, by simp⟩

/-- What is written of the literal arguments of a definition so far. -/
structure Literals (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Literal)
    (i : Nat) (w : ir.numbering.WrittenLiterals) : Prop where
  before : start.val <+: w.terms.val
  terms : Roomy w.terms
  length : w.places.val.length = i
  whole : ∀ l ∈ list.take i, K.Trees l.terms.val 1
  written : Small w.terms → ∀ p : Program, Continues K.site.definitions w.terms p →
    ∀ (j : Nat) e l T, w.places.val[j]? = some e → list[j]? = some l →
      TreeTerm K.site l.terms.val T → WrittenTerm p K.site.count e T

/-- What the literal arguments of a definition give. -/
def AllLiterals (K : Context) (start : alloc.vec.Vec Node) (list : List ir.tree.Literal)
    (i : Nat) : Option ir.numbering.WrittenLiterals → Prop
  | some w => Literals K start list i w
  | none => ∃ l ∈ list, ¬ K.Trees l.terms.val 1

theorem write_literal_spec (K : Context) (start : alloc.vec.Vec Node) (site : ir.numbering.Site)
    (hknown : Knows K site.known) (hbo : BodiesOk K start) (list : List ir.tree.Literal) (i : Nat)
    (w : ir.numbering.WrittenLiterals) (l : ir.tree.Literal) (h : Literals K start list i w)
    (hl : list[i]? = some l) (hmax : list.length ≤ Usize.max) :
    ir.numbering.write_literal w site l ⦃ r => AllLiterals K start list (i + 1) r ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hl).1
  have hlen := h.length
  unfold ir.numbering.write_literal
  have hw := write_spec K w.terms site.scope site.known hknown (alloc.vec.Vec.deref l.terms)
    h.terms (hbo.later h.before)
  rw [deref_val] at hw
  step with hw as ⟨r, hr⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact ⟨l, List.mem_of_getElem? hl, hr⟩
  | some e =>
    obtain ⟨ht, hp, hr, -, hw⟩ := hr
    simp only
    step as ⟨ps, hps⟩
    refine ⟨h.before.trans hp, hr, by simp [hps, hlen], ?_, ?_⟩
    · intro y hy
      rw [take_next hl, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h.whole y hy
      · exact ht
    · intro hs p hpp j y l' T hy hl' hT
      rw [hps] at hy
      rcases snoc_cases hlen hy with ⟨_, hy⟩ | ⟨rfl, rfl⟩
      · exact h.written (small_before hp hs) p (hpp.earlier hp) j y l' T hy hl' hT
      · rw [hl] at hl'
        cases hl'
        exact hw hs T hT p hpp

theorem write_literals_spec (K : Context) (terms : alloc.vec.Vec Node) (site : ir.numbering.Site)
    (hknown : Knows K site.known) (hbo : BodiesOk K terms) (list : Slice ir.tree.Literal)
    (hr : Roomy terms) : ir.numbering.write_literals terms site list ⦃ r =>
      AllLiterals K terms list.val list.val.length r ⦄ := by
  unfold ir.numbering.write_literals ir.numbering.write_literals_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.numbering.WrittenLiterals × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllLiterals K terms list.val q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.write_literals_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨l, hl⟩
      unfold ir.numbering.then_literal
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_literal_spec K terms site hknown hbo list.val i.val w l hr
          (by simp [hl, hlt]) list.property as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi']
        exact hr'
    · simp only [spec_ok]
      have : i.val = list.val.length := by scalar_tac
      rw [← this]; exact hr
  · exact ⟨by simp, List.prefix_refl _, hr, by simp, by simp, by simp⟩

/-! ## Programs -/

theorem applications_from_spec (terms : Slice Node) (first : Usize)
    (hf : first.val ≤ terms.val.length) :
    ∃ v, ir.numbering.applications_from terms first = ok v := by
  have h : ir.numbering.applications_from terms first ⦃ fun _ => True ⦄ := by
    unfold ir.numbering.applications_from ir.numbering.applications_from_loop
    have hmax := terms.property
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec Usize × Usize) => terms.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ terms.val.length ∧ q.1.val.length ≤ q.2.val)
    · rintro ⟨r, e⟩ ⟨he, hl⟩
      simp only at he hl
      unfold ir.numbering.applications_from_loop.body
      simp only
      split_ifs with hc
      · have hlt : e.val < terms.val.length := by scalar_tac
        step as ⟨node, hnode⟩
        have hb : ∃ b, ir.numbering.is_apply node = ok b := by
          unfold ir.numbering.is_apply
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
    ∃ v, ir.numbering.operators_from terms first = ok v := by
  have h : ir.numbering.operators_from terms first ⦃ fun _ => True ⦄ := by
    unfold ir.numbering.operators_from ir.numbering.operators_from_loop
    have hmax := terms.property
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec Usize × Usize) => terms.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ terms.val.length ∧ q.1.val.length ≤ q.2.val)
    · rintro ⟨r, e⟩ ⟨he, hl⟩
      simp only at he hl
      unfold ir.numbering.operators_from_loop.body
      simp only
      split_ifs with hc
      · have hlt : e.val < terms.val.length := by scalar_tac
        step as ⟨node, hnode⟩
        have hb : ∃ b, ir.numbering.is_each node = ok b := by
          unfold ir.numbering.is_each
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

theorem capped_spec (a b : Usize) : ∃ r, ir.numbering.capped a b = ok r := by
  have h : ir.numbering.capped a b ⦃ fun _ => True ⦄ := by
    unfold ir.numbering.capped
    simp only [ir.numbering.ROOM]
    split_ifs
    · step as ⟨r, _⟩
    · simp only [spec_ok]
    · simp only [spec_ok]
  obtain ⟨r, hr, _⟩ := spec_imp_exists h
  exact ⟨r, hr⟩

theorem element_of_spec (body : ir.tree.Body) : ∃ r, ir.numbering.element_of body = ok r := by
  have h : ir.numbering.element_of body ⦃ fun _ => True ⦄ := by
    unfold ir.numbering.element_of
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
structure Bodies (S : TreeSite) (literals : List (alloc.vec.Vec Usize)) (start : alloc.vec.Vec Node)
    (i : Nat) (w : ir.numbering.WrittenBodies) : Prop where
  before : start.val <+: w.terms.val
  terms : Roomy w.terms
  length : w.bodies.val.length = i
  whole : ∀ (j : Nat) body, j < i → S.bodies[j]? = some body →
    Trees S.definitions S.before j body.terms.val 1
  ok : BodiesOk ⟨S, w.bodies.val, literals⟩ w.terms

/-- What the bodies of a definition give. -/
def AllBodies (S : TreeSite) (literals : List (alloc.vec.Vec Usize)) (start : alloc.vec.Vec Node)
    (i : Nat) : Option ir.numbering.WrittenBodies → Prop
  | some w => Bodies S literals start i w
  | none => ∃ (j : Nat) (body : ir.tree.Body), S.bodies[j]? = some body ∧
      ¬ Trees S.definitions S.before j body.terms.val 1

theorem write_body_spec (S : TreeSite) (literals : Slice (alloc.vec.Vec Usize))
    (start : alloc.vec.Vec Node) (first : Usize) (list : Slice ir.tree.Body)
    (hlist : list.val = S.bodies) (i : Nat) (w : ir.numbering.WrittenBodies) (z : ir.tree.Body)
    (h : Bodies S literals.val start i w) (hz : list.val[i]? = some z) :
    ir.numbering.write_body w literals first (Slice.len list) z ⦃ r =>
      AllBodies S literals.val start (i + 1) r ⦄ := by
  have hi : i < list.val.length := (List.getElem?_eq_some_iff.mp hz).1
  have hlen := h.length
  have hmax := list.property
  unfold ir.numbering.write_body
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  obtain ⟨scope, hscope⟩ := capped_spec first i2
  simp only [hscope, bind_ok]
  have hw := write_spec ⟨S, w.bodies.val, literals.val⟩ w.terms scope
    ⟨alloc.vec.Vec.deref w.bodies, literals⟩ ⟨deref_val _, rfl⟩ (alloc.vec.Vec.deref z.terms)
    h.terms h.ok
  rw [deref_val] at hw
  step with hw as ⟨r, hr⟩
  cases r with
  | none =>
    simp only [spec_ok]
    rw [hlist] at hz
    refine ⟨i, z, hz, ?_⟩
    rw [← hlen]
    exact hr
  | some e =>
    obtain ⟨ht, hp, hr, -, hw⟩ := hr
    simp only [Context.Trees] at ht
    rw [hlen] at ht
    have hz' := hz
    rw [hlist] at hz'
    obtain ⟨el, hel⟩ := element_of_spec z
    simp only [hel, bind_ok]
    step as ⟨ps, hps⟩
    refine ⟨h.before.trans hp, hr, by simp [hps, hlen], ?_, ?_, ?_, h.ok.literals.later hp⟩
    · intro j body hj hbody
      rcases Nat.lt_or_ge j i with hlt | hge
      · exact h.whole j body hlt hbody
      · obtain rfl : j = i := by omega
        rw [hz'] at hbody
        obtain rfl := Option.some.inj hbody
        exact ht
    · simp [hps, hlen, ← hlist]
      omega
    · intro hs b pl body hb hbody T hT p hpre
      simp only [hps] at hb
      rcases snoc_cases hlen hb with ⟨_, hb⟩ | ⟨rfl, rfl⟩
      · exact (h.ok.later hp).written hs b pl body hb hbody T hT p hpre
      · simp only at hbody
        rw [hz'] at hbody
        obtain rfl := Option.some.inj hbody
        exact hw hs T hT p hpre

theorem write_bodies_spec (S : TreeSite) (terms : alloc.vec.Vec Node)
    (literals : Slice (alloc.vec.Vec Usize)) (first : Usize) (list : Slice ir.tree.Body)
    (hlist : list.val = S.bodies) (hr : Roomy terms)
    (hlit : LiteralsOk S.definitions S.before literals.val terms) :
    ir.numbering.write_bodies terms literals first list ⦃ r =>
      AllBodies S literals.val terms list.val.length r ⦄ := by
  unfold ir.numbering.write_bodies ir.numbering.write_bodies_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.numbering.WrittenBodies × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllBodies S literals.val terms q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.write_bodies_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      unfold ir.numbering.then_body
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_body_spec S literals terms first list hlist i.val w z hr (by simp [hz, hlt])
          as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi']
        exact hr'
    · simp only [spec_ok]
      have : i.val = list.val.length := by scalar_tac
      rw [← this]; exact hr
  · refine ⟨by simp, List.prefix_refl _, hr, by simp, ?_, by simp, ?_, hlit⟩
    · intro j body hj
      simp at hj
    · intro _ b pl body hb
      simp at hb

theorem variables_from_spec (types : Slice Ty) : ∃ v, ir.numbering.variables_from types = ok v := by
  have h : ir.numbering.variables_from types ⦃ fun _ => True ⦄ := by
    unfold ir.numbering.variables_from ir.numbering.variables_from_loop
    have hmax := types.property
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec Variable × Usize) => types.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ types.val.length ∧ q.1.val.length ≤ q.2.val)
    · rintro ⟨r, i⟩ ⟨hi, hl⟩
      simp only at hi hl
      unfold ir.numbering.variables_from_loop.body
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
def ScopesRoomy (s : ir.numbering.Scopes) : Prop :=
  s.scopes.val.length ≤ ir.numbering.ROOM.val ∧ s.«variables».val.length ≤ ir.numbering.ROOM.val

theorem with_bodies_spec (scopes : ir.numbering.Scopes) (d : Usize) (operators : Slice Usize)
    (bodies : Slice ir.tree.Body) (hs : ScopesRoomy scopes) :
    ir.numbering.with_bodies scopes d operators bodies ⦃ r => ScopesRoomy r ⦄ := by
  unfold ir.numbering.with_bodies ir.numbering.with_bodies_loop
  apply loop.spec_decr_nat
    (measure := fun (q : ir.numbering.Scopes × Usize) => q.2.val)
    (inv := fun q => q.2.val ≤ bodies.val.length ∧ ScopesRoomy q.1)
  · rintro ⟨s, left⟩ ⟨hl, hs1, hs2⟩
    simp only at hl hs1 hs2
    unfold ir.numbering.with_bodies_loop.body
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

theorem with_scopes_spec (scopes : ir.numbering.Scopes) (d : Usize) (hs : ScopesRoomy scopes) :
    ir.numbering.with_scopes scopes d ⦃ r => ScopesRoomy r ⦄ := by
  obtain ⟨h1, h2⟩ := hs
  unfold ir.numbering.with_scopes
  step as ⟨s1, _, hs1, _⟩
  step as ⟨v1, _, hv1, _⟩
  step as ⟨s2, _, hs2, _⟩
  step as ⟨v2, _, hv2, _⟩
  exact ⟨hs2, hv2⟩

/-- The scales that definitions give so far, among the terms. -/
structure Scales (ds : List ir.tree.Definition)
    (done : List (Nat × ir.tree.Definition × ir.tree.DefinedScale))
    (terms : alloc.vec.Vec Node) (scales : alloc.vec.Vec ir.numbering.GivenScale) : Prop where
  le : scales.val.length ≤ ir.numbering.ROOM.val
  few : Small terms → scales.val.length ≤ terms.val.length
  same : Small terms → ∀ p : Program, Continues ds terms p →
    List.Forall₂ (fun g a => g.definition.val = a.1 ∧ g.family = a.2.2.family ∧
      g.unit = a.2.2.unit ∧ ∀ T,
      TreeTerm (siteOf ds a.1 a.2.1) a.2.2.term.val T →
      WrittenTerm p a.2.1.parameters.val.length g.place T) scales.val done

theorem Scales.later {done : List (Nat × ir.tree.Definition × ir.tree.DefinedScale)}
    {terms terms' : alloc.vec.Vec Node} {scales : alloc.vec.Vec ir.numbering.GivenScale}
    (h : Scales ds done terms scales) (hp : terms.val <+: terms'.val) :
    Scales ds done terms' scales :=
  ⟨h.le, fun hs => (h.few (small_before hp hs)).trans hp.length_le,
    fun hs p hpp => h.same (small_before hp hs) p (hpp.earlier hp)⟩

/-- What the scales of a definition give. -/
def AllScales (K : Context) (start : alloc.vec.Vec Node)
    (done : List (Nat × ir.tree.Definition × ir.tree.DefinedScale)) (d : Nat)
    (z : ir.tree.Definition) (i : Nat) : Option ir.numbering.WrittenScales → Prop
  | some w => start.val <+: w.terms.val ∧ Roomy w.terms ∧
      Scales K.site.definitions (done ++ (z.scales.val.take i).map fun s => (d, z, s)) w.terms
        w.scales ∧
      ∀ s ∈ z.scales.val.take i, K.Trees s.term.val 1
  | none => ∃ s ∈ z.scales.val, ¬ K.Trees s.term.val 1

theorem write_scale_spec (K : Context) (start : alloc.vec.Vec Node)
    (done : List (Nat × ir.tree.Definition × ir.tree.DefinedScale)) (z : ir.tree.Definition)
    (site : ir.numbering.Site) (hK : siteOf K.site.definitions site.definition.val z = K.site)
    (hknown : Knows K site.known) (hb : BodiesOk K start) (i : Nat)
    (w : ir.numbering.WrittenScales) (s : ir.tree.DefinedScale)
    (h : AllScales K start done site.definition.val z i (some w)) (hs : z.scales.val[i]? = some s) :
    ir.numbering.write_scale w site s ⦃ r =>
      AllScales K start done site.definition.val z (i + 1) r ⦄ := by
  obtain ⟨hp0, hr0, hsc, hwh⟩ := h
  unfold ir.numbering.write_scale
  have hw := write_spec K w.terms site.scope site.known hknown (alloc.vec.Vec.deref s.term) hr0
    (hb.later hp0)
  rw [deref_val] at hw
  step with hw as ⟨r, hr⟩
  cases r with
  | none =>
    simp only [spec_ok]
    exact ⟨s, List.mem_of_getElem? hs, hr⟩
  | some e =>
    obtain ⟨ht, hp, hr, hgrow, hw⟩ := hr
    simp only
    step with added_spec w.scales ⟨site.definition, s.family, s.unit, e.place⟩ hsc.le
      as ⟨v, hv1, hv2, hv3, hv4⟩
    refine ⟨hp0.trans hp, hr, ⟨hv2, fun hsm => ?_, fun hsm p hpp => ?_⟩, ?_⟩
    · have := hsc.few (small_before hp hsm)
      have := hgrow hsm
      simp only at hv4 ⊢
      omega
    · have h1 := hsc.few (small_before hp hsm)
      have h2 := hgrow hsm
      have h3 : e.terms.val.length ≤ planning.sizes.SIZE.val := hsm
      have heq := hv3 (by omega)
      rw [heq, take_next hs, List.map_append, ← List.append_assoc]
      refine List.rel_append ?_ (.cons ⟨rfl, rfl, rfl, fun T hT => ?_⟩ .nil)
      · exact (hsc.later hp).same hsm p hpp
      · have := hw hsm T (by rw [← hK]; exact hT) p hpp
        rw [← hK] at this
        exact this
    · intro x hx
      rw [take_next hs, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hwh x hx
      · exact ht

theorem write_scales_spec (K : Context) (start : alloc.vec.Vec Node)
    (done : List (Nat × ir.tree.Definition × ir.tree.DefinedScale)) (z : ir.tree.Definition)
    (site : ir.numbering.Site) (hK : siteOf K.site.definitions site.definition.val z = K.site)
    (hknown : Knows K site.known) (hb : BodiesOk K start) (w : ir.numbering.WrittenScales)
    (hterms : w.terms = start) (hr : Roomy start)
    (hs : Scales K.site.definitions done start w.scales) :
    ir.numbering.write_scales w site (alloc.vec.Vec.deref z.scales) ⦃ r =>
      AllScales K start done site.definition.val z z.scales.val.length r ⦄ := by
  unfold ir.numbering.write_scales ir.numbering.write_scales_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.numbering.WrittenScales × Usize) =>
      z.scales.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ z.scales.val.length ∧
      AllScales K start done site.definition.val z q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.write_scales_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < z.scales.val.length := by simpa using hc
      step as ⟨s, hsv⟩
      unfold ir.numbering.then_scale
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_scale_spec K start done z site hK hknown hb i.val w s hr
          (by simp [hsv, hlt]) as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi']
        exact hr'
    · simp only [spec_ok]
      have : i.val = z.scales.val.length := by
        have : ¬ i.val < z.scales.val.length := by simpa using hc
        omega
      rw [← this]; exact hr
  · refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · rw [hterms]
    · rw [hterms]; exact hr
    · simpa [hterms] using hs
    · simp

theorem scalesOf_snoc (ds : List ir.tree.Definition) (z : ir.tree.Definition) :
    scalesOf (ds ++ [z]) = scalesOf ds ++ z.scales.val.map fun s => (ds.length, z, s) := by
  unfold scalesOf
  simp [List.zipIdx_append]

theorem scalesOf_mem {ds : List ir.tree.Definition}
    {a : Nat × ir.tree.Definition × ir.tree.DefinedScale} (h : a ∈ scalesOf ds) :
    ds[a.1]? = some a.2.1 := by
  unfold scalesOf at h
  obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp ha
  have := List.mem_zipIdx_iff_getElem?.mp hx
  exact this

/-- What is written of the definitions of a program so far. -/
structure Definitions (list : List ir.tree.Definition) (i : Nat) (w : ir.numbering.Numbering) :
    Prop where
  terms : Roomy w.terms
  scopes : w.scopes.val.length ≤ ir.numbering.ROOM.val
  binders : w.«variables».val.length ≤ ir.numbering.ROOM.val
  length : w.definitions.val.length = i
  counts : ∀ (j : Nat) y z, w.definitions.val[j]? = some y → list[j]? = some z →
    y.parameters.val.length = z.parameters.val.length
  scales : Scales list (scalesOf (list.take i)) w.terms w.scales
  literals : LiteralsOk list i w.literals.val w.terms
  whole : ∀ (j : Nat) z, j < i → list[j]? = some z → DefinitionWhole list j z
  written : Small w.terms → ∀ p : Program, Continues list w.terms p →
    ∀ (j : Nat) y z D, w.definitions.val[j]? = some y → list[j]? = some z →
      TreeDefinition list j z D → WrittenDefinition p y D

/-- What the definitions of a program give. -/
def AllDefinitions (list : List ir.tree.Definition) (i : Nat) :
    Option ir.numbering.Numbering → Prop
  | some w => Definitions list i w
  | none => ∃ (j : Nat) (z : ir.tree.Definition), list[j]? = some z ∧ ¬ DefinitionWhole list j z

/-- What a definition gives, after those before it, which have these literal arguments. -/
def AfterDefinition (list : List ir.tree.Definition) (i : Nat)
    (literals : List (alloc.vec.Vec Usize)) : Option ir.numbering.Finished → Prop
  | some w => ∀ v : alloc.vec.Vec (alloc.vec.Vec Usize), v.val = literals ++ [w.places] →
      Definitions list (i + 1) ⟨w.terms, w.scopes, w.«variables», w.definitions, w.scales, v⟩
  | none => ∃ (j : Nat) (z : ir.tree.Definition), list[j]? = some z ∧ ¬ DefinitionWhole list j z

/-- The literal arguments of one definition more are written. -/
theorem literals_more {list : List ir.tree.Definition} {i : Nat} {z : ir.tree.Definition}
    {literals : List (alloc.vec.Vec Usize)} {placed : List ir.numbering.Placed}
    {start : alloc.vec.Vec Node} {w : ir.numbering.WrittenLiterals} (hz : list[i]? = some z)
    (hold : LiteralsOk list i literals start)
    (h : Literals ⟨siteOf list i z, placed, literals⟩ start z.literals.val z.literals.val.length w) :
    LiteralsOk list (i + 1) (literals ++ [w.places]) w.terms := by
  have hlater := hold.later h.before
  refine ⟨by simp [hold.length], fun f ps hf => ?_, fun hs f ps d k e l hf hd he hl T hT p hp => ?_⟩
  · rcases snoc_cases hold.length hf with ⟨_, hf⟩ | ⟨rfl, rfl⟩
    · exact hold.counts f ps hf
    · exact ⟨z, hz, h.length⟩
  · rcases snoc_cases hold.length hf with ⟨_, hf⟩ | ⟨rfl, rfl⟩
    · exact hlater.written hs f ps d k e l hf hd he hl T hT p hp
    · rw [hz] at hd
      obtain rfl := Option.some.inj hd
      exact h.written hs p hp k e l T he hl hT

theorem write_rest_spec (terms : alloc.vec.Vec Node) (list : List ir.tree.Definition) (i : Nat)
    (w : ir.numbering.Numbering) (hterms : terms = w.terms) (h : Definitions list i w)
    (wb : ir.numbering.WrittenBodies) (first : Usize) (z : ir.tree.Definition)
    (hb : Bodies (siteOf list i z) w.literals.val terms z.bodies.val.length wb)
    (hfirst : first.val ≤ terms.val.length) (hz : list[i]? = some z)
    (hl : list.length ≤ Usize.max) :
    ir.numbering.write_rest ⟨w.definitions, w.scales⟩ ⟨w.scopes, w.«variables»⟩ wb
      (alloc.vec.Vec.deref w.literals) first z ⦃ r =>
      AfterDefinition list i w.literals.val r ⦄ := by
  subst hterms
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hz).1
  have hlen := h.length
  have hs : ScopesRoomy ⟨w.scopes, w.«variables»⟩ := ⟨h.scopes, h.binders⟩
  unfold ir.numbering.write_rest
  have hroom : w.scopes.val.length < Usize.max := by
    have := hs.1
    simp only [ir.numbering.ROOM] at this
    scalar_tac
  step with with_scopes_spec ⟨w.scopes, w.«variables»⟩ (alloc.vec.Vec.len w.definitions) hs
    as ⟨s2, hs2⟩
  have hn : wb.bodies.val.length = z.bodies.val.length := hb.length
  generalize hK : (⟨siteOf list i z, wb.bodies.val, w.literals.val⟩ : Context) = K at *
  have hsite : K.site = siteOf list i z := by rw [← hK]
  have hdefs : K.site.definitions = list := by rw [hsite]; rfl
  have hcount : K.site.count = z.parameters.val.length := by rw [hsite]; rfl
  have htrees : ∀ ts, K.Trees ts 1 ↔ Trees list i z.bodies.val.length ts 1 := by
    intro ts
    rw [← hK, ← hn]
    exact Iff.rfl
  have hbodies : BodiesOk K wb.terms := by rw [← hK]; exact hb.ok
  generalize hsiteR : (⟨alloc.vec.Vec.len w.definitions, alloc.vec.Vec.len w.scopes,
    ⟨alloc.vec.Vec.deref wb.bodies, alloc.vec.Vec.deref w.literals⟩⟩ : ir.numbering.Site) = site
  have hknown : Knows K site.known := by
    rw [← hK, ← hsiteR]
    exact ⟨deref_val _, deref_val _⟩
  have hsd : site.definition.val = i := by rw [← hsiteR]; simpa using hlen
  have hsc : site.scope.val < Usize.max := by rw [← hsiteR]; simpa using hroom
  have hps := write_parameters_spec K wb.terms site hknown hbodies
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
    step with write_outlets_none site (alloc.vec.Vec.deref z.outlets) as ⟨r, hr⟩
    subst hr
    simp only [spec_ok]
    exact ⟨i, z, hz, fun hwhole =>
      hd ⟨fun e he => (htrees _).mpr (hwhole.defaults x hx e he),
        fun e he => (htrees _).mpr (hwhole.owners x hx e he),
        fun c hc => (htrees _).mpr (hwhole.predicates x hx c hc)⟩⟩
  | some wp =>
    have hw : Parameters _ _ _ _ wp := hw
    have hos := write_outlets_spec K wp site hknown (hbodies.later hw.before)
      (alloc.vec.Vec.deref z.outlets)
      ⟨List.prefix_refl _, rfl, rfl, hw.terms, rfl, by simp [hw.outlets], by simp,
        by simp [hw.outlets]⟩
    rw [deref_val] at hos
    step with hos as ⟨r, hw'⟩
    cases r with
    | none =>
      simp only [spec_ok]
      obtain ⟨x, hx, hbx⟩ := hw'
      exact ⟨i, z, hz, fun hwhole => hbx ((htrees _).mpr (hwhole.bodies x hx))⟩
    | some wo =>
      have hw' : Outlets _ _ _ _ wo := hw'
      simp only
      unfold ir.numbering.write_bindings
      step as ⟨i1, hi1⟩
      have hprov := write_providers_spec K wo.terms i1 site.known hknown
        (alloc.vec.Vec.deref z.providers) hw'.terms (hbodies.later (hw.before.trans hw'.before))
      rw [deref_val] at hprov
      step with hprov as ⟨r, hv⟩
      cases r with
      | none =>
        simp only [spec_ok]
        obtain ⟨b, hbm, hbt⟩ := hv
        exact ⟨i, z, hz, fun hwhole => hbt ((htrees _).mpr (hwhole.providers b hbm))⟩
      | some wv =>
        have hv : Providers _ _ _ _ wv := hv
        simp only
        unfold ir.numbering.finish_definition
        have hwt : wb.terms.val <+: wv.terms.val := hw.before.trans (hw'.before.trans hv.before)
        have hsc := write_scales_spec K wv.terms (scalesOf (list.take i)) z site
          (by rw [hsd, hdefs]; exact hsite.symm) hknown (hbodies.later hwt) ⟨wv.terms, w.scales⟩ rfl
          hv.terms (by rw [hdefs]; exact h.scales.later (hb.before.trans hwt))
        step with hsc as ⟨r, hg⟩
        cases r with
        | none =>
          simp only [spec_ok]
          obtain ⟨x, hxm, hxt⟩ := hg
          exact ⟨i, z, hz, fun hwhole => hxt ((htrees _).mpr (hwhole.scales x hxm))⟩
        | some ws =>
          obtain ⟨hgp, hgr, hgs, hgw⟩ := hg
          simp only
          unfold ir.numbering.finish_literals
          have hls := write_literals_spec K ws.terms site hknown (hbodies.later (hwt.trans hgp))
            (alloc.vec.Vec.deref z.literals) hgr
          rw [deref_val] at hls
          step with hls as ⟨r, hlt⟩
          cases r with
          | none =>
            simp only [spec_ok]
            obtain ⟨x, hxm, hxt⟩ := hlt
            exact ⟨i, z, hz, fun hwhole => hxt ((htrees _).mpr (hwhole.literals x hxm))⟩
          | some wl =>
            have hlt : Literals _ _ _ _ wl := hlt
            simp only
            unfold ir.numbering.with_definition
            have hgl : ws.terms.val <+: wl.terms.val := hlt.before
            have hpl : wv.terms.val <+: wl.terms.val := hgp.trans hgl
            have hol : wo.terms.val <+: wl.terms.val := hv.before.trans hpl
            have hpre' : wp.terms.val <+: wl.terms.val := hw'.before.trans hol
            have hpre : w.terms.val <+: wl.terms.val := hb.before.trans (hw.before.trans hpre')
            have hle : first.val ≤ (alloc.vec.Vec.deref wl.terms).val.length := by
              rw [deref_val]
              exact hfirst.trans hpre.length_le
            obtain ⟨ops, hops⟩ := operators_from_spec (alloc.vec.Vec.deref wl.terms) first hle
            obtain ⟨apps, happs⟩ := applications_from_spec (alloc.vec.Vec.deref wl.terms) first hle
            simp only [hops, bind_ok]
            step with with_bodies_spec ⟨wo.scopes, wo.«variables»⟩ site.definition
              (alloc.vec.Vec.deref ops) (alloc.vec.Vec.deref z.bodies)
              ⟨by rw [hw'.scopes]; exact hw.scopes, by rw [hw'.binders]; exact hw.binders⟩
              as ⟨s3, hs3⟩
            step as ⟨i2, hi2⟩
            simp only [happs, bind_ok]
            step as ⟨ds, hds⟩
            have hl1 : wo.parameters.val.length = z.parameters.val.length := by
              rw [hw'.parameters, hw.length]
            intro v hvl
            refine ⟨hlt.terms, hs3.1, hs3.2, by simp [hds, hlen], ?_, ?_, ?_, ?_, ?_⟩
            · intro j y z' hy hz'
              simp only [hds] at hy
              rcases snoc_cases hlen hy with ⟨_, hy⟩ | ⟨rfl, rfl⟩
              · exact h.counts j y z' hy hz'
              · rw [hz] at hz'
                cases hz'
                exact hl1
            · rw [take_next hz, scalesOf_snoc]
              have hli : (list.take i).length = i := by
                rw [List.length_take]; omega
              rw [hli]
              have := hgs.later hgl
              rw [List.take_length, hsd, hdefs] at this
              exact this
            · simp only [hvl]
              refine literals_more (placed := wb.bodies.val) hz
                (h.literals.later (hb.before.trans (hwt.trans hgp))) ?_
              rw [hK]
              exact hlt
            · intro j y hj hy
              rcases Nat.lt_or_ge j i with hji | hji
              · exact h.whole j y hji hy
              · obtain rfl : j = i := by omega
                rw [hz] at hy
                obtain rfl := Option.some.inj hy
                have h1 := fun x hx => hw.whole x (by rw [List.take_length]; exact hx)
                have h2 := fun x hx => hw'.whole x (by rw [List.take_length]; exact hx)
                have h3 := fun x hx => hv.whole x (by rw [List.take_length]; exact hx)
                have h4 := fun x hx => hgw x (by rw [List.take_length]; exact hx)
                have h5 := fun x hx => hlt.whole x (by rw [List.take_length]; exact hx)
                exact ⟨fun k body hbody => hb.whole k body
                    (List.getElem?_eq_some_iff.mp hbody).1 hbody,
                  fun x hx e he => (htrees _).mp ((h1 x hx).1 e he),
                  fun x hx e he => (htrees _).mp ((h1 x hx).2.1 e he),
                  fun x hx c hc => (htrees _).mp ((h1 x hx).2.2 c hc),
                  fun x hx => (htrees _).mp (h2 x hx), fun x hx => (htrees _).mp (h3 x hx),
                  fun x hx => (htrees _).mp (h4 x hx), fun x hx => (htrees _).mp (h5 x hx)⟩
            · intro hsm p hpp j y z' D hy hz' hD
              simp only [hds] at hy
              rcases snoc_cases hlen hy with ⟨_, hy⟩ | ⟨rfl, rfl⟩
              · exact h.written (small_before hpre hsm) p (hpp.earlier hpre) j y z' D hy hz' hD
              · rw [hz] at hz'
                cases hz'
                have hso := small_before hol hsm
                have hsv := small_before hpl hsm
                have hpp' : Continues K.site.definitions wl.terms p := by rw [hdefs]; exact hpp
                refine ⟨?_, ?_, ?_⟩
                · simp only [hl1]
                  obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hD.providers
                  refine List.forall₂_iff_get.mpr ⟨hv.length.trans hlen, fun i h1 h2 => ?_⟩
                  have hi : i < z.providers.val.length := by omega
                  obtain ⟨himp, hbody⟩ := hv.written hsv p (hpp'.earlier hpl) i
                    (wv.providers.val[i]) z.providers.val[i] (by simp) (by simp)
                  rw [hsite] at hbody
                  obtain ⟨hl', ht'⟩ := hall i hi h2
                  exact ⟨by simpa [himp] using hl', hbody _ ht'⟩
                · simp only [hl1]
                  obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hD.parameters
                  refine List.forall₂_iff_get.mpr ⟨hl1.trans hlen, fun i h1 h2 => ?_⟩
                  have hi : i < z.parameters.val.length := by omega
                  rw [← hcount]
                  refine hw.written (small_before hpre' hsm) p (hpp'.earlier hpre') i _
                    z.parameters.val[i] _ ?_ ?_ (by rw [hsite]; exact hall i hi h2)
                  · rw [← hw'.parameters]; simp
                  · simp
                · simp only [hl1]
                  obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hD.results
                  have hlo : wo.outlets.val.length = z.outlets.val.length := hw'.length
                  refine List.forall₂_iff_get.mpr ⟨hlo.trans hlen, fun i h1 h2 => ?_⟩
                  have hi : i < z.outlets.val.length := by omega
                  obtain ⟨hlabel, hbody⟩ := hw'.written hso p (hpp'.earlier hol) i
                    (wo.outlets.val[i]) z.outlets.val[i] (by simp) (by simp)
                  rw [hsite] at hbody
                  obtain ⟨hl', ht'⟩ := hall i hi h2
                  exact ⟨by simpa [hlabel] using hl', hbody _ ht'⟩

theorem write_definition_spec (list : List ir.tree.Definition) (i : Nat)
    (w : ir.numbering.Numbering) (z : ir.tree.Definition) (h : Definitions list i w)
    (hz : list[i]? = some z) (hl : list.length ≤ Usize.max) :
    ir.numbering.write_definition w z ⦃ r => AllDefinitions list (i + 1) r ⦄ := by
  have hi : i < list.length := (List.getElem?_eq_some_iff.mp hz).1
  unfold ir.numbering.write_definition
  obtain ⟨c1, hc1⟩ := capped_spec (alloc.vec.Vec.len w.scopes) 2#usize
  obtain ⟨c2, hc2⟩ := capped_spec c1 (alloc.vec.Vec.len z.parameters)
  simp only [hc1, hc2, bind_ok]
  have hb := write_bodies_spec (siteOf list i z) w.terms (alloc.vec.Vec.deref w.literals) c2
    (alloc.vec.Vec.deref z.bodies) (deref_val _) h.terms (by rw [deref_val]; exact h.literals)
  rw [deref_val, deref_val] at hb
  step with hb as ⟨r, hb⟩
  cases r with
  | none =>
    simp only [spec_ok]
    obtain ⟨j, body, hbody, ht⟩ := hb
    exact ⟨i, z, hz, fun hwhole => ht (hwhole.operators j body hbody)⟩
  | some wb =>
    simp only
    step with write_rest_spec w.terms list i w rfl h wb (alloc.vec.Vec.len w.terms) z hb (by simp)
      hz hl as ⟨r, hr⟩
    unfold ir.numbering.with_literals
    cases r with
    | none =>
      simp only [spec_ok]
      exact hr
    | some f =>
      simp only
      have hlen := h.literals.length
      step with pushed_spec w.literals f.places (by omega) as ⟨v, hv⟩
      exact hr v hv

theorem write_definitions_spec (w : ir.numbering.Numbering) (list : Slice ir.tree.Definition)
    (h : Definitions list.val 0 w) : ir.numbering.write_definitions w list ⦃ r =>
      AllDefinitions list.val list.val.length r ⦄ := by
  unfold ir.numbering.write_definitions ir.numbering.write_definitions_loop
  apply loop.spec_decr_nat (measure := fun (q : Option ir.numbering.Numbering × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ AllDefinitions list.val q.2.val q.1)
  · rintro ⟨r, d⟩ ⟨hd, hr⟩
    simp only at hd hr ⊢
    unfold ir.numbering.write_definitions_loop.body
    simp only
    split_ifs with hc
    · have hlt : d.val < list.val.length := by scalar_tac
      step as ⟨z, hz⟩
      unfold ir.numbering.then_definition
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨d', hd'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some w =>
        simp only
        step with write_definition_spec list.val d.val w z hr (by simp [hz, hlt])
          list.property as ⟨r', hr'⟩
        step as ⟨d', hd'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hd']
        exact hr'
    · simp only [spec_ok]
      have : d.val = list.val.length := by scalar_tac
      rw [← this]; exact hr
  · exact ⟨by simp, h⟩

/-! ## Families -/

theorem declarers_spec (scales : Slice ir.numbering.GivenScale) (family unit : Usize) :
    ir.numbering.declarers scales family unit ⦃ r => r.val =
      (scales.val.filter fun g => decide (g.family = family ∧ g.unit = unit)).map
        fun g => ⟨g.definition, g.place⟩ ⦄ := by
  unfold ir.numbering.declarers ir.numbering.declarers_loop
  have hmax := scales.property
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Declarer × Usize) => scales.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ scales.val.length ∧ q.1.val.length ≤ q.2.val ∧ q.1.val =
      ((scales.val.take q.2.val).filter fun g => decide (g.family = family ∧ g.unit = unit)).map
        fun g => ⟨g.definition, g.place⟩)
  · rintro ⟨r, i⟩ ⟨hi, hl, h⟩
    simp only at hi hl h
    unfold ir.numbering.declarers_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < scales.val.length := by scalar_tac
      step as ⟨g, hg⟩
      have htake := take_next (l := scales.val) (i := i.val) (x := g)
        (by rw [hg]; exact List.getElem?_eq_getElem _)
      by_cases h1 : g.family = family
      · by_cases h2 : g.unit = unit
        · simp only [h1, h2, ite_true]
          step as ⟨r', hr'⟩
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, by simp [hr', hi']; omega, ?_, by scalar_tac⟩
          rw [hr', hi', htake, List.filter_append, List.map_append, ← h]
          simp [h1, h2]
        · simp only [h1, h2, ite_true, ite_false, bind_ok]
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, by omega, ?_, by scalar_tac⟩
          rw [hi', htake, List.filter_append, List.map_append, ← h]
          simp [h2]
      · simp only [h1, ite_false, bind_ok]
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, by omega, ?_, by scalar_tac⟩
        rw [hi', htake, List.filter_append, List.map_append, ← h]
        simp [h1]
    · simp only [spec_ok]
      have : i.val = scales.val.length := by scalar_tac
      rw [this, List.take_length] at h
      exact h
  · exact ⟨by simp, by simp, by simp⟩

theorem forall_filter {α β : Type} {R : α → β → Prop} {f : α → Bool} {g : β → Bool}
    (hfg : ∀ a b, R a b → f a = g b) : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
    List.Forall₂ R (xs.filter f) (ys.filter g)
  | [], [], _ => .nil
  | x :: xs, y :: ys, .cons hxy hrest => by
    have ih := forall_filter hfg hrest
    rw [List.filter_cons, List.filter_cons, hfg x y hxy]
    split_ifs
    · exact .cons hxy ih
    · exact ih

theorem forall_trans {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop} :
    ∀ {xs : List α} {ys : List β} {zs : List γ},
    (∀ a b c, b ∈ ys → R a b → S b c → T a c) → List.Forall₂ R xs ys → List.Forall₂ S ys zs →
    List.Forall₂ T xs zs
  | [], [], [], _, _, _ => .nil
  | _ :: _, _ :: _, _ :: _, h, .cons h1 h2, .cons h3 h4 =>
    .cons (h _ _ _ (by simp) h1 h3) (forall_trans (fun a b c hb => h a b c (by simp [hb])) h2 h4)

theorem unit_of_spec (scales : Slice ir.numbering.GivenScale) (family unit : Usize)
    (scale : ir.tree.Scale) : ir.numbering.unit_of scales family unit scale ⦃ y =>
      match scale with
      | .Literal q => y.scale = .Literal q
      | .Dynamic => ∃ ds, y.scale = .Dynamic ds ∧ ds.val =
        (scales.val.filter fun g => decide (g.family = family ∧ g.unit = unit)).map
          fun g => ⟨g.definition, g.place⟩ ⦄ := by
  unfold ir.numbering.unit_of
  cases scale with
  | Literal q => simp [rational_clone_eq]
  | Dynamic =>
    simp only
    step with declarers_spec scales family unit as ⟨v, hv⟩
    exact ⟨v, rfl, hv⟩

/-- The units of a family, with what their scales are. -/
def FamilyUnits (scales : List ir.numbering.GivenScale) (F : Usize) (units : List ir.program.Unit)
    (xs : List ir.tree.Scale) : Prop :=
  units.length = xs.length ∧ ∀ (u : Usize) y s, units[u.val]? = some y →
    xs[u.val]? = some s → match s with
      | .Literal q => y.scale = .Literal q
      | .Dynamic => ∃ ds, y.scale = .Dynamic ds ∧ ds.val =
        (scales.filter fun g => decide (g.family = F ∧ g.unit = u)).map
          fun g => ⟨g.definition, g.place⟩

theorem family_of_spec (scales : Slice ir.numbering.GivenScale) (F : Usize) (f : ir.tree.Family) :
    ir.numbering.family_of scales F f ⦃ r => FamilyUnits scales.val F r.units.val f.units.val ⦄ := by
  unfold ir.numbering.family_of
  have hmax := f.units.property
  have hloop : ir.numbering.family_of_loop scales F f (alloc.vec.Vec.new ir.program.Unit) 0#usize
      ⦃ r => FamilyUnits scales.val F r.2.val f.units.val ⦄ := by
    unfold ir.numbering.family_of_loop
    apply loop.spec_decr_nat
      (measure := fun (q : alloc.vec.Vec ir.program.Unit × Usize) => f.units.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ f.units.val.length ∧
        FamilyUnits scales.val F q.1.val (f.units.val.take q.2.val))
    · rintro ⟨r, u⟩ ⟨hu, hl, h⟩
      simp only at hu hl h
      have hlu : r.val.length = u.val := by rw [hl, List.length_take]; omega
      unfold ir.numbering.family_of_loop.body
      simp only
      split_ifs with hc
      · have hlt : u.val < f.units.val.length := by scalar_tac
        step as ⟨s, hs⟩
        have hsu : f.units.val[u.val]? = some s := by rw [hs]; exact List.getElem?_eq_getElem _
        step with unit_of_spec scales F u s as ⟨y, hy⟩
        step as ⟨r', hr'⟩
        step as ⟨u', hu'⟩
        refine ⟨by scalar_tac, ⟨?_, ?_⟩, by scalar_tac⟩
        · rw [hr', hu', List.length_append, List.length_take, hlu]
          simp
          omega
        · intro k y' s' hy' hs'
          rw [hr'] at hy'
          rw [hu', take_next hsu] at hs'
          rcases snoc_cases hlu hy' with ⟨hk, hy'⟩ | ⟨hk, rfl⟩
          · rw [List.getElem?_append_left (by rw [List.length_take]; omega)] at hs'
            exact h k y' s' hy' hs'
          · have hku : k = u := UScalar.eq_of_val_eq hk
            subst hku
            rw [List.getElem?_append_right (by rw [List.length_take]; omega)] at hs'
            have h0 : k.val - (f.units.val.take k.val).length = 0 := by
              rw [List.length_take]; omega
            rw [h0] at hs'
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hs'
            subst hs'
            exact hy
      · simp only [spec_ok]
        have : u.val = f.units.val.length := by scalar_tac
        rw [this, List.take_length] at hl h
        exact ⟨hl, h⟩
    · refine ⟨by simp, by simp, fun k y s hy => ?_⟩
      simp at hy
  step with hloop as ⟨kind, us, h⟩
  exact h

theorem families_of_spec (scales : Slice ir.numbering.GivenScale) (fs : Slice ir.tree.Family) :
    ir.numbering.families_of scales fs ⦃ r => r.val.length = fs.val.length ∧
      ∀ (F : Usize) y f, r.val[F.val]? = some y → fs.val[F.val]? = some f →
        FamilyUnits scales.val F y.units.val f.units.val ⦄ := by
  unfold ir.numbering.families_of ir.numbering.families_of_loop
  have hmax := fs.property
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Family × Usize) => fs.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ fs.val.length ∧ q.1.val.length = q.2.val ∧
      ∀ (F : Usize) y f, q.1.val[F.val]? = some y → fs.val[F.val]? = some f →
        FamilyUnits scales.val F y.units.val f.units.val)
  · rintro ⟨r, i⟩ ⟨hi, hl, h⟩
    simp only at hi hl h
    unfold ir.numbering.families_of_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < fs.val.length := by scalar_tac
      step as ⟨f, hf⟩
      have hfi : fs.val[i.val]? = some f := by rw [hf]; exact List.getElem?_eq_getElem _
      step with family_of_spec scales i f as ⟨y, hy⟩
      step as ⟨r', hr'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, by simp [hr', hl, hi'], ?_, by scalar_tac⟩
      intro F y' f' hy' hf'
      rw [hr'] at hy'
      rcases snoc_cases hl hy' with ⟨_, hy'⟩ | ⟨hk, rfl⟩
      · exact h F y' f' hy' hf'
      · have hFi : F = i := UScalar.eq_of_val_eq hk
        subst hFi
        rw [hfi] at hf'
        obtain rfl := Option.some.inj hf'
        exact hy
    · simp only [spec_ok]
      have : i.val = fs.val.length := by scalar_tac
      exact ⟨by omega, h⟩
  · exact ⟨by simp, by simp, by simp⟩

/-- The scale of a unit is written for that of its tree. -/
theorem scale_written {p : Program} {ds : List ir.tree.Definition} {terms : alloc.vec.Vec Node}
    {scales : alloc.vec.Vec ir.numbering.GivenScale} (hs : Scales ds (scalesOf ds) terms scales)
    (hsmall : Small terms) (hpre : Continues ds terms p)
    (hlen : p.definitions.val.length = ds.length) {F u : Usize} {y : ir.program.Unit}
    {s : ir.tree.Scale} {s' : Meaning.Scale}
    (hy : match s with
      | .Literal q => y.scale = .Literal q
      | .Dynamic => ∃ xs, y.scale = .Dynamic xs ∧ xs.val =
        (scales.val.filter fun g => decide (g.family = F ∧ g.unit = u)).map
          fun g => ⟨g.definition, g.place⟩)
    (ht : TreeScale ds F.val u.val s s') : WrittenScale p y.scale s' := by
  cases ht with
  | literal =>
    simp only at hy
    rw [hy]
    exact .literal
  | dynamic hall =>
    simp only at hy
    obtain ⟨xs, hyx, hxs⟩ := hy
    rw [hyx]
    refine .dynamic ?_
    rw [hxs]
    refine List.forall₂_map_left_iff.mpr ?_
    have hfil := forall_filter (f := fun g : ir.numbering.GivenScale =>
        decide (g.family = F ∧ g.unit = u))
      (g := fun a : Nat × ir.tree.Definition × ir.tree.DefinedScale =>
        decide (a.2.2.family.val = F.val ∧ a.2.2.unit.val = u.val))
      (fun g a hga => by
        obtain ⟨-, h1, h2, -⟩ := hga
        have e1 : g.family = F ↔ a.2.2.family.val = F.val := by
          rw [h1]; exact UScalar.eq_equiv _ _
        have e2 : g.unit = u ↔ a.2.2.unit.val = u.val := by
          rw [h2]; exact UScalar.eq_equiv _ _
        simp [e1, e2]) (hs.same hsmall p hpre)
    refine forall_trans ?_ hfil hall
    intro g a x ha hga hax
    obtain ⟨hd, -, -, hw⟩ := hga
    have hmem := scalesOf_mem (List.mem_filter.mp ha).1
    have hlt := (List.getElem?_eq_some_iff.mp hmem).1
    have hdef := List.getElem?_eq_getElem (l := p.definitions.val) (i := a.1) (by omega)
    refine ⟨hd.trans hax.1, _, by simp only [hd]; exact hdef, ?_⟩
    rw [hpre.counts a.1 _ _ hdef hmem]
    exact hw _ hax.2

/-! ## Everything is used -/

/-- The body that the next of so many operators has, when those have these bodies after one. -/
def nextBody (n : Nat) : Option Nat → List Nat → Option Nat :=
  List.foldl fun o b => o.bind fun m => if b = m ∧ m < n then some (m + 1) else none

theorem nextBody_none (n : Nat) (bs : List Nat) : nextBody n none bs = none := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact ih

/-- All bodies are used when the operators have them in order, each once. -/
theorem nextBody_range {n m : Nat} {bs : List Nat} (hm : m ≤ n) :
    nextBody n (some m) bs = some n ↔ bs = List.range' m (n - m) := by
  induction bs generalizing m with
  | nil =>
    have e : nextBody n (some m) [] = some m := rfl
    rw [e, Option.some_inj]
    constructor
    · rintro rfl
      simp
    · intro h
      have := congrArg List.length h
      simp only [List.length_nil, List.length_range'] at this
      omega
  | cons b bs ih =>
    have e : nextBody n (some m) (b :: bs) =
        nextBody n (if b = m ∧ m < n then some (m + 1) else none) bs := rfl
    rw [e]
    split_ifs with h
    · obtain ⟨rfl, hlt⟩ := h
      rw [ih hlt, show n - b = (n - (b + 1)) + 1 by omega, List.range'_succ]
      simp
    · rw [nextBody_none]
      simp only [reduceCtorEq, false_iff]
      intro hr
      rcases Nat.lt_or_ge m n with hlt | hge
      · rw [show n - m = (n - (m + 1)) + 1 by omega, List.range'_succ] at hr
        exact h ⟨(List.cons.inj hr).1, hlt⟩
      · rw [show n - m = 0 by omega] at hr
        simp at hr

/-- An application in the terms has the literal argument. -/
def Binds (ts : List ir.tree.Term) (f k : Nat) : Prop :=
  ∃ x ∈ ts, ∃ a, x.form = .Apply a ∧ a.definition.val = f ∧
    ∃ b ∈ a.arguments.val, ∃ n, b.literal = some n ∧ n.val = k

theorem binds_append {ts us : List ir.tree.Term} {f k : Nat} :
    Binds (ts ++ us) f k ↔ Binds ts f k ∨ Binds us f k := by
  simp only [Binds, List.mem_append, or_and_right, exists_or]

/-- What is seen of a literal argument. -/
def usedAt (used : alloc.vec.Vec (alloc.vec.Vec Bool)) (f k : Nat) : Option Bool :=
  (used.val[f]?).bind fun v => v.val[k]?

open Classical in
/-- What is seen of literal arguments more. -/
def Marks (a : alloc.vec.Vec (alloc.vec.Vec Bool)) (bound : Nat → Nat → Prop)
    (b : alloc.vec.Vec (alloc.vec.Vec Bool)) : Prop :=
  ∀ f k, usedAt b f k = (usedAt a f k).map fun u => u || decide (bound f k)

theorem Marks.same (a : alloc.vec.Vec (alloc.vec.Vec Bool)) : Marks a (fun _ _ => False) a :=
  fun f k => by simp

theorem Marks.trans {a b c : alloc.vec.Vec (alloc.vec.Vec Bool)} {P Q : Nat → Nat → Prop}
    (h : Marks a P b) (h' : Marks b Q c) : Marks a (fun f k => P f k ∨ Q f k) c := fun f k => by
  rw [h' f k, h f k, Option.map_map]
  congr 1
  funext u
  by_cases hp : P f k <;> by_cases hq : Q f k <;> simp [hp, hq]

theorem Marks.congr {a b : alloc.vec.Vec (alloc.vec.Vec Bool)} {P Q : Nat → Nat → Prop}
    (h : Marks a P b) (hc : ∀ f k, P f k ↔ Q f k) : Marks a Q b := fun f k => by
  obtain rfl : P = Q := funext fun f => funext fun k => propext (hc f k)
  exact h f k

/-- What is seen of terms more. -/
structure Sees (a : ir.numbering.Seen) (ts : List ir.tree.Term) (b : ir.numbering.Seen) : Prop where
  bodies : b.bodies = a.bodies
  next : b.next.map (·.val) =
    nextBody a.bodies.val (a.next.map (·.val)) (ts.filterMap fun x => bodyOf x.form)
  used : Marks a.used (Binds ts) b.used

theorem Sees.same (a : ir.numbering.Seen) : Sees a [] a :=
  ⟨rfl, rfl, (Marks.same _).congr fun f k => by simp [Binds]⟩

theorem Sees.trans {a b c : ir.numbering.Seen} {ts us : List ir.tree.Term} (h : Sees a ts b)
    (h' : Sees b us c) : Sees a (ts ++ us) c :=
  ⟨h'.bodies.trans h.bodies, by
    rw [h'.next, h.bodies, h.next, List.filterMap_append]
    exact (List.foldl_append ..).symm,
    (h.used.trans h'.used).congr fun f k => binds_append.symm⟩

theorem body_after_spec (next : Option Usize) (bodies body : Usize) :
    ir.numbering.body_after next bodies body ⦃ r =>
      r.map (·.val) = nextBody bodies.val (next.map (·.val)) [body.val] ⦄ := by
  unfold ir.numbering.body_after
  cases next with
  | none => simp [nextBody]
  | some m =>
    simp only
    have e : nextBody bodies.val ((some m).map (·.val)) [body.val] =
        if body.val = m.val ∧ m.val < bodies.val then some (m.val + 1) else none := rfl
    rw [e]
    split_ifs with h1 h2 h3 h3 h3
    · step as ⟨i, hi⟩
      simp [hi]
    · exact absurd ⟨by rw [h1], by scalar_tac⟩ h3
    · exact absurd h3.2 (by scalar_tac)
    · simp
    · exact absurd (by scalar_tac) h1
    · simp

theorem see_body_spec (seen : ir.numbering.Seen) (x : ir.tree.Term) (body : Usize)
    (hb : bodyOf x.form = some body.val) (ha : ∀ a, x.form ≠ .Apply a) :
    ir.numbering.see_body seen body ⦃ r => Sees seen [x] r ⦄ := by
  unfold ir.numbering.see_body
  step with body_after_spec seen.next seen.bodies body as ⟨o, ho⟩
  refine ⟨rfl, by simp [ho, hb], (Marks.same _).congr fun f k => ?_⟩
  simp [Binds, ha]

theorem use_literal_spec (used : alloc.vec.Vec (alloc.vec.Vec Bool)) (d k : Usize) :
    ir.numbering.use_literal used d k ⦃ r => Marks used (fun f j => f = d.val ∧ j = k.val) r ⦄ := by
  have out : usedAt used d.val k.val = none → Marks used (fun f j => f = d.val ∧ j = k.val) used := by
    intro h f j
    by_cases hc : f = d.val ∧ j = k.val
    · rw [hc.1, hc.2, h]
      rfl
    · simp [hc]
  unfold ir.numbering.use_literal
  simp only
  split_ifs with h1
  · have hd : d.val < used.val.length := by simpa using h1
    step as ⟨v, hv⟩
    have hvd : used.val[d.val]? = some v := by rw [List.getElem?_eq_getElem hd, hv]
    split_ifs with h2
    · have hk : k.val < v.val.length := by simpa using h2
      step as ⟨w, back, hw, hback⟩
      have hwv : w = v := by rw [hw, hv]
      subst hwv
      step as ⟨b, back', hb, hback'⟩
      intro f j
      unfold usedAt
      simp only [hback, hback', alloc.vec.Vec.set_val_eq, List.getElem?_set]
      by_cases hf : d.val = f
      · subst hf
        simp only [ite_true, hd, Option.bind_some, hvd]
        rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
        by_cases hj : k.val = j
        · subst hj
          simp [hk]
        · have hj' : ¬ j = k.val := fun h => hj h.symm
          simp [hj, hj']
      · have hf' : ¬ f = d.val := fun h => hf h.symm
        simp [hf, hf']
    · simp only [spec_ok]
      refine out ?_
      unfold usedAt
      rw [hvd, Option.bind_some, List.getElem?_eq_none_iff]
      simpa using h2
  · simp only [spec_ok]
    refine out ?_
    unfold usedAt
    rw [List.getElem?_eq_none_iff.mpr (by simpa using h1)]
    rfl

/-- The arguments have the literal argument. -/
def BindsIn (arguments : List ir.tree.Argument) (d : Nat) (f k : Nat) : Prop :=
  d = f ∧ ∃ b ∈ arguments, ∃ n, b.literal = some n ∧ n.val = k

theorem use_argument_spec (used : alloc.vec.Vec (alloc.vec.Vec Bool)) (d : Usize)
    (x : ir.tree.Argument) :
    ir.numbering.use_argument used d x ⦃ r => Marks used (BindsIn [x] d.val) r ⦄ := by
  unfold ir.numbering.use_argument
  cases hx : x.literal with
  | none =>
    simp only [spec_ok]
    exact (Marks.same _).congr fun f k => by simp [BindsIn, hx]
  | some n =>
    simp only
    refine spec_mono (use_literal_spec used d n) fun r hr => hr.congr fun f k => ?_
    simp only [BindsIn, List.mem_singleton, exists_eq_left, hx, Option.some.injEq, exists_eq_left']
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

theorem use_arguments_spec (used : alloc.vec.Vec (alloc.vec.Vec Bool)) (d : Usize)
    (list : Slice ir.tree.Argument) :
    ir.numbering.use_arguments used d list ⦃ r => Marks used (BindsIn list.val d.val) r ⦄ := by
  unfold ir.numbering.use_arguments ir.numbering.use_arguments_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Bool) × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧
      Marks used (BindsIn (list.val.take q.2.val) d.val) q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.use_arguments_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step with use_argument_spec r d x as ⟨r', hr'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, (hr.trans hr').congr fun f k => ?_, by scalar_tac⟩
      rw [hi', take_next (show list.val[i.val]? = some x by simp [hx, hlt])]
      simp only [BindsIn, List.mem_append, or_and_right, exists_or, and_or_left]
    · simp only [spec_ok]
      have : i.val = list.val.length := by scalar_tac
      rw [this, List.take_length] at hr
      exact hr
  · exact ⟨by simp, (Marks.same _).congr fun f k => by simp [BindsIn]⟩

theorem see_term_spec (seen : ir.numbering.Seen) (x : ir.tree.Term) :
    ir.numbering.see_term seen x ⦃ r => Sees seen [x] r ⦄ := by
  have same : bodyOf x.form = none → (∀ a, x.form ≠ .Apply a) → Sees seen [x] seen := by
    intro hb ha
    refine ⟨rfl, by simp [hb, nextBody], (Marks.same _).congr fun f k => ?_⟩
    simp [Binds, ha]
  unfold ir.numbering.see_term
  cases hx : x.form with
  | Each op b =>
    exact see_body_spec seen x b (by rw [hx]; rfl) (fun a h => by rw [hx] at h; cases h)
  | Sum s =>
    exact see_body_spec seen x s.body (by rw [hx]; rfl) (fun a h => by rw [hx] at h; cases h)
  | Apply a =>
    simp only
    unfold ir.numbering.see_application
    simp only
    step with use_arguments_spec seen.used a.definition (alloc.vec.Vec.deref a.arguments)
      as ⟨v, hv⟩
    refine ⟨rfl, by simp [hx, bodyOf, nextBody], hv.congr fun f k => ?_⟩
    simp only [Binds, BindsIn, List.mem_singleton, exists_eq_left, hx, deref_val,
      ir.tree.Form.Apply.injEq, exists_eq_left']
  | _ =>
    simp only [spec_ok]
    exact same (by rw [hx]; rfl) (fun a h => by rw [hx] at h; cases h)

theorem see_terms_spec (seen : ir.numbering.Seen) (list : Slice ir.tree.Term) :
    ir.numbering.see_terms seen list ⦃ r => Sees seen list.val r ⦄ := by
  unfold ir.numbering.see_terms ir.numbering.see_terms_loop
  apply loop.spec_decr_nat (measure := fun (q : ir.numbering.Seen × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ Sees seen (list.val.take q.2.val) q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.see_terms_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step with see_term_spec r x as ⟨r', hr'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi', take_next (show list.val[i.val]? = some x by simp [hx, hlt])]
      exact hr.trans hr'
    · simp only [spec_ok]
      have : i.val = list.val.length := by scalar_tac
      rw [this, List.take_length] at hr
      exact hr
  · exact ⟨by simp, by simpa using Sees.same seen⟩

theorem see_all_spec {F : Type} {inst : core.ops.function.Fn F Usize (Slice ir.tree.Term)}
    {terms : F} (seen : ir.numbering.Seen) (count : Usize) (parts : List (List ir.tree.Term))
    (hn : count.val = parts.length)
    (ht : ∀ i : Usize, i.val < parts.length → inst.call terms i ⦃ s => parts[i.val]? = some s.val ⦄) :
    ir.numbering.see_all inst seen count terms ⦃ r => Sees seen parts.flatten r ⦄ := by
  unfold ir.numbering.see_all ir.numbering.see_all_loop
  apply loop.spec_decr_nat (measure := fun (q : ir.numbering.Seen × Usize) =>
      count.val - q.2.val)
    (inv := fun q => q.2.val ≤ count.val ∧ Sees seen (parts.take q.2.val).flatten q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.see_all_loop.body
    split_ifs with hc
    · have hlt : i.val < count.val := by scalar_tac
      have hi' := ht i (by omega)
      step with hi' as ⟨s, hs⟩
      step with see_terms_spec r s as ⟨r', hr'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi', take_next hs, List.flatten_append, List.flatten_singleton]
      exact hr.trans hr'
    · simp only [spec_ok]
      have : i.val = parts.length := by scalar_tac
      rw [this, List.take_length] at hr
      exact hr
  · exact ⟨by simp, by simpa using Sees.same seen⟩

/-- Every list of terms is that of an element of a vector. -/
theorem see_each_spec {α F : Type} {inst : core.ops.function.Fn F Usize (Slice ir.tree.Term)}
    {terms : F} (seen : ir.numbering.Seen) (v : alloc.vec.Vec α)
    (g : α → alloc.vec.Vec ir.tree.Term)
    (hcall : ∀ i, inst.call terms i = (do
      let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i
      ok (alloc.vec.Vec.deref (g x))) := by intro; rfl) :
    ir.numbering.see_all inst seen (alloc.vec.Vec.len v) terms
      ⦃ r => Sees seen (v.val.flatMap fun x => (g x).val) r ⦄ := by
  rw [List.flatMap_def]
  refine see_all_spec seen _ _ (by simp) fun i hi => ?_
  have hlt : i.val < v.val.length := by simpa using hi
  rw [hcall]
  step as ⟨x, hx⟩
  simp [hx, hlt]

theorem see_default_spec (seen : ir.numbering.Seen) (default : Option (alloc.vec.Vec ir.tree.Term)) :
    ir.numbering.see_default seen default ⦃ r =>
      Sees seen (default.toList.flatMap (·.val)) r ⦄ := by
  unfold ir.numbering.see_default
  cases default with
  | none =>
    simp only [spec_ok]
    exact Sees.same seen
  | some e =>
    simp only
    refine spec_mono (see_terms_spec seen (alloc.vec.Vec.deref e)) fun r hr => ?_
    simpa using hr

theorem see_parameter_spec (seen : ir.numbering.Seen) (x : ir.tree.Parameter) :
    ir.numbering.see_parameter seen x ⦃ r => Sees seen (parameterTerms x) r ⦄ := by
  unfold ir.numbering.see_parameter
  step with see_default_spec seen x.default as ⟨a, ha⟩
  step with see_default_spec a x.owner as ⟨b, hb⟩
  refine spec_mono (see_each_spec b x.predicates (·.condition)) fun r hr => ?_
  have := (ha.trans hb).trans hr
  rwa [← List.flatMap_append] at this

theorem see_parameters_spec (seen : ir.numbering.Seen) (list : Slice ir.tree.Parameter) :
    ir.numbering.see_parameters seen list ⦃ r => Sees seen (list.val.flatMap parameterTerms) r ⦄ := by
  unfold ir.numbering.see_parameters ir.numbering.see_parameters_loop
  apply loop.spec_decr_nat (measure := fun (q : ir.numbering.Seen × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧
      Sees seen ((list.val.take q.2.val).flatMap parameterTerms) q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.see_parameters_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨x, hx⟩
      step with see_parameter_spec r x as ⟨r', hr'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi', take_next (show list.val[i.val]? = some x by simp [hx, hlt]), List.flatMap_append,
        List.flatMap_singleton]
      exact hr.trans hr'
    · simp only [spec_ok]
      have : i.val = list.val.length := by scalar_tac
      rw [this, List.take_length] at hr
      exact hr
  · exact ⟨by simp, by simpa using Sees.same seen⟩

theorem see_definition_spec (used : alloc.vec.Vec (alloc.vec.Vec Bool)) (d : ir.tree.Definition) :
    ir.numbering.see_definition used d ⦃ r =>
      Sees ⟨alloc.vec.Vec.len d.bodies, some 0#usize, used⟩ (definitionTerms d) r ⦄ := by
  unfold ir.numbering.see_definition
  simp only
  refine spec_bind (see_each_spec _ d.bodies (·.terms)) fun s1 h1 => ?_
  refine spec_bind (see_parameters_spec s1 _) fun s2 h2 => ?_
  refine spec_bind (see_each_spec s2 d.outlets (·.body)) fun s3 h3 => ?_
  refine spec_bind (see_each_spec s3 d.providers (·.term)) fun s4 h4 => ?_
  refine spec_bind (see_each_spec s4 d.scales (·.term)) fun s5 h5 => ?_
  refine spec_mono (see_each_spec s5 d.literals (·.terms)) fun r hr => ?_
  rw [deref_val] at h2
  exact ((((h1.trans h2).trans h3).trans h4).trans h5).trans hr

theorem used_by_spec (seen : ir.numbering.Seen) : ir.numbering.used_by seen ⦃ r =>
    r = if seen.next = some seen.bodies then some seen.used else none ⦄ := by
  unfold ir.numbering.used_by
  cases seen.next with
  | none => simp
  | some next =>
    simp only
    split_ifs with h h' h' <;> simp_all

theorem tree_dynamic_spec (t : ir.tree.Program) (F u : Usize) :
    ir.numbering.is_dynamic (alloc.vec.Vec.deref t.families) F u ⦃ b =>
      b = true ↔ Specification.IsDynamicUnit t F.val u.val ⦄ := by
  unfold ir.numbering.is_dynamic Specification.IsDynamicUnit
  simp only
  split_ifs with h1
  · have hF : F.val < t.families.val.length := by simpa using h1
    step as ⟨f, hf⟩
    have hF' : t.families.val[F.val]? = some f := by rw [List.getElem?_eq_getElem hF, hf]; simp
    simp only [hF', Option.some.injEq, exists_eq_left']
    split_ifs with h2
    · have hu : u.val < f.units.val.length := by simpa using h2
      step as ⟨s, hs⟩
      rw [List.getElem?_eq_getElem hu]
      unfold ir.numbering.is_scale_dynamic
      rw [hs]
      cases f.units.val[u.val] <;> simp
    · have hu : f.units.val[u.val]? = none := by
        rw [List.getElem?_eq_none_iff]; simpa using h2
      simp [hu]
  · have hF : t.families.val[F.val]? = none := by
      rw [List.getElem?_eq_none_iff]; simpa using h1
    simp [hF]

theorem is_owner_used_spec (x : ir.tree.Parameter) : ir.numbering.is_owner_used x ⦃ b =>
    b = true ↔ (measureOf x.declared = none → x.owner = none) ⦄ := by
  unfold ir.numbering.is_owner_used
  simp only
  split_ifs with h
  · simp only [spec_ok, true_iff]
    exact fun _ => by simpa using h
  · step with base_measure_spec x.declared as ⟨o, ho⟩
    rw [ho]
    have : x.owner ≠ none := by simpa using h
    cases measureOf x.declared <;> simp [this]

/-- The owners and the scales of a definition are used. -/
def SizesUsed (t : ir.tree.Program) (d : ir.tree.Definition) : Prop :=
  (∀ x ∈ d.parameters.val, measureOf x.declared = none → x.owner = none) ∧
    ∀ s ∈ d.scales.val, Specification.IsDynamicUnit t s.family.val s.unit.val

theorem are_sizes_used_spec (t : ir.tree.Program) (d : ir.tree.Definition) :
    ir.numbering.are_sizes_used (alloc.vec.Vec.deref t.families) d ⦃ b =>
      b = true ↔ SizesUsed t d ⦄ := by
  unfold ir.numbering.are_sizes_used SizesUsed
  exact and_spec (each_vec_spec d.parameters ir.numbering.is_owner_used
      fun x _ => is_owner_used_spec x)
    fun _ => each_vec_spec d.scales (fun s => ir.numbering.is_dynamic _ s.family s.unit)
      fun s _ => tree_dynamic_spec t s.family s.unit

/-- The operators, the owners and the scales of a definition are used. -/
def DefinitionUsed (t : ir.tree.Program) (d : ir.tree.Definition) : Prop :=
  SizesUsed t d ∧ (definitionTerms d).filterMap (fun x => bodyOf x.form) =
    List.range d.bodies.val.length

/-- What definitions give: what is seen of literal arguments, when all is used. -/
def AfterUse (t : ir.tree.Program) (start : alloc.vec.Vec (alloc.vec.Vec Bool)) (i : Nat) :
    Option (alloc.vec.Vec (alloc.vec.Vec Bool)) → Prop
  | some used => (∀ d ∈ t.definitions.val.take i, DefinitionUsed t d) ∧
      Marks start (Binds ((t.definitions.val.take i).flatMap definitionTerms)) used
  | none => ∃ d ∈ t.definitions.val, ¬ DefinitionUsed t d

theorem use_definition_spec (t : ir.tree.Program) (start used : alloc.vec.Vec (alloc.vec.Vec Bool))
    (i : Nat) (d : ir.tree.Definition) (h : AfterUse t start i (some used))
    (hd : t.definitions.val[i]? = some d) :
    ir.numbering.use_definition used (alloc.vec.Vec.deref t.families) d ⦃ r =>
      AfterUse t start (i + 1) r ⦄ := by
  have hm := List.mem_of_getElem? hd
  unfold ir.numbering.use_definition
  step with are_sizes_used_spec t d as ⟨b, hb⟩
  split_ifs with hc
  · have hsizes := hb.mp hc
    step with see_definition_spec used d as ⟨s, hs⟩
    refine spec_mono (used_by_spec s) fun r hr => ?_
    have hrange := nextBody_range (n := d.bodies.val.length)
      (bs := (definitionTerms d).filterMap fun x => bodyOf x.form) (Nat.zero_le _)
    rw [Nat.sub_zero, ← List.range_eq_range'] at hrange
    have hnext : s.next = some s.bodies ↔ (definitionTerms d).filterMap
        (fun x => bodyOf x.form) = List.range d.bodies.val.length := by
      rw [← hrange]
      have h1 := hs.next
      simp only [Option.map_some, alloc.vec.Vec.len_val] at h1
      have e : (0#usize : Usize).val = 0 := rfl
      rw [e] at h1
      rw [← h1, hs.bodies]
      cases s.next with
      | none => simp
      | some n => simp [UScalar.eq_equiv]
    rw [hr]
    split_ifs with hc'
    · refine ⟨fun x hx => ?_, ?_⟩
      · rw [take_next hd, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact h.1 x hx
        · exact ⟨hsizes, hnext.mp hc'⟩
      · rw [take_next hd, List.flatMap_append, List.flatMap_singleton]
        exact (h.2.trans hs.used).congr fun f k => binds_append.symm
    · exact ⟨d, hm, fun hu => hc' (hnext.mpr hu.2)⟩
  · simp only [spec_ok]
    exact ⟨d, hm, fun hu => hc (hb.mpr hu.1)⟩

theorem use_definitions_spec (t : ir.tree.Program) (start : alloc.vec.Vec (alloc.vec.Vec Bool)) :
    ir.numbering.use_definitions start t ⦃ r =>
      AfterUse t start t.definitions.val.length r ⦄ := by
  unfold ir.numbering.use_definitions ir.numbering.use_definitions_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Option (alloc.vec.Vec (alloc.vec.Vec Bool)) × Usize) =>
      t.definitions.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ t.definitions.val.length ∧ AfterUse t start q.2.val q.1)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.use_definitions_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < t.definitions.val.length := by simpa using hc
      step as ⟨d, hd⟩
      unfold ir.numbering.then_use
      cases r with
      | none =>
        simp only [bind_ok]
        step as ⟨i', hi'⟩
        exact ⟨by scalar_tac, hr, by scalar_tac⟩
      | some used =>
        simp only
        step with use_definition_spec t start used i.val d hr (by simp [hd, hlt]) as ⟨r', hr'⟩
        step as ⟨i', hi'⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi']
        exact hr'
    · simp only [spec_ok]
      have : i.val = t.definitions.val.length := by
        have : ¬ i.val < t.definitions.val.length := by simpa using hc
        omega
      rw [← this]; exact hr
  · refine ⟨by simp, by simp, (Marks.same _).congr fun f k => by simp [Binds]⟩

theorem see_implicits_spec (used : alloc.vec.Vec (alloc.vec.Vec Bool)) (t : ir.tree.Program) :
    ir.numbering.see_implicits used (alloc.vec.Vec.deref t.implicits) ⦃ r =>
      Marks used (Binds (rootTerms t)) r.used ⦄ := by
  unfold ir.numbering.see_implicits
  simp only
  refine spec_mono (see_all_spec ⟨0#usize, none, used⟩ _ (t.implicits.val.map (·.root.val))
    (by simp) fun i hi => ?_) fun r hr => ?_
  · have hlt : i.val < t.implicits.val.length := by simpa using hi
    change (do
      let x ← Slice.index_usize (alloc.vec.Vec.deref t.implicits) i
      ok (alloc.vec.Vec.deref x.root)) ⦃ s => (t.implicits.val.map (·.root.val))[i.val]? =
        some s.val ⦄
    step as ⟨x, hx⟩
    · simpa using hlt
    · simp [hx, hlt]
  · rw [← List.flatMap_def] at hr
    exact hr.used

theorem falses_spec (count : Usize) :
    ir.numbering.falses count ⦃ r => r.val = List.replicate count.val false ⦄ := by
  unfold ir.numbering.falses ir.numbering.falses_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Bool × Usize) =>
      count.val - q.2.val)
    (inv := fun q => q.2.val ≤ count.val ∧ q.1.val = List.replicate q.2.val false)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.falses_loop.body
    split_ifs with hc
    · have hlt : i.val < count.val := by scalar_tac
      step with pushed_spec r false (by rw [hr, List.length_replicate]; scalar_tac) as ⟨v, hv⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv, hr, hi', List.replicate_succ']
    · simp only [spec_ok]
      have : i.val = count.val := by scalar_tac
      rw [hr, this]
  · exact ⟨by simp, by simp⟩

theorem unused_spec (list : Slice ir.tree.Definition) : ir.numbering.unused list ⦃ r =>
    r.val.map (·.val) = list.val.map fun d => List.replicate d.literals.val.length false ⦄ := by
  unfold ir.numbering.unused ir.numbering.unused_loop
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec Bool) × Usize) =>
      list.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ list.val.length ∧ q.1.val.map (·.val) =
      (list.val.take q.2.val).map fun d => List.replicate d.literals.val.length false)
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    simp only at hi hr ⊢
    unfold ir.numbering.unused_loop.body
    simp only
    split_ifs with hc
    · have hlt : i.val < list.val.length := by scalar_tac
      step as ⟨d, hd⟩
      step with falses_spec (alloc.vec.Vec.len d.literals) as ⟨w, hw⟩
      have hl := congrArg List.length hr
      simp only [List.length_map, List.length_take] at hl
      step with pushed_spec r w (by scalar_tac) as ⟨v, hv⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv, List.map_append, hr, hi', take_next (show list.val[i.val]? = some d by simp [hd, hlt]),
        List.map_append]
      simp [hw]
    · simp only [spec_ok]
      have : i.val = list.val.length := by scalar_tac
      rw [this, List.take_length] at hr
      exact hr
  · exact ⟨by simp, by simp⟩

theorem are_true_spec (values : alloc.vec.Vec Bool) :
    ir.numbering.are_true (alloc.vec.Vec.deref values) ⦃ b =>
      b = true ↔ ∀ k : Nat, values.val[k]? ≠ some false ⦄ := by
  unfold ir.numbering.are_true
  simp only
  refine spec_mono (all_loop_spec _ (Slice.index_usize (alloc.vec.Vec.deref values))
    (P := fun k => values.val[k]? ≠ some false) fun i hi => ?_) fun b hb => ?_
  · have hlt : i.val < values.val.length := by simpa using hi
    step as ⟨u, hu⟩
    simp [hu, hlt]
  · rw [hb]
    refine ⟨fun h k hk => h k ?_ hk, fun h k _ => h k⟩
    simpa using (List.getElem?_eq_some_iff.mp hk).1

theorem are_all_used_spec (used : alloc.vec.Vec (alloc.vec.Vec Bool)) :
    ir.numbering.are_all_used (alloc.vec.Vec.deref used) ⦃ b =>
      b = true ↔ ∀ f k, usedAt used f k ≠ some false ⦄ := by
  unfold ir.numbering.are_all_used
  simp only
  refine spec_mono (all_loop_spec _ (fun i => do
    let v ← Slice.index_usize (alloc.vec.Vec.deref used) i
    ir.numbering.are_true (alloc.vec.Vec.deref v))
    (P := fun f => ∀ k, usedAt used f k ≠ some false) fun i hi => ?_) fun b hb => ?_
  · have hlt : i.val < used.val.length := by simpa using hi
    step as ⟨v, hv⟩
    refine spec_mono (are_true_spec v) fun b hb => ?_
    have e : used.val[i.val]? = some v := by simp [hv, hlt]
    simp only [hb, usedAt, e, Option.bind_some]
  · rw [hb]
    refine ⟨fun h f k hk => h f ?_ k hk, fun h f _ => h f⟩
    obtain ⟨v, hv, -⟩ := Option.bind_eq_some_iff.mp hk
    simpa using (List.getElem?_eq_some_iff.mp hv).1

theorem is_all_used_spec (t : ir.tree.Program) :
    ir.numbering.is_all_used t ⦃ b => b = true ↔ Used t ⦄ := by
  unfold ir.numbering.is_all_used
  simp only
  step with unused_spec (alloc.vec.Vec.deref t.definitions) as ⟨start, hstart⟩
  step with use_definitions_spec t start as ⟨r, hr⟩
  cases r with
  | none =>
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    obtain ⟨d, hd, hu⟩ := hr
    exact fun h => hu ⟨⟨h.owners d hd, h.scales d hd⟩, h.operators d hd⟩
  | some used =>
    obtain ⟨hall, hmarks⟩ := hr
    rw [List.take_length] at hall hmarks
    simp only
    step with see_implicits_spec used t as ⟨s, hs⟩
    refine spec_mono (are_all_used_spec s.used) fun b hb => ?_
    have hbound := (hmarks.trans hs).congr fun f k =>
      (binds_append (ts := t.definitions.val.flatMap definitionTerms) (us := rootTerms t)).symm
    have hat : ∀ f k, usedAt start f k = some false ↔
        ∃ d, t.definitions.val[f]? = some d ∧ k < d.literals.val.length := by
      intro f k
      have hf := congrArg (·[f]?) hstart
      simp only [List.getElem?_map, deref_val] at hf
      unfold usedAt
      cases hd : t.definitions.val[f]? with
      | none =>
        rw [hd] at hf
        have : start.val[f]? = none := by simpa using hf
        simp [this]
      | some d =>
        rw [hd] at hf
        obtain ⟨v, hv, hvd⟩ := Option.map_eq_some_iff.mp hf
        simp [hv, hvd, List.getElem?_replicate]
    have hlit : (∀ f k, usedAt s.used f k ≠ some false) ↔ ∀ (f : Nat) (d : ir.tree.Definition)
        (k : Nat), t.definitions.val[f]? = some d → k < d.literals.val.length →
        LiteralUsed t f k := by
      constructor
      · intro h f d k hd hk
        have h1 := h f k
        rw [hbound f k, (hat f k).mpr ⟨d, hd, hk⟩] at h1
        change Binds (t.definitions.val.flatMap definitionTerms ++ rootTerms t) f k
        simpa using h1
      · intro h f k hu
        rw [hbound f k] at hu
        obtain ⟨u, hu1, hu2⟩ := Option.map_eq_some_iff.mp hu
        simp only [Bool.or_eq_false_iff] at hu2
        obtain ⟨rfl, hu2⟩ := hu2
        obtain ⟨d, hd, hk⟩ := (hat f k).mp hu1
        have h1 : Binds (t.definitions.val.flatMap definitionTerms ++ rootTerms t) f k := h f d k hd hk
        exact absurd h1 (by simpa using hu2)
    rw [hb, hlit]
    exact ⟨fun h => ⟨fun d hd => (hall d hd).2, fun d hd => (hall d hd).1.1,
      fun d hd => (hall d hd).1.2, h⟩, fun h => h.literals⟩

/-! ## Numbering -/

/-- What numbering gives. -/
def Numbered (t : ir.tree.Program) : Option Program → Prop
  | some p => Whole t ∧ ∀ P, TreeProgram t P →
    p.terms.val.length ≤ planning.sizes.SIZE.val → WrittenProgram p P
  | none => ¬ Whole t

theorem number_after_spec (w : ir.numbering.Numbering) (t : ir.tree.Program)
    (hu : Used t) (h : Definitions t.definitions.val t.definitions.val.length w) :
    ir.numbering.number_after w t ⦃ r => Numbered t r ⦄ := by
  unfold ir.numbering.number_after
  have hi := write_implicits_spec
    ⟨⟨t.definitions.val, t.definitions.val.length, [], 0⟩, [], w.literals.val⟩ w.terms
    (alloc.vec.Vec.deref w.literals) rfl (deref_val _) (alloc.vec.Vec.deref t.implicits) h.terms
    ⟨by simp, fun _ b pl body hb => by simp at hb, h.literals⟩
  rw [deref_val] at hi
  step with hi as ⟨r, hr⟩
  cases r with
  | none =>
    simp only [spec_ok]
    obtain ⟨z, hz, hd⟩ := hr
    exact fun hwhole => hd (hwhole.implicits z hz)
  | some rest =>
    have hr : Implicits _ _ _ _ rest := hr
    simp only
    unfold ir.numbering.written
    obtain ⟨apps, happs⟩ := applications_from_spec (alloc.vec.Vec.deref rest.terms)
      (alloc.vec.Vec.len w.terms) (by simpa using hr.before.length_le)
    simp only [happs, bind_ok]
    step with families_of_spec (alloc.vec.Vec.deref w.scales) (alloc.vec.Vec.deref t.families)
      as ⟨fams, hfl, hfams⟩
    rw [deref_val] at hfl hfams
    refine ⟨⟨hu, fun z hz => hr.whole z (by rw [List.take_length]; exact hz),
      fun i z hz => h.whole i z (List.getElem?_eq_some_iff.mp hz).1 hz⟩, fun P hP hs => ?_⟩
    obtain ⟨hlen, hall⟩ := hP.definitions
    obtain ⟨hlen', hall'⟩ := List.forall₂_iff_get.mp hP.implicits
    obtain ⟨hlf, hallf⟩ := hP.families
    generalize hp : (⟨w.definitions, fams, rest.implicits, w.scopes, w.«variables», rest.terms,
      t.root, apps⟩ : Program) = p at hs ⊢
    have hext : Continues t.definitions.val rest.terms p := by
      rw [← hp]
      exact ⟨List.prefix_refl _, h.counts⟩
    have hsmall : Small rest.terms := by rw [← hp] at hs; exact hs
    have hsw := small_before hr.before hsmall
    have hew := hext.earlier hr.before
    have hdp : p.definitions = w.definitions := by rw [← hp]
    have hfp : p.families = fams := by rw [← hp]
    have hip : p.implicits = rest.implicits := by rw [← hp]
    refine ⟨by rw [← hp]; exact hP.root, hP.precision, ?_, ?_, ?_⟩
    · rw [hfp]
      refine List.forall₂_iff_get.mpr ⟨hfl.trans hlf, fun i h1 h2 => ?_⟩
      obtain ⟨F, rfl⟩ := exists_index fams h1
      have hF : F.val < t.families.val.length := by omega
      have hu := hfams F _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem hF)
      obtain ⟨hul, hua⟩ := hu
      obtain ⟨hsl, hsa⟩ := hallf F.val _ _ (List.getElem?_eq_getElem hF)
        (List.getElem?_eq_getElem h2)
      refine List.forall₂_iff_get.mpr ⟨hul.trans hsl, fun k hk1 hk2 => ?_⟩
      obtain ⟨u, rfl⟩ := exists_index _ hk1
      have hk3 : u.val < (t.families.val[F.val]).units.val.length := by rw [← hul]; exact hk1
      refine scale_written (ds := t.definitions.val)
        (by have := h.scales; rw [List.take_length] at this; exact this) hsw hew
        (by rw [hdp]; exact h.length) ?_
        (hsa u.val _ _ (List.getElem?_eq_getElem hk3) (List.getElem?_eq_getElem hk2))
      have := hua u _ _ (List.getElem?_eq_getElem hk1) (List.getElem?_eq_getElem hk3)
      rw [deref_val] at this
      exact this
    · rw [hip]
      refine List.forall₂_iff_get.mpr ⟨hr.length.trans hlen', fun i h1 h2 => ?_⟩
      have hi : i < t.implicits.val.length := by omega
      exact hr.written hsmall p hext i _ t.implicits.val[i] _ (by simp) (by simp) (hall' i hi h2)
    · rw [hdp]
      refine List.forall₂_iff_get.mpr ⟨h.length.trans hlen, fun i h1 h2 => ?_⟩
      have hi : i < t.definitions.val.length := by omega
      exact h.written hsw p hew i _ t.definitions.val[i] _ (by simp) (by simp)
        (hall i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem h2))

theorem write_program_spec (t : ir.tree.Program) (hu : Used t) :
    ir.numbering.write_program t ⦃ r => Numbered t r ⦄ := by
  unfold ir.numbering.write_program
  step as ⟨scopes, hsc⟩
  step as ⟨vars, hvr⟩
  have hds := write_definitions_spec
    ⟨alloc.vec.Vec.new Node, scopes, vars, alloc.vec.Vec.new Definition,
      alloc.vec.Vec.new ir.numbering.GivenScale, alloc.vec.Vec.new (alloc.vec.Vec Usize)⟩
    (alloc.vec.Vec.deref t.definitions)
    { terms := by simp [Roomy]
      scopes := by simp [ir.numbering.ROOM, hsc]
      binders := by simp [ir.numbering.ROOM, hvr]
      length := by simp
      counts := by simp
      scales := ⟨by simp, fun _ => by simp, fun _ _ _ => by simp [scalesOf]⟩
      literals := ⟨by simp, by simp, by simp⟩
      whole := by simp
      written := by simp }
  rw [deref_val] at hds
  step with hds as ⟨r, hw⟩
  cases r with
  | none =>
    simp only [spec_ok]
    obtain ⟨j, z, hz, hd⟩ := hw
    exact fun hwhole => hd (hwhole.definitions j z hz)
  | some w => exact number_after_spec w t hu hw

theorem number_spec (t : ir.tree.Program) : ir.numbering.number t ⦃ r => Numbered t r ⦄ := by
  unfold ir.numbering.number
  step with is_all_used_spec t as ⟨b, hb⟩
  split_ifs with hc
  · exact write_program_spec t (hb.mp hc)
  · simp only [spec_ok]
    exact fun hw => hc (hb.mpr hw.toUsed)

theorem definition_whole {t : ir.tree.Definition} {D : Meaning.Definition}
    (h : TreeDefinition ds before t D) (hs : SizesWhole ds before t) :
    DefinitionWhole ds before t := by
  refine ⟨h.operators, fun z hz e he => ?_, hs.owners, fun z hz c hc => ?_, fun z hz => ?_,
    fun z hz => ?_, hs.scales, hs.literals⟩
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
  refine ⟨h.used, fun z hz => ?_, fun i z hz => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp h.implicits
    exact tree_terms_trees (hall i hi (by omega))
  · obtain ⟨hlen, hall⟩ := h.definitions
    have hi := (List.getElem?_eq_some_iff.mp hz).1
    exact definition_whole (hall i z _ hz (List.getElem?_eq_getElem (by omega))) (h.sizes i z hz)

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
