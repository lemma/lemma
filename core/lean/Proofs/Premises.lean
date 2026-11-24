import Proofs.CheckingRanges

/-! The premise checks of planning (`core/src/planning.rs`): what `check` reports of a program. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open programs planning Specification

/-- The first of three premises that does not hold. The second and the third are only to be
decided when the first holds. -/
theorem first_premise_spec {a b c : Bool} {A B C : Prop} (ha : a = true ↔ A)
    (hb : A → (b = true ↔ B)) (hc : A → (c = true ↔ C)) :
    planning.first a b c ⦃ r => r = firstOf A B C ⦄ := by
  unfold planning.first firstOf
  by_cases h : A
  · simp only [← hb h, ← hc h, ← ha]
    cases a <;> cases b <;> cases c <;> simp
  · have : a = false := by
      cases a
      · rfl
      · exact absurd (ha.mp rfl) h
    simp [this, h]

theorem failing_term {p : Program} {e : Usize} {node : Node}
    (h : p.terms.val[e.val]? = some node) : failing p (.Term e) =
      firstOf (Scoped p e node) (Ranked p node)
        (WellFormedType p node.scope node.ty ∧ Typed p node) := by
  simp only [failing, h]

theorem failing_definition {p : Program} {d : Usize} {definition : Definition}
    (h : p.definitions.val[d.val]? = some definition) : failing p (.Definition d) =
      firstOf (DefinitionScoped p d definition) (DefinitionRanked p definition)
        (DefinitionTyped p definition) := by
  simp only [failing, h]

theorem failing_implicit {p : Program} {g : Usize} {i : Implicit}
    (h : p.implicits.val[g.val]? = some i) : failing p (.Implicit g) =
      firstOf (HasScope p i.root 0#usize ∧ (i.applied = true → IsApply p i.root))
        (HasRankBelow p i.root i.rank)
        (Free i.declared ∧ WellFormedType p 0#usize i.declared ∧
          HasType p i.root i.declared) := by
  simp only [failing, h]

theorem failing_family {p : Program} {f : Usize} {family : Family}
    (h : p.families.val[f.val]? = some family) : failing p (.Family f) =
      firstOf (FamilyScoped p family) (FamilyRanked p family) (FamilyTyped p family) := by
  simp only [failing, h]

/-- The premise of a term that does not hold. -/
@[step]
theorem check_term_spec {p : Program} (hp : Sized p) (e : Usize)
    (he : e.val < p.terms.val.length) :
    planning.check_term p e ⦃ r => r = failing p (.Term e) ⦄ := by
  have hg := List.getElem?_eq_getElem he
  unfold planning.check_term
  rw [failing_term hg]
  step with is_scoped_spec hp hg as ⟨a, ha⟩
  step with is_ranked_spec hp hg as ⟨b, hb⟩
  step with is_typed_spec hp hg as ⟨c, hc⟩
  exact first_premise_spec ha hb hc

/-! ## Definitions (5.1, 6.4) -/

theorem is_definition_scope_spec (p : Program) (scope d : Usize) :
    planning.is_definition_scope p scope d
      ⦃ b => b = true ↔ HasScopeKind p scope (.Definition d) ⦄ := by
  refine spec_mono (at_spec p.scopes scope (P := fun s => s = .Definition d) fun s _ => ?_)
    fun b hb => ?_
  · cases s <;> simp
  · rw [hb]; simp [HasScopeKind]

theorem is_provider_scope_spec (p : Program) (scope d : Usize) :
    planning.is_provider_scope p scope d
      ⦃ b => b = true ↔ HasScopeKind p scope (.Provider d) ⦄ := by
  refine spec_mono (at_spec p.scopes scope (P := fun s => s = .Provider d) fun s _ => ?_)
    fun b hb => ?_
  · cases s <;> simp
  · rw [hb]; simp [HasScopeKind]

theorem is_predicate_scope_spec (p : Program) (scope d x : Usize) :
    planning.is_predicate_scope p scope d x
      ⦃ b => b = true ↔ HasScopeKind p scope (.Predicate d x) ⦄ := by
  refine spec_mono (at_spec p.scopes scope (P := fun s => s = .Predicate d x) fun s _ => ?_)
    fun b hb => ?_
  · cases s with
    | Predicate other y =>
      refine spec_mono (guard_spec (Q := y = x) fun _ => by simp) fun b hb => ?_
      rw [hb]
      simp
    | _ => simp
  · rw [hb]; simp [HasScopeKind]

theorem is_parameter_term_spec (node : Node) (x : Usize) :
    planning.is_parameter_term node x ⦃ b => b = true ↔ node.term = .Parameter x ⦄ := by
  unfold planning.is_parameter_term
  cases node.term <;> simp

theorem is_own_spec (p : Program) (e scope x : Usize) :
    planning.is_own p e scope x ⦃ b => b = true ↔ ∃ node, p.terms.val[e.val]? = some node ∧
      node.scope = scope ∧ node.term = .Parameter x ⦄ := by
  unfold planning.is_own
  refine spec_mono (and_spec (has_scope_spec p e scope)
    (Q := ∃ node, p.terms.val[e.val]? = some node ∧ node.term = .Parameter x) ?_) fun b hb => ?_
  · rintro ⟨node, hn, -⟩
    rw [index_eq hn, bind_ok]
    refine spec_mono (is_parameter_term_spec node x) fun b hb => ?_
    rw [hb, hn]
    simp
  · rw [hb, HasScope]
    constructor
    · rintro ⟨⟨node, hn, hs, -⟩, node', hn', ht⟩
      rw [hn] at hn'
      obtain rfl := Option.some.inj hn'
      exact ⟨node, hn, hs, ht⟩
    · rintro ⟨node, hn, hs, ht⟩; exact ⟨⟨node, hn, hs, by simp [ht]⟩, node, hn, ht⟩

theorem is_given_term_spec (node : Node) (x : Usize) :
    planning.is_given_term node x ⦃ b => b = true ↔ node.term = .Given x ⦄ := by
  unfold planning.is_given_term
  cases node.term <;> simp

theorem is_given_spec (p : Program) (e scope x : Usize) :
    planning.is_given p e scope x ⦃ b => b = true ↔ ∃ node, p.terms.val[e.val]? = some node ∧
      node.scope = scope ∧ node.term = .Given x ⦄ := by
  unfold planning.is_given
  exact at_spec p.terms e fun node _ => guard_spec fun _ => is_given_term_spec node x

/-- A check of a scope with so many variables. -/
theorem count_check_spec (p : Program) (scope n : Usize) {y : Result Bool} {Q : Prop}
    (hy : y ⦃ b => b = true ↔ Q ⦄) :
    (do
      let i ← checking.variable_count p scope
      if i = n then y else ok false)
      ⦃ b => b = true ↔ (variablesOf p scope).length = n.val ∧ Q ⦄ := by
  step with variable_count_spec as ⟨i, hi⟩
  rw [← hi, ← UScalar.eq_equiv]
  exact guard_spec fun _ => hy

/-- A check of the only variable of a scope. -/
theorem only_check_spec (p : Program) (scope : Usize) {f : Variable → Result Bool}
    {P : Variable → Prop} (hf : ∀ v, f v ⦃ b => b = true ↔ P v ⦄) :
    (do
      let i ← checking.variable_count p scope
      if i = 1#usize then do
        let vs ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Variable)) p.variables scope
        let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Variable) vs 0#usize
        f v
      else ok false) ⦃ b => b = true ↔ ∃ v, variablesOf p scope = [v] ∧ P v ⦄ := by
  step with variable_count_spec as ⟨n, hn⟩
  split_ifs with h
  · have hl : (variablesOf p scope).length = 1 := by rw [← hn, h]; rfl
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hl
    cases hg : p.variables.val[scope.val]? with
    | none =>
      rw [variablesOf_none hg] at hv
      simp at hv
    | some vs =>
      have hs : vs.val[(0#usize : Usize).val]? = some v := by
        rw [← variablesOf_some hg, hv]
        simp
      rw [index_usize_eq hg, bind_ok, index_usize_eq hs, bind_ok, hv]
      refine spec_mono (hf v) fun b hb => ?_
      rw [hb]
      simp
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨v, hv, -⟩
    rw [hv] at hn
    exact h ((UScalar.eq_equiv n 1#usize).mpr hn)

theorem default_scoped_spec (p : Program) (o : Option Usize) (scope : Usize) :
    planning.default_scoped p o scope
      ⦃ b => b = true ↔ ∀ t, o = some t → HasScope p t scope ⦄ := by
  unfold planning.default_scoped
  cases o with
  | none => simp
  | some t =>
    refine spec_mono (has_scope_spec p t scope) fun b hb => ?_
    simp [hb]

theorem predicates_scoped_spec (p : Program) (cs : Slice Predicate) (scope : Usize) :
    planning.predicates_scoped p cs scope ⦃ b => b = true ↔ ∀ c ∈ cs.val,
      HasScope p c.condition scope ∧ c.message.val < p.messages.val ⦄ := by
  unfold planning.predicates_scoped planning.predicates_scoped_loop
  exact each_spec cs _ (fun c _ => and_spec (has_scope_spec p c.condition scope) fun _ => by
      simp [UScalar.lt_equiv])
    (planning.predicate_scoped p cs scope) (fun _ => rfl)
    (planning.predicates_scoped_loop.body p cs scope) fun _ _ => rfl

theorem definition_parameter_scoped_spec {p : Program} {d x : Usize} {definition : Definition}
    {parameter : Parameter} (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some parameter) :
    planning.parameter_scoped p definition.scope d x
      ⦃ b => b = true ↔ ParameterScoped p definition d x parameter ⦄ := by
  unfold planning.parameter_scoped ParameterScoped
  rw [index_eq hd, bind_ok, index_eq hx, bind_ok]
  have h := predicates_scoped_spec p (alloc.vec.Vec.deref parameter.predicates) parameter.scope
  rw [deref_val] at h
  exact and_spec (is_own_spec p parameter.term definition.scope x) fun _ =>
    and_spec (is_given_spec p parameter.given definition.scope x) fun _ =>
    and_spec (default_scoped_spec p parameter.default definition.scope) fun _ =>
    and_spec (is_predicate_scope_spec p parameter.scope d x) fun _ =>
    count_check_spec p parameter.scope 1#usize h

theorem parameters_scoped_spec {p : Program} {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) :
    planning.parameters_scoped p definition.scope d
      ⦃ b => b = true ↔ ∀ (x : Usize) (parameter : Parameter),
        definition.parameters.val[x.val]? = some parameter →
        ParameterScoped p definition d x parameter ⦄ := by
  unfold planning.parameters_scoped planning.parameters_scoped_loop
  refine spec_mono (all_loop_spec (alloc.vec.Vec.len definition.parameters)
    (planning.parameter_scoped p definition.scope d)
    (P := fun x => ∀ parameter, definition.parameters.val[x]? = some parameter →
      ParameterScoped p definition d (usize x) parameter) (fun x hx => ?_)
    (planning.parameters_scoped_loop.body p definition.scope d) fun all x => ?_) fun b hb => ?_
  · have hg := List.getElem?_eq_getElem (show x.val < definition.parameters.val.length by scalar_tac)
    refine spec_mono (definition_parameter_scoped_spec hd hg) fun b hb => ?_
    rw [hb, usize_val, hg]
    simp
  · unfold planning.parameters_scoped_loop.body
    rw [index_eq hd, bind_ok]
  · rw [hb]
    constructor
    · intro h x parameter hx
      have := h x.val (by have := (List.getElem?_eq_some_iff.mp hx).1; scalar_tac) parameter hx
      rwa [usize_val] at this
    · intro h i hi parameter hx
      exact h (usize i) parameter (by rwa [val_usize (by scalar_tac)])

theorem outlets_scoped_spec (p : Program) (os : Slice Outlet) (scope : Usize) :
    planning.outlets_scoped p os scope
      ⦃ b => b = true ↔ ∀ o ∈ os.val, HasScope p o.body scope ⦄ := by
  unfold planning.outlets_scoped planning.outlets_scoped_loop
  exact each_spec os _ (fun o _ => has_scope_spec p o.body scope)
    (planning.outlet_scoped p os scope) (fun _ => rfl)
    (planning.outlets_scoped_loop.body p os scope) fun _ _ => rfl

theorem is_application_named_spec (node : Node) (k : Usize) :
    planning.is_application_named node k ⦃ b => b = true ↔ ∃ application,
      node.term = .Apply application ∧ application.name = k ⦄ := by
  unfold planning.is_application_named
  cases node.term <;> simp

theorem is_owned_spec (p : Program) (node : Node) (d : Option Usize) :
    planning.is_owned p node d ⦃ b => b = true ↔ ∃ scope,
      p.scopes.val[node.scope.val]? = some scope ∧ definitionOf scope = d ⦄ := by
  refine at_spec p.scopes node.scope fun s _ => ?_
  rw [definition_of_eq, bind_ok]
  unfold planning.same_owner
  cases definitionOf s <;> cases d <;> simp

@[step]
theorem applications_listed_spec (p : Program) (applications : alloc.vec.Vec Usize)
    (d : Option Usize) :
    planning.applications_listed p (alloc.vec.Vec.deref applications) d
      ⦃ b => b = true ↔ ApplicationsListed p applications.val d ⦄ := by
  unfold planning.applications_listed planning.applications_listed_loop
  have hlen : (Slice.len (alloc.vec.Vec.deref applications)).val = applications.val.length := by
    rw [← deref_val applications]; scalar_tac
  refine spec_mono (all_loop_spec (Slice.len (alloc.vec.Vec.deref applications))
    (planning.application_listed p (alloc.vec.Vec.deref applications) d)
    (P := fun i => ∀ e, applications.val[i]? = some e → ∃ node scope application,
      p.terms.val[e.val]? = some node ∧ p.scopes.val[node.scope.val]? = some scope ∧
      definitionOf scope = d ∧ node.term = .Apply application ∧ application.name.val = i)
    (fun i hi => ?_)
    (planning.applications_listed_loop.body p (alloc.vec.Vec.deref applications) d)
    fun _ _ => rfl) fun b hb => ?_
  · have hi' : i.val < applications.val.length := by omega
    have hg := List.getElem?_eq_getElem hi'
    unfold planning.application_listed
    step as ⟨e, he⟩
    have he : applications.val[i.val]? = some e := by rw [hg, he]; simp
    split_ifs with hc
    · have hl : e.val < p.terms.val.length := by scalar_tac
      have hn := List.getElem?_eq_getElem hl
      simp only [index_usize_eq hn, bind_ok]
      refine spec_mono (and_spec (is_application_named_spec _ i) fun _ => is_owned_spec p _ d)
        fun b hb => ?_
      rw [hb, he]
      constructor
      · rintro ⟨⟨a, ht, hk⟩, scope, hs, ho⟩ e' he'
        obtain rfl := Option.some.inj he'
        exact ⟨_, scope, a, hn, hs, ho, ht, by rw [hk]⟩
      · intro h
        obtain ⟨node, scope, a, hn', hs, ho, ht, hk⟩ := h e rfl
        rw [hn] at hn'
        obtain rfl := Option.some.inj hn'
        exact ⟨⟨a, ht, by scalar_tac⟩, scope, hs, ho⟩
    · have hl : p.terms.val.length ≤ e.val := by scalar_tac
      simp [he, List.getElem?_eq_none hl]
  · rw [hb, ApplicationsListed, hlen]
    constructor
    · intro h i e he
      exact h i (List.getElem?_eq_some_iff.mp he).1 e he
    · intro h i _ e he
      exact h i e he

/-- 5.1 and 6.1, for one definition. -/
theorem definition_scoped_spec {p : Program} (hp : Sized p) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) :
    planning.definition_scoped p d ⦃ b => b = true ↔ DefinitionScoped p d definition ⦄ := by
  unfold planning.definition_scoped DefinitionScoped
  rw [index_eq hd, bind_ok]
  have h1 := outlets_scoped_spec p (alloc.vec.Vec.deref definition.outlets) definition.scope
  have h2 := providers_scoped_spec p (alloc.vec.Vec.deref definition.providers)
    definition.provider_scope
  rw [deref_val] at h1 h2
  simp only [← List.length_eq_zero_iff (l := variablesOf p _)]
  exact and_spec (is_definition_scope_spec p definition.scope d) fun _ =>
    and_spec (is_provider_scope_spec p definition.provider_scope d) fun _ =>
    count_check_spec p definition.scope 0#usize <|
    count_check_spec p definition.provider_scope 0#usize <|
    and_spec (are_labels_distinct_spec (Sized.fields hp hd)) fun _ =>
    and_spec (parameters_scoped_spec hd) fun _ =>
    and_spec h1 fun _ => and_spec h2 fun _ => applications_listed_spec p definition.applications _

theorem default_typed_spec (p : Program) (o : Option Usize) (T : Ty) :
    planning.default_typed p o T ⦃ b => b = true ↔ ∀ t, o = some t → HasType p t T ⦄ := by
  unfold planning.default_typed
  cases o with
  | none => simp
  | some t =>
    refine spec_mono (has_type_spec p t T) fun b hb => ?_
    simp [hb]

theorem predicates_typed_spec (p : Program) (cs : Slice Predicate) :
    planning.predicates_typed p cs
      ⦃ b => b = true ↔ ∀ c ∈ cs.val, HasKind p c.condition .Boolean ⦄ := by
  unfold planning.predicates_typed planning.predicates_typed_loop
  exact each_spec cs _ (fun c _ => has_kind_spec p c.condition .Boolean)
    (planning.predicate_typed p cs) (fun _ => rfl)
    (planning.predicates_typed_loop.body p cs) fun _ _ => rfl

theorem row_typed_spec (x : Parameter) : planning.row_typed x
    ⦃ b => b = true ↔ Rowless x.declared ∨ (x.declared.list ≠ none ∧ x.default = none) ⦄ := by
  unfold planning.row_typed
  simp only [isSome_iff]
  step as ⟨b, hb⟩
  split_ifs with h1 h2
  · simp [hb.mp h1]
  · have hr : ¬ Rowless x.declared := fun h => h1 (hb.mpr h)
    simp [hr, h2]
  · have hr : ¬ Rowless x.declared := fun h => h1 (hb.mpr h)
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    rintro (h | h)
    · exact hr h
    · exact h2 h.1

/-- 6.4, rule 6: the definition needs no argument. -/
theorem unargued_spec (p : Program) (d : Usize) :
    (if d < alloc.vec.Vec.len p.definitions then do
      let d1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Definition)
        p.definitions d
      let v ← planning.no_arguments
      checking.all_provided d1 (alloc.vec.Vec.deref v)
    else ok false) ⦃ b => b = true ↔ ∃ callee, p.definitions.val[d.val]? = some callee ∧
      Provided callee [] ⦄ := by
  refine at_spec p.definitions d fun callee _ => ?_
  unfold planning.no_arguments
  rw [bind_ok]
  refine spec_mono (all_provided_spec callee _) fun b hb => ?_
  rw [hb, deref_val]
  simp

theorem rows_provided_spec (p : Program) (T : Ty) : planning.rows_provided p T
    ⦃ b => b = true ↔ ∀ d', rowDefinition T = some d' → ∃ callee,
      p.definitions.val[d'.val]? = some callee ∧ Provided callee [] ⦄ := by
  unfold planning.rows_provided
  step as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp
  | some d =>
    refine spec_mono (unargued_spec p d) fun b hb => ?_
    rw [hb]
    simp

/-- 4.3: the type is well formed in the scope. -/
theorem within_check_spec {p : Program} (hp : Sized p) (scope : Usize) (T : Ty)
    {y : Result Bool} {Q : Prop} (hy : y ⦃ b => b = true ↔ Q ⦄) :
    (do
      let w ← checking.within p scope
      let b ← types.is_well_formed T w
      if b = true then y else ok false) ⦃ b => b = true ↔ WellFormedType p scope T ∧ Q ⦄ := by
  obtain ⟨w, hw, hwithin⟩ := spec_imp_exists (type_within_spec hp scope)
  rw [hw, bind_ok]
  exact and_spec (is_well_formed_spec hwithin T) fun _ => hy

/-- 6.4: the owner of a parameter is a term of the definition that the path of the origin of its
type evaluates to, and there is none without a path. -/
theorem owner_typed_spec (p : Program) (x : Parameter) (scope : Usize) :
    planning.owner_typed p x scope ⦃ b => b = true ↔ ∀ m, measureOf x.declared = some m →
      (∀ path, m.owned = .By path → ∃ e, x.owner = some e ∧ HasScope p e scope ∧
        OwnerSpells p e path) ∧ (¬ IsBy m.owned → x.owner = none) ⦄ := by
  unfold planning.owner_typed
  step as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp
  | some m =>
    unfold planning.owner_spelled
    simp only [Option.some.injEq, forall_eq']
    cases m.owned with
    | By path =>
      unfold planning.path_spelled
      simp only [Owned.By.injEq, forall_eq', IsBy, exists_eq', not_true_eq_false, false_imp_iff,
        and_true]
      cases x.owner with
      | none => simp
      | some e =>
        refine spec_mono (and_spec (has_scope_spec p e scope) fun _ =>
          owner_spells_spec p e path) fun b hb => ?_
        rw [hb]
        simp
    | _ => simp [IsBy]

/-- A check of a type, that is no index type. -/
theorem no_index_spec (T : Ty) {y : Result Bool} {Q : Prop} (hy : y ⦃ b => b = true ↔ Q ⦄) :
    (do
      let b ← types.has_index T
      if b = true then ok false else y)
        ⦃ b => b = true ↔ (∀ i, T.base ≠ .Index i) ∧ Q ⦄ := by
  step as ⟨b, hb⟩
  split_ifs with h
  · obtain ⟨x, hx⟩ := hb.mp h
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun hn => hn.1 x hx
  · have hn : ∀ i, T.base ≠ .Index i := fun i hi => h (hb.mpr ⟨i, hi⟩)
    refine spec_mono hy fun r hr => ?_
    rw [hr]
    exact ⟨fun hq => ⟨hn, hq⟩, And.right⟩

theorem parameters_typed_spec {p : Program} (hp : Sized p) (scope : Usize)
    (xs : Slice Parameter) : planning.parameters_typed p scope xs
      ⦃ b => b = true ↔ ∀ x ∈ xs.val, ParameterTyped p scope x ⦄ := by
  unfold planning.parameters_typed planning.parameters_typed_loop
  have hpred : ∀ x : Parameter, planning.predicates_typed p (alloc.vec.Vec.deref x.predicates)
      ⦃ b => b = true ↔ ∀ c ∈ x.predicates.val, HasKind p c.condition .Boolean ⦄ := by
    intro x
    have h := predicates_typed_spec p (alloc.vec.Vec.deref x.predicates)
    rw [deref_val] at h
    exact h
  exact each_spec xs _ (fun x _ => spec_mono (within_check_spec hp scope x.declared <|
      no_index_spec x.declared <|
      and_spec (row_typed_spec x) fun _ =>
      and_spec (owner_typed_spec p x scope) fun _ =>
      and_spec (rows_provided_spec p x.declared) fun _ =>
      and_spec (only_check_spec p x.scope fun v => type_fits_spec x.declared v.declared) fun _ =>
      and_spec (has_type_spec p x.term x.declared) fun _ =>
      and_spec (has_type_spec p x.given x.declared) fun _ =>
      and_spec (default_typed_spec p x.default x.declared) fun _ => hpred x)
      fun _ hb => hb.trans and_assoc.symm)
    (planning.parameter_typed p scope xs) (fun _ => rfl)
    (planning.parameters_typed_loop.body p scope xs) fun _ _ => rfl

theorem outlets_typed_spec {p : Program} (hp : Sized p) (scope : Usize) (os : Slice Outlet) :
    planning.outlets_typed p scope os ⦃ b => b = true ↔ ∀ o ∈ os.val,
      WellFormedType p scope o.declared ∧ HasType p o.body o.declared ⦄ := by
  unfold planning.outlets_typed planning.outlets_typed_loop
  exact each_spec os _ (fun o _ => within_check_spec hp scope o.declared <|
      has_type_spec p o.body o.declared)
    (planning.outlet_typed p scope os) (fun _ => rfl)
    (planning.outlets_typed_loop.body p scope os) fun _ _ => rfl

theorem definition_typed_spec {p : Program} (hp : Sized p) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) :
    planning.definition_typed p d
      ⦃ b => b = true ↔ DefinitionTyped p definition ⦄ := by
  unfold planning.definition_typed DefinitionTyped
  rw [index_eq hd, bind_ok]
  have h1 := parameters_typed_spec hp definition.scope (alloc.vec.Vec.deref definition.parameters)
  have h2 := outlets_typed_spec hp definition.scope (alloc.vec.Vec.deref definition.outlets)
  have h3 := providers_typed_spec p (alloc.vec.Vec.deref definition.providers)
  rw [deref_val] at h1 h2 h3
  exact and_spec h1 fun _ => and_spec h2 fun _ => h3

theorem parameters_ranked_spec (p : Program) (xs : Slice Parameter) :
    planning.parameters_ranked p xs ⦃ b => b = true ↔ ∀ x ∈ xs.val,
      ∃ v, variablesOf p x.scope = [v] ∧ x.rank.val ≤ v.rank.val ⦄ := by
  unfold planning.parameters_ranked planning.parameters_ranked_loop
  exact each_spec xs _ (fun x _ => only_check_spec p x.scope
      (f := fun v => ok (decide (x.rank ≤ v.rank))) (P := fun v => x.rank.val ≤ v.rank.val)
      fun v => by simp)
    (planning.parameter_ranked p xs) (fun _ => rfl)
    (planning.parameters_ranked_loop.body p xs) fun _ _ => rfl

/-- 6.2, for one definition. -/
theorem definition_ranked_spec (p : Program) (definition : Definition) :
    planning.definition_ranked p definition
      ⦃ b => b = true ↔ DefinitionRanked p definition ⦄ := by
  have h1 := parameters_ranked_spec p (alloc.vec.Vec.deref definition.parameters)
  have h2 := providers_ranked_spec p (alloc.vec.Vec.deref definition.providers)
  rw [deref_val] at h1 h2
  exact and_spec h1 fun _ => h2

/-- The premise of a definition that does not hold. -/
@[step]
theorem check_definition_spec {p : Program} (hp : Sized p) (d : Usize)
    (hd : d.val < p.definitions.val.length) :
    planning.check_definition p d ⦃ r => r = failing p (.Definition d) ⦄ := by
  have hg := List.getElem?_eq_getElem hd
  unfold planning.check_definition
  rw [failing_definition hg]
  step with definition_scoped_spec hp hg as ⟨a, ha⟩
  rw [index_usize_eq hg, bind_ok]
  step with definition_ranked_spec as ⟨b, hb⟩
  step with definition_typed_spec hp hg as ⟨c, hc⟩
  exact first_premise_spec ha (fun _ => hb) fun _ => hc

/-! ## Implicit parameters and the root -/

/-- The premise of an implicit parameter that does not hold. -/
@[step]
theorem check_implicit_spec {p : Program} (hp : Sized p) (g : Usize) (hg : g.val < p.implicits.val.length) :
    planning.check_implicit p g ⦃ r => r = failing p (.Implicit g) ⦄ := by
  have hi := List.getElem?_eq_getElem hg
  unfold planning.check_implicit
  rw [failing_implicit hi, index_eq hi, bind_ok]
  generalize p.implicits.val[g.val] = i
  step with has_scope_spec as ⟨b, hb⟩
  have hs : (if b = true then checking.is_applied p i.root i.applied else ok false)
      ⦃ r => r = true ↔ HasScope p i.root 0#usize ∧ (i.applied = true → IsApply p i.root) ⦄ := by
    rw [← hb]
    exact guard_spec fun _ => is_applied_spec p i.root i.applied
  step with hs as ⟨a, ha⟩
  step with has_rank_below_spec as ⟨b, hb⟩
  have h : planning.implicit_typed p i
      ⦃ b => b = true ↔ Free i.declared ∧ WellFormedType p 0#usize i.declared ∧
        HasType p i.root i.declared ⦄ :=
    and_spec (is_free_spec i.declared) fun _ =>
      within_check_spec hp 0#usize i.declared (has_type_spec p i.root i.declared)
  step with h as ⟨c, hc⟩
  exact first_premise_spec ha (fun _ => hb) fun _ => hc

/-- A list operator has the scope for its body. -/
theorem is_body_of_spec (node : Node) (s : Usize) : planning.is_body_of node s
    ⦃ b => b = true ↔ ∃ each, node.term = .Each each ∧ each.scope = s ⦄ := by
  unfold planning.is_body_of
  cases node.term <;> simp

/-- 6.1: every scope of a body is that of its list operator. -/
theorem scopes_owned_spec (p : Program) : planning.scopes_owned p
    ⦃ b => b = true ↔ ∀ (s : Usize) e d, p.scopes.val[s.val]? = some (.Body e d) →
      ∃ node each, p.terms.val[e.val]? = some node ∧ node.term = .Each each ∧
        each.scope = s ⦄ := by
  unfold planning.scopes_owned planning.scopes_owned_loop
  refine spec_mono (all_loop_spec (alloc.vec.Vec.len p.scopes) (planning.scope_owned p)
    (P := fun s => ∀ e d, p.scopes.val[s]? = some (.Body e d) →
      ∃ node each, p.terms.val[e.val]? = some node ∧ node.term = .Each each ∧
        each.scope = usize s) (fun s hs => ?_)
    (planning.scopes_owned_loop.body p) fun _ _ => rfl) fun b hb => ?_
  · have hi : s.val < p.scopes.val.length := by scalar_tac
    have hg := List.getElem?_eq_getElem hi
    unfold planning.scope_owned
    rw [index_eq hg, bind_ok, hg, usize_val]
    generalize p.scopes.val[s.val] = scope
    cases scope with
    | Body e d =>
      refine spec_mono (at_spec p.terms e fun node _ => is_body_of_spec node s) fun b hb => ?_
      rw [hb]
      constructor
      · rintro ⟨node, hn, each, ht, h⟩ e' d' he
        obtain ⟨rfl, rfl⟩ := Scope.Body.inj (Option.some.inj he)
        exact ⟨node, each, hn, ht, h⟩
      · intro h
        obtain ⟨node, each, hn, ht, h⟩ := h e d rfl
        exact ⟨node, hn, each, ht, h⟩
    | _ => simp
  · rw [hb]
    constructor
    · intro h s e d hs
      have := h s.val (by have := (List.getElem?_eq_some_iff.mp hs).1; scalar_tac) e d hs
      rwa [usize_val] at this
    · intro h s hs e d he
      exact h (usize s) e d (by rwa [val_usize (by scalar_tac)])

theorem root_rest_spec (p : Program) (hl : 0 < p.variables.val.length) :
    (do
      let v ← alloc.vec.Vec.index_usize p.variables 0#usize
      let b ← alloc.vec.Vec.is_empty v
      if b = true then
        if p.root < alloc.vec.Vec.len p.definitions then do
          let b1 ← planning.applications_listed p (alloc.vec.Vec.deref p.applications) none
          if b1 = true then planning.scopes_owned p else ok false
        else ok false
      else ok false) ⦃ b => b = true ↔ variablesOf p 0#usize = [] ∧
        p.root.val < p.definitions.val.length ∧ ApplicationsListed p p.applications.val none ∧
        ∀ (s : Usize) e d, p.scopes.val[s.val]? = some (.Body e d) → ∃ node each,
          p.terms.val[e.val]? = some node ∧ node.term = .Each each ∧ each.scope = s ⦄ := by
  have hg : p.variables.val[(0#usize : Usize).val]? = some p.variables.val[0] :=
    List.getElem?_eq_getElem hl
  rw [index_usize_eq hg, bind_ok, variablesOf_some hg]
  generalize p.variables.val[0] = v
  have he : alloc.vec.Vec.is_empty v ⦃ b => b = true ↔ v.val = [] ⦄ := by
    step as ⟨b, hb⟩
    simp_all
  exact and_spec he fun _ => guard_spec fun _ =>
    and_spec (applications_listed_spec p p.applications none) fun _ => scopes_owned_spec p

theorem root_scoped_spec (p : Program) :
    planning.root_scoped p ⦃ b => b = true ↔ RootScoped p ⦄ := by
  unfold planning.root_scoped RootScoped
  cases hs : p.scopes.val[0]? with
  | none =>
    have hl := List.getElem?_eq_none_iff.mp hs
    step as ⟨b, hb⟩
    have : b = true := by simp_all
    simp [this]
  | some s =>
    have hl := (List.getElem?_eq_some_iff.mp hs).1
    step as ⟨b, hb⟩
    have : b = false := by
      cases b
      · rfl
      · simp_all
    simp only [this, Bool.false_eq_true, ite_false]
    rw [index_usize_eq (a := s) (by simpa using hs), bind_ok]
    have h : planning.is_root_scope s ⦃ b => b = true ↔ some s = some Scope.Root ⦄ := by
      unfold planning.is_root_scope
      cases s <;> simp
    have h1 := guard_spec (c := alloc.vec.Vec.len p.variables = alloc.vec.Vec.len p.scopes)
      fun hc => root_rest_spec p (by
        have : p.variables.val.length = p.scopes.val.length := (UScalar.eq_equiv _ _).mp hc
        omega)
    refine spec_mono (and_spec h fun _ => h1) fun b hb => ?_
    rw [hb]
    simp only [UScalar.eq_equiv, alloc.vec.Vec.len_val]

theorem root_typed_spec (p : Program) :
    planning.root_typed p ⦃ b => b = true ↔ RootTyped p ⦄ := unargued_spec p p.root

/-- The premise of the root that does not hold. -/
@[step]
theorem check_root_spec (p : Program) :
    planning.check_root p ⦃ r => r = failing p .Program ⦄ := by
  unfold planning.check_root failing
  step with root_scoped_spec as ⟨a, ha⟩
  step with root_typed_spec as ⟨c, hc⟩
  exact first_premise_spec ha (fun _ => by simp) fun _ => hc

/-! ## Families (6.4) -/

theorem declarers_scoped_spec (p : Program) (ds : Slice Declarer) :
    planning.declarers_scoped p ds ⦃ b => b = true ↔
      (∀ x ∈ ds.val, ∃ definition, p.definitions.val[x.definition.val]? = some definition ∧
        HasScope p x.term definition.scope) ∧
      ds.val.Pairwise (fun a b => a.definition.val < b.definition.val) ⦄ := by
  unfold planning.declarers_scoped planning.declarers_scoped_loop
  refine spec_mono (all_loop_spec (Slice.len ds) (planning.declarer_scoped p ds)
    (P := fun i => ∀ h : i < ds.val.length,
      (∃ definition, p.definitions.val[ds.val[i].definition.val]? = some definition ∧
        HasScope p ds.val[i].term definition.scope) ∧
      (i = 0 ∨ ds.val[i - 1].definition.val < ds.val[i].definition.val)) (fun i hi => ?_)
    (planning.declarers_scoped_loop.body p ds) fun _ _ => rfl) fun b hb => ?_
  · have hi' : i.val < ds.val.length := by scalar_tac
    unfold planning.declarer_scoped
    step as ⟨a, ha⟩
    rw [ha]
    refine spec_mono (at_spec p.definitions _ (P := fun definition =>
      HasScope p ds.val[i.val].term definition.scope ∧
      (i.val = 0 ∨ ds.val[i.val - 1].definition.val < ds.val[i.val].definition.val))
      fun definition _ => and_spec (has_scope_spec p _ _) fun _ =>
        after_spec ds i hi' (·.definition)) fun b hb => ?_
    rw [hb]
    constructor
    · rintro ⟨definition, hd, hs, ho⟩ _
      exact ⟨⟨definition, hd, hs⟩, ho⟩
    · intro h
      obtain ⟨⟨definition, hd, hs⟩, ho⟩ := h hi'
      exact ⟨definition, hd, hs, ho⟩
  · rw [hb, ← ascending_iff, ← forall_getElem ds.val fun x => ∃ definition,
      p.definitions.val[x.definition.val]? = some definition ∧
        HasScope p x.term definition.scope]
    constructor
    · intro h
      exact ⟨fun i hi => (h i (by simpa using hi) hi).1, fun i hi => (h i (by simpa using hi) hi).2⟩
    · rintro ⟨h1, h2⟩ i - hi
      exact ⟨h1 i hi, h2 i hi⟩

/-- 6.1, for a family. -/
theorem family_scoped_spec (p : Program) (family : Family) :
    planning.units_scoped p (alloc.vec.Vec.deref family.units)
      ⦃ b => b = true ↔ FamilyScoped p family ⦄ := by
  unfold planning.units_scoped planning.units_scoped_loop
  refine spec_mono (each_spec (alloc.vec.Vec.deref family.units)
    (fun unit => match unit.scale with
      | Scale.Literal _ => ok true
      | Scale.Dynamic declarers => do
        let b ← alloc.vec.Vec.is_empty declarers
        if b = true then ok false
        else planning.declarers_scoped p (alloc.vec.Vec.deref declarers))
    (P := fun unit => ∀ ds, unit.scale = .Dynamic ds → ds.val ≠ [] ∧
      (∀ x ∈ ds.val, ∃ definition, p.definitions.val[x.definition.val]? = some definition ∧
        HasScope p x.term definition.scope) ∧
      ds.val.Pairwise (fun a b => a.definition.val < b.definition.val)) (fun unit _ => ?_)
    (planning.unit_scoped p _) (fun _ => rfl) (planning.units_scoped_loop.body p _)
    fun _ _ => rfl) fun b hb => ?_
  · cases unit.scale with
    | Literal q => simp
    | Dynamic ds =>
      simp only [Scale.Dynamic.injEq, forall_eq']
      step as ⟨b, hb⟩
      split_ifs with he
      · have : ds.val = [] := by simp_all
        simp [this]
      · have hne : ds.val ≠ [] := by simp_all
        have h := declarers_scoped_spec p (alloc.vec.Vec.deref ds)
        rw [deref_val] at h
        refine spec_mono h fun b hb => ?_
        rw [hb]
        simp [hne]
  · rw [hb, deref_val, FamilyScoped]

/-- 6.2, for a family. -/
theorem family_ranked_spec (p : Program) (family : Family) :
    planning.units_ranked p (alloc.vec.Vec.deref family.units)
      ⦃ b => b = true ↔ FamilyRanked p family ⦄ := by
  unfold planning.units_ranked planning.units_ranked_loop
  refine spec_mono (each_spec (alloc.vec.Vec.deref family.units)
    (fun unit => match unit.scale with
      | Scale.Literal _ => ok true
      | Scale.Dynamic declarers =>
        planning.declarers_ranked p (alloc.vec.Vec.deref declarers) unit.rank)
    (P := fun unit => ∀ ds, unit.scale = .Dynamic ds →
      ∀ x ∈ ds.val, HasRankBelow p x.term unit.rank) (fun unit _ => ?_)
    (planning.unit_ranked p _) (fun _ => rfl) (planning.units_ranked_loop.body p _)
    fun _ _ => rfl) fun b hb => ?_
  · cases unit.scale with
    | Literal q => simp
    | Dynamic ds =>
      simp only [Scale.Dynamic.injEq, forall_eq']
      unfold planning.declarers_ranked planning.declarers_ranked_loop
      have h := each_spec (alloc.vec.Vec.deref ds) _
        (fun x _ => has_rank_below_spec p x.term unit.rank)
        (planning.declarer_ranked p _ unit.rank) (fun _ => rfl)
        (planning.declarers_ranked_loop.body p _ unit.rank) fun _ _ => rfl
      rw [deref_val] at h
      exact h
  · rw [hb, deref_val, FamilyRanked]

theorem literal_typed_spec (q : rationals.Rational) : planning.literal_typed q
    ⦃ b => b = true ↔ Exact q ∧ 0 < rational q ⦄ := by
  unfold planning.literal_typed
  refine and_spec (is_exact_spec q) fun hq => ?_
  have hw := ((exact_iff q).mp hq).wf
  rw [rational_eq]
  step with is_negative_spec hw as ⟨n, hn⟩
  split_ifs with h
  · have := hn.mp h
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact not_lt.mpr this.le
  · step with is_zero_rational_spec hw as ⟨z, hz⟩
    have h2 := not_lt.mp fun hx => h (hn.mpr hx)
    cases z with
    | true => simp [hz.mp rfl]
    | false =>
      have : Rational.value q ≠ 0 := fun hx => by simpa using hz.mpr hx
      simpa using lt_of_le_of_ne h2 this.symm

/-- 6.4, for a family. -/
theorem family_typed_spec (p : Program) (family : Family) :
    planning.units_typed p (alloc.vec.Vec.deref family.units)
      ⦃ b => b = true ↔ FamilyTyped p family ⦄ := by
  unfold planning.units_typed planning.units_typed_loop
  refine spec_mono (each_spec (alloc.vec.Vec.deref family.units)
    (fun unit => match unit.scale with
      | Scale.Literal q => planning.literal_typed q
      | Scale.Dynamic declarers => planning.declarers_typed p (alloc.vec.Vec.deref declarers))
    (P := fun unit => match unit.scale with
      | .Literal q => Exact q ∧ 0 < rational q
      | .Dynamic ds => ∀ x ∈ ds.val, HasKind p x.term .Number) (fun unit _ => ?_)
    (planning.unit_typed p _) (fun _ => rfl) (planning.units_typed_loop.body p _)
    fun _ _ => rfl) fun b hb => ?_
  · cases unit.scale with
    | Literal q => exact literal_typed_spec q
    | Dynamic ds =>
      unfold planning.declarers_typed planning.declarers_typed_loop
      have h := each_spec (alloc.vec.Vec.deref ds) _ (fun x _ => has_kind_spec p x.term .Number)
        (planning.declarer_typed p _) (fun _ => rfl)
        (planning.declarers_typed_loop.body p _) fun _ _ => rfl
      rw [deref_val] at h
      exact h
  · rw [hb, deref_val]
    exact Iff.rfl

/-- The premise of a family that does not hold. -/
@[step]
theorem check_family_spec (p : Program) (f : Usize) (hf : f.val < p.families.val.length) :
    planning.check_family p f ⦃ r => r = failing p (.Family f) ⦄ := by
  have hg := List.getElem?_eq_getElem hf
  unfold planning.check_family
  rw [failing_family hg, index_eq hg, bind_ok]
  step with family_scoped_spec as ⟨a, ha⟩
  step with family_ranked_spec as ⟨b, hb⟩
  step with family_typed_spec as ⟨c, hc⟩
  exact first_premise_spec ha (fun _ => hb) fun _ => hc

/-! ## Every site -/

theorem with_premise_spec (rs : alloc.vec.Vec Rejection) (site : Site) (o : Option Premise)
    (h : rs.val.length < Usize.max) :
    planning.with_premise rs site o
      ⦃ r => r.val = rs.val ++ (o.map (Rejection.mk site)).toList ⦄ := by
  unfold planning.with_premise
  cases o with
  | none => simp
  | some premise =>
    step as ⟨r, hr⟩
    simp [hr]

/-- A loop that checks every site of a kind, after others. -/
theorem sites_spec (p : Program) (n : Usize) (site : Usize → Site)
    (hsite : ∀ i j, site i = site j → i = j) (f : Usize → Result (Option Premise))
    (hf : ∀ i : Usize, i.val < n.val → f i ⦃ r => r = failing p (site i) ⦄)
    (rs : alloc.vec.Vec Rejection) (hd : rs.val.Nodup)
    (hnew : ∀ r ∈ rs.val, ∀ i, r.site ≠ site i) (hl : rs.val.length + n.val ≤ Usize.max)
    (body : alloc.vec.Vec Rejection → Usize →
      Result (ControlFlow (alloc.vec.Vec Rejection × Usize) (alloc.vec.Vec Rejection)))
    (hbody : ∀ all i, body all i =
      if i < n then do
        let o ← f i
        let all1 ← planning.with_premise all (site i) o
        let i1 ← i + 1#usize
        ok (cont (all1, i1))
      else ok (done all)) :
    loop (fun x => match x with | (all, i) => body all i) (rs, 0#usize)
      ⦃ all => all.val.Nodup ∧ all.val.length ≤ rs.val.length + n.val ∧
        ∀ r, r ∈ all.val ↔ r ∈ rs.val ∨ ∃ i : Usize, i.val < n.val ∧ r.site = site i ∧
          failing p (site i) = some r.premise ⦄ := by
  apply loop.spec_decr_nat (measure := fun (q : alloc.vec.Vec Rejection × Usize) =>
      n.val - q.2.val)
    (inv := fun q => q.2.val ≤ n.val ∧ q.1.val.Nodup ∧
      q.1.val.length ≤ rs.val.length + q.2.val ∧
      ∀ r, r ∈ q.1.val ↔ r ∈ rs.val ∨ ∃ i : Usize, i.val < q.2.val ∧ r.site = site i ∧
        failing p (site i) = some r.premise)
  · rintro ⟨all, i⟩ ⟨hi, hn, hlen, hm⟩
    simp only at hi hn hlen hm ⊢
    rw [hbody]
    split_ifs with hc
    · have hi' : i.val < n.val := by scalar_tac
      step with hf i hi' as ⟨o, ho⟩
      step with with_premise_spec all (site i) o (by omega) as ⟨all', hall⟩
      step as ⟨i', hi''⟩
      have hmem : ∀ r, r ∈ (o.map (Rejection.mk (site i))).toList ↔
          r.site = site i ∧ failing p (site i) = some r.premise := by
        intro r
        rw [← ho]
        cases o with
        | none => simp
        | some premise =>
          obtain ⟨s, q⟩ := r
          simp only [Option.map_some, Option.toList_some, List.mem_singleton, Rejection.mk.injEq,
            Option.some.injEq]
          exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
      refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · rw [hall, List.nodup_append]
        refine ⟨hn, by cases o <;> simp, ?_⟩
        rintro a ha b hb rfl
        have hs := ((hmem a).mp hb).1
        rcases (hm a).mp ha with h | ⟨j, hj, hs', -⟩
        · exact hnew a h i hs
        · have := hsite i j (hs ▸ hs')
          subst this
          omega
      · have : ((o.map (Rejection.mk (site i))).toList).length ≤ 1 := by cases o <;> simp
        rw [hall, List.length_append, hi'']
        omega
      · intro r
        rw [hall, List.mem_append, hm, hmem, hi'']
        constructor
        · rintro ((h | ⟨j, hj, h⟩) | h)
          · exact .inl h
          · exact .inr ⟨j, by omega, h⟩
          · exact .inr ⟨i, by omega, h⟩
        · rintro (h | ⟨j, hj, h⟩)
          · exact .inl (.inl h)
          · rcases Nat.lt_or_ge j.val i.val with hl | hl
            · exact .inl (.inr ⟨j, hl, h⟩)
            · have : j = i := by scalar_tac
              exact .inr (this ▸ h)
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      rw [← this]
      exact ⟨hn, hlen, hm⟩
  · exact ⟨by simp, hd, by simp, by simp⟩

theorem failing_term_range {p : Program} {e : Usize} {premise : Premise}
    (h : failing p (.Term e) = some premise) : e.val < p.terms.val.length := by
  cases hg : p.terms.val[e.val]? with
  | none => simp [failing, hg] at h
  | some a => exact (List.getElem?_eq_some_iff.mp hg).1

theorem failing_definition_range {p : Program} {d : Usize} {premise : Premise}
    (h : failing p (.Definition d) = some premise) : d.val < p.definitions.val.length := by
  cases hg : p.definitions.val[d.val]? with
  | none => simp [failing, hg] at h
  | some a => exact (List.getElem?_eq_some_iff.mp hg).1

theorem failing_implicit_range {p : Program} {g : Usize} {premise : Premise}
    (h : failing p (.Implicit g) = some premise) : g.val < p.implicits.val.length := by
  cases hg : p.implicits.val[g.val]? with
  | none => simp [failing, hg] at h
  | some a => exact (List.getElem?_eq_some_iff.mp hg).1

theorem failing_family_range {p : Program} {f : Usize} {premise : Premise}
    (h : failing p (.Family f) = some premise) : f.val < p.families.val.length := by
  cases hg : p.families.val[f.val]? with
  | none => simp [failing, hg] at h
  | some a => exact (List.getElem?_eq_some_iff.mp hg).1

/-- 6: `check` reports, once each, the first premise that does not hold at every site. -/
@[step]
theorem check_spec {p : Program} (hp : Sized p) : planning.check p
    ⦃ rs => rs.val.Nodup ∧ ∀ r, r ∈ rs.val ↔ failing p r.site = some r.premise ⦄ := by
  have ht := hp.terms
  have hd := hp.definitions
  have hi := hp.implicits
  have hf := hp.families
  unfold planning.check
  step with check_root_spec as ⟨o, ho⟩
  step with with_premise_spec (alloc.vec.Vec.new Rejection) .Program o (by simp; scalar_tac)
    as ⟨v0, h0⟩
  have hl0 : v0.val.length ≤ 1 := by rw [h0]; cases o <;> simp
  have hn0 : v0.val.Nodup := by rw [h0]; cases o <;> simp
  have hm0 : ∀ r, r ∈ v0.val ↔ r.site = .Program ∧ failing p .Program = some r.premise := by
    intro r
    obtain ⟨s, q⟩ := r
    have hv : (alloc.vec.Vec.new Rejection).val = [] := by simp
    rw [h0, ← ho, hv]
    cases o with
    | none => simp
    | some premise =>
      simp only [List.nil_append, Option.map_some, Option.toList_some,
        List.mem_singleton, Rejection.mk.injEq, Option.some.injEq]
      exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
  have h1 := sites_spec p (alloc.vec.Vec.len p.terms) Site.Term (fun _ _ h => by simpa using h)
    (planning.check_term p) (fun e he => check_term_spec hp e (by scalar_tac)) v0 hn0
    (fun r hr i => by rw [((hm0 r).mp hr).1]; simp) (by scalar_tac)
    (planning.check_terms_loop.body p) fun _ _ => rfl
  unfold planning.check_terms planning.check_terms_loop
  step with h1 as ⟨v1, hn1, hl1, hm1⟩
  have h2 := sites_spec p (alloc.vec.Vec.len p.definitions) Site.Definition
    (fun _ _ h => by simpa using h) (planning.check_definition p)
    (fun d hd => check_definition_spec hp d (by scalar_tac)) v1 hn1
    (fun r hr i => by
      rcases (hm1 r).mp hr with h | ⟨j, -, h, -⟩
      · rw [((hm0 r).mp h).1]; simp
      · rw [h]; simp) (by scalar_tac)
    (planning.check_definitions_loop.body p) fun _ _ => rfl
  unfold planning.check_definitions planning.check_definitions_loop
  step with h2 as ⟨v2, hn2, hl2, hm2⟩
  have h3 := sites_spec p (alloc.vec.Vec.len p.implicits) Site.Implicit
    (fun _ _ h => by simpa using h) (planning.check_implicit p)
    (fun g hg => check_implicit_spec hp g (by scalar_tac)) v2 hn2
    (fun r hr i => by
      rcases (hm2 r).mp hr with h | ⟨j, -, h, -⟩
      · rcases (hm1 r).mp h with h | ⟨j, -, h, -⟩
        · rw [((hm0 r).mp h).1]; simp
        · rw [h]; simp
      · rw [h]; simp) (by scalar_tac)
    (planning.check_implicits_loop.body p) fun _ _ => rfl
  unfold planning.check_implicits planning.check_implicits_loop
  step with h3 as ⟨v3, hn3, hl3, hm3⟩
  have h4 := sites_spec p (alloc.vec.Vec.len p.families) Site.Family
    (fun _ _ h => by simpa using h) (planning.check_family p)
    (fun f hf => check_family_spec p f (by scalar_tac)) v3 hn3
    (fun r hr i => by
      rcases (hm3 r).mp hr with h | ⟨j, -, h, -⟩
      · rcases (hm2 r).mp h with h | ⟨j, -, h, -⟩
        · rcases (hm1 r).mp h with h | ⟨j, -, h, -⟩
          · rw [((hm0 r).mp h).1]; simp
          · rw [h]; simp
        · rw [h]; simp
      · rw [h]; simp) (by scalar_tac)
    (planning.check_families_loop.body p) fun _ _ => rfl
  unfold planning.check_families planning.check_families_loop
  refine spec_mono h4 fun v4 hv4 => ?_
  obtain ⟨hn4, -, hm4⟩ := hv4
  refine ⟨hn4, fun r => ?_⟩
  rw [hm4, hm3, hm2, hm1, hm0]
  constructor
  · rintro ((((h | ⟨i, -, h⟩) | ⟨i, -, h⟩) | ⟨i, -, h⟩) | ⟨i, -, h⟩) <;>
      (rw [h.1]; exact h.2)
  · intro h
    cases hs : r.site with
    | Program => rw [hs] at h; exact .inl (.inl (.inl (.inl ⟨rfl, h⟩)))
    | Term e =>
      rw [hs] at h
      have hr := failing_term_range h
      exact .inl (.inl (.inl (.inr ⟨e, by simpa using hr, rfl, h⟩)))
    | Definition d =>
      rw [hs] at h
      have hr := failing_definition_range h
      exact .inl (.inl (.inr ⟨d, by simpa using hr, rfl, h⟩))
    | Implicit g =>
      rw [hs] at h
      have hr := failing_implicit_range h
      exact .inl (.inr ⟨g, by simpa using hr, rfl, h⟩)
    | Family f =>
      rw [hs] at h
      have hr := failing_family_range h
      exact .inr ⟨f, by simpa using hr, rfl, h⟩

end Lemma.Proofs
