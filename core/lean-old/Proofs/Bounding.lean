import Proofs.TypeFunctions

/-! The layout, the bound and the assembly of `plan` (`core/src/planning/mod.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open ir.program evaluation.request planning planning.rejections planning.layout Specification

/-! ## The size (6.6) -/

theorem is_term_sized_spec (terms : Slice Node) (e : Usize) (he : e.val < terms.val.length) :
    planning.sizes.is_term_sized terms e ⦃ b => b = true ↔ width terms.val[e.val].term ≤ 1048576 ⦄ := by
  unfold planning.sizes.is_term_sized planning.sizes.SIZE
  step as ⟨n, hn⟩
  rw [← hn]
  cases n.term <;> simp only [spec_ok, width, decide_eq_true_eq, Nat.zero_le] <;>
    constructor <;> intro h <;> scalar_tac

theorem is_type_sized_spec (T : Ty) : planning.sizes.is_type_sized T ⦃ b => b = true ↔
    lengthOf T ≤ 1048576 ∧ unitCount T ≤ 1048576 ⦄ := by
  unfold planning.sizes.is_type_sized planning.sizes.SIZE unitCount
  step with base_measure_spec T as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none =>
    simp only
    step as ⟨i, hi⟩
    rw [← hi]
    simp only [decide_eq_true_eq, Nat.zero_le, and_true]
    constructor <;> intro h <;> scalar_tac
  | some m =>
    simp only
    step as ⟨i, hi⟩
    rw [← hi]
    split_ifs with h
    · simp only [spec_ok, decide_eq_true_eq]
      constructor
      · intro h'; exact ⟨by scalar_tac, by scalar_tac⟩
      · intro h'; have := h'.2; scalar_tac
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      intro h'; have := h'.1; scalar_tac

theorem is_node_sized_spec (terms : Slice Node) (e : Usize) (he : e.val < terms.val.length) :
    planning.sizes.is_node_sized terms e ⦃ b => b = true ↔
      width terms.val[e.val].term ≤ 1048576 ∧ lengthOf terms.val[e.val].ty ≤ 1048576 ∧
        unitCount terms.val[e.val].ty ≤ 1048576 ⦄ := by
  unfold planning.sizes.is_node_sized
  have h1 := is_term_sized_spec terms e he
  step with h1 as ⟨b, hb⟩
  split_ifs with h
  · step as ⟨n, hn⟩
    refine spec_mono (is_type_sized_spec n.ty) fun r hr => ?_
    rw [hr, ← hb, ← hn]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro h'; exact h (hb.mpr h'.1)

@[step]
theorem are_terms_sized_spec (terms : Slice Node) :
    planning.sizes.are_terms_sized terms ⦃ b => b = true ↔ ∀ n ∈ terms.val,
      width n.term ≤ 1048576 ∧ lengthOf n.ty ≤ 1048576 ∧ unitCount n.ty ≤ 1048576 ⦄ := by
  unfold planning.sizes.are_terms_sized
  exact all_elements_spec terms (planning.sizes.is_node_sized terms)
    (P := fun n => width n.term ≤ 1048576 ∧ lengthOf n.ty ≤ 1048576 ∧ unitCount n.ty ≤ 1048576)
    (fun e he => is_node_sized_spec terms e he)

theorem is_parameter_sized_spec (parameters : Slice Parameter) (x : Usize)
    (hx : x.val < parameters.val.length) :
    planning.sizes.is_parameter_sized parameters x ⦃ b =>
      b = true ↔ parameters.val[x.val].predicates.val.length ≤ 1048576 ⦄ := by
  unfold planning.sizes.is_parameter_sized planning.sizes.SIZE
  step as ⟨q, hq⟩
  rw [← hq]
  simp only [decide_eq_true_eq]
  constructor <;> intro h <;> scalar_tac

@[step]
theorem are_parameters_sized_spec (parameters : Slice Parameter) :
    planning.sizes.are_parameters_sized parameters ⦃ b =>
      b = true ↔ ∀ x ∈ parameters.val, x.predicates.val.length ≤ 1048576 ⦄ := by
  unfold planning.sizes.are_parameters_sized
  exact all_elements_spec parameters (planning.sizes.is_parameter_sized parameters)
    (P := fun x => x.predicates.val.length ≤ 1048576)
    (fun x hx => is_parameter_sized_spec parameters x hx)

theorem is_definition_sized_spec (definitions : Slice Definition) (d : Usize)
    (hd : d.val < definitions.val.length) :
    planning.sizes.is_definition_sized definitions d ⦃ b => b = true ↔
      definitions.val[d.val].parameters.val.length ≤ 1048576 ∧
      definitions.val[d.val].outlets.val.length ≤ 1048576 ∧
      ∀ x ∈ definitions.val[d.val].parameters.val, x.predicates.val.length ≤ 1048576 ⦄ := by
  unfold planning.sizes.is_definition_sized planning.sizes.SIZE
  step as ⟨q, hq⟩
  rw [← hq]
  split_ifs with h1 h2
  · step as ⟨b, hb⟩
    rw [hb, deref_val]
    constructor
    · intro h; exact ⟨by scalar_tac, by scalar_tac, h⟩
    · intro h; exact h.2.2
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro h; have := h.2.1; scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro h; have := h.1; scalar_tac

@[step]
theorem are_definitions_sized_spec (definitions : Slice Definition) :
    planning.sizes.are_definitions_sized definitions ⦃ b => b = true ↔
      ∀ d ∈ definitions.val, d.parameters.val.length ≤ 1048576 ∧
        d.outlets.val.length ≤ 1048576 ∧
        ∀ x ∈ d.parameters.val, x.predicates.val.length ≤ 1048576 ⦄ := by
  unfold planning.sizes.are_definitions_sized
  exact all_elements_spec definitions (planning.sizes.is_definition_sized definitions)
    (P := fun d => d.parameters.val.length ≤ 1048576 ∧ d.outlets.val.length ≤ 1048576 ∧
      ∀ x ∈ d.parameters.val, x.predicates.val.length ≤ 1048576)
    (fun d hd => is_definition_sized_spec definitions d hd)

/-- 6.6: whether the program is not larger than a program can be. -/
@[step]
theorem is_sized_spec (p : Program) : planning.sizes.is_sized p ⦃ b => b = true ↔ Sized p ⦄ := by
  unfold planning.sizes.is_sized planning.sizes.SIZE
  dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · step as ⟨a, ha⟩
    split_ifs with h6
    · step as ⟨b, hb⟩
      rw [hb, deref_val]
      rw [deref_val] at ha
      constructor
      · intro h
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, ha.mp h6, by scalar_tac, h⟩
      · intro h; exact h.parameters
    · simp only [spec_ok, Bool.false_eq_true, false_iff]
      intro h; exact h6 (ha.mpr (by rw [deref_val]; exact h.widths))
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro h; have := h.families; scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro h; have := h.implicits; scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro h; have := h.definitions; scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro h; have := h.scopes; scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]
    intro h; have := h.terms; scalar_tac

/-! ## What the premises give the layout and the bound -/

private theorem firstOf_none {a b c : Prop} : firstOf a b c = none ↔ a ∧ b ∧ c := by
  unfold firstOf
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

/-- The body of a list operator has a scope after that of the operator. -/
def Bodied (p : Program) : Prop :=
  ∀ (s : Nat) e d, p.scopes.val[s]? = some (.Body e d) → ∃ node each list,
    p.terms.val[e.val]? = some node ∧ node.term = .Each each ∧ node.scope.val < s ∧
    p.terms.val[each.list.val]? = some list

/-- What the layout and the bound need of the program. -/
structure Countable (p : Program) : Prop where
  size : Sized p
  termScope : ∀ node ∈ p.terms.val, node.scope.val < p.scopes.val.length
  root : p.root.val < p.definitions.val.length
  /-- An application in a root binding term is of a definition. -/
  rootCallee : ∀ e ∈ p.applications.val, ∃ node application,
    p.terms.val[e.val]? = some node ∧ node.term = .Apply application ∧
    application.definition.val < p.definitions.val.length
  /-- An application in a definition is of one listed before it. -/
  callee : ∀ (d : Nat) (definition : Definition), p.definitions.val[d]? = some definition →
    ∀ e ∈ definition.applications.val, ∃ node application,
      p.terms.val[e.val]? = some node ∧ node.term = .Apply application ∧
      application.definition.val < d
  /-- The rows of a parameter are of a definition. -/
  rows : ∀ definition ∈ p.definitions.val, ∀ x ∈ definition.parameters.val, ∀ d,
    rowDefinition x.declared = some d → d.val < p.definitions.val.length
  bodies : Bodied p

private theorem term_premises {p : Program} (hpr : Premises p)
    (e : Usize) (node : Node) (h : p.terms.val[e.val]? = some node) : Scoped p e node := by
  have := hpr (.Term e)
  simp only [failing, h] at this
  exact (firstOf_none.mp this).1

theorem listed_callee {p : Program} (hpr : Premises p)
    {applications : List Usize} {d : Option Usize} (hl : ApplicationsListed p applications d)
    (e : Usize) (he : e ∈ applications) : ∃ node application,
      p.terms.val[e.val]? = some node ∧ node.term = .Apply application ∧
      match d with
      | none => application.definition.val < p.definitions.val.length
      | some d => application.definition.val < d.val := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  obtain ⟨node, scope, application, hn, hs, hd, ht, -⟩ := hl i _ (List.getElem?_eq_getElem hi)
  refine ⟨node, application, hn, ht, ?_⟩
  obtain ⟨scope', hs', -, hm⟩ := term_premises hpr _ node hn
  obtain rfl : scope = scope' := by rw [hs] at hs'; exact Option.some.inj hs'
  rw [ht] at hm
  have ha := hm.1
  unfold ApplicationScoped at ha
  rw [hd] at ha
  cases d with
  | none => exact ha.2.1
  | some d => exact ha.2.1

theorem bodied {p : Program} (hpr : Premises p) : Bodied p := by
  have hroot := hpr .Program
  simp only [failing] at hroot
  obtain ⟨⟨-, -, -, -, -, hb⟩, -⟩ := firstOf_none.mp hroot
  intro s e d hs
  obtain ⟨u, rfl⟩ := exists_index p.scopes (List.getElem?_eq_some_iff.mp hs).1
  obtain ⟨node, each, hn, ht, rfl⟩ := hb u e d hs
  obtain ⟨scope, -, hparts, hm⟩ := term_premises hpr _ node hn
  rw [ht] at hm hparts
  obtain ⟨list, hl, -⟩ := hparts each.list (by simp [parts])
  exact ⟨node, each, list, hn, ht, hm.2.1, hl⟩

theorem countable {p : Program} (hsz : Sized p) (hpr : Premises p) :
    Countable p := by
  have hroot := hpr .Program
  simp only [failing] at hroot
  obtain ⟨⟨-, -, -, hr, hl, -⟩, -⟩ := firstOf_none.mp hroot
  refine ⟨hsz, fun node hn => ?_, hr, listed_callee hpr hl, fun d definition hd => ?_,
    fun definition hd x hx d hrow => ?_, bodied hpr⟩
  · obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hn
    obtain ⟨u, rfl⟩ := exists_index p.terms he
    obtain ⟨scope, hs, -⟩ := term_premises hpr u _ (List.getElem?_eq_getElem he)
    exact (List.getElem?_eq_some_iff.mp hs).1
  · obtain ⟨u, rfl⟩ := exists_index p.definitions (List.getElem?_eq_some_iff.mp hd).1
    have := hpr (.Definition u)
    simp only [failing, hd] at this
    exact listed_callee hpr (firstOf_none.mp this).1.2.2.2.2.2.2.2.2
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨u, rfl⟩ := exists_index p.definitions hi
    have := hpr (.Definition u)
    simp only [failing, List.getElem?_eq_getElem hi] at this
    obtain ⟨-, -, -, hrows, -⟩ := (firstOf_none.mp this).2.2.1 x hx
    obtain ⟨callee, hcallee, -⟩ := hrows d hrow
    exact (List.getElem?_eq_some_iff.mp hcallee).1

/-! ## The layout (6.6) -/

@[step]
theorem no_sizes_spec (count : Usize) :
    planning.layout.zeros count ⦃ v => v.val = List.replicate count.val 0#usize ⦄ := by
  unfold planning.layout.zeros planning.layout.zeros_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => count.val - q.2.val)
    (inv := fun q => q.2.val ≤ count.val ∧ q.1.val = List.replicate q.2.val 0#usize)
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold planning.layout.zeros_loop.body
    simp only at hi hv ⊢
    split_ifs with hc
    · have hl : v.length < Usize.max := by
        have : v.length = i.val := by simp [alloc.vec.Vec.length, hv]
        scalar_tac
      step as ⟨v', hv'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv', hv, hi', List.replicate_succ']
    · simp only [spec_ok]
      rw [hv]
      congr 1
      scalar_tac
  · simp

@[step]
theorem no_layout_spec (p : Program) : planning.layout.no_layout p ⦃ l =>
    l.sizes.val = List.replicate p.scopes.val.length 0#usize ∧ l.positions.val = [] ⦄ := by
  unfold planning.layout.no_layout
  step as ⟨v, hv⟩
  simp [hv]

/-- The layout of the first terms. -/
structure PlacedTerms (p : Program) (n : Nat) (layout : Layout) : Prop where
  sizes : layout.sizes.val.map (·.val) = (List.range p.scopes.val.length).map fun scope =>
    ((p.terms.val.take n).filter fun node => node.scope.val = scope).length
  positions : layout.positions.val.length = n
  position : ∀ (e : Nat) (node : Node) (k : Usize), p.terms.val[e]? = some node →
    layout.positions.val[e]? = some k →
    k.val = ((p.terms.val.take e).filter fun n => n.scope = node.scope).length

theorem filter_scope (l : List Node) (scope : Usize) :
    (l.filter fun n => n.scope.val = scope.val) = l.filter fun n => n.scope = scope := by
  congr 1
  funext n
  simp only [decide_eq_decide]
  exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩

theorem place_term_spec (p : Program) (hc : Countable p) (layout : Layout) (e : Usize)
    (he : e.val < p.terms.val.length) (h : PlacedTerms p e.val layout) :
    planning.layout.place_term p layout e ⦃ l => PlacedTerms p (e.val + 1) l ⦄ := by
  unfold planning.layout.place_term
  have hterms := hc.size.terms
  step as ⟨n, hn⟩
  have hs : n.scope.val < p.scopes.val.length :=
    hc.termScope n (by rw [hn]; exact List.getElem_mem he)
  have hlen : layout.sizes.val.length = p.scopes.val.length := by
    have := congrArg List.length h.sizes
    simpa using this
  step as ⟨position, hposition⟩
  have hpos : position.val =
      ((p.terms.val.take e.val).filter fun node => node.scope.val = n.scope.val).length := by
    have := congrArg (·[n.scope.val]?) h.sizes
    simpa [hlen, hs, ← hposition] using this
  have hsmall : position.val ≤ e.val := by
    rw [hpos]
    refine (List.length_filter_le _ _).trans ?_
    simp
  have hposl := h.positions
  have hl : layout.positions.length < Usize.max := by scalar_tac
  step as ⟨v, hv⟩
  step as ⟨i, hi⟩
  step as ⟨x, back, hx, hback⟩
  subst hback
  have htake : p.terms.val.take (e.val + 1) = p.terms.val.take e.val ++ [n] := by
    rw [List.take_succ_eq_append_getElem he, hn]
  refine ⟨?_, ?_, ?_⟩
  · rw [alloc.vec.Vec.set_val_eq, List.map_set, h.sizes, htake]
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_set]
    by_cases hj : j < p.scopes.val.length
    · by_cases hjs : n.scope.val = j
      · subst hjs
        simp [hi, hpos, hs, List.filter_append]
      · simp [hj, hjs, List.filter_append]
    · have : n.scope.val ≠ j := by omega
      simp [hj, this]
  · rw [hv]
    simp [hposl]
  · intro e' node k hnode hk
    rw [hv] at hk
    rcases Nat.lt_or_ge e' e.val with hlt | hge
    · rw [List.getElem?_append_left (by omega)] at hk
      exact h.position e' node k hnode hk
    · have hb := (List.getElem?_eq_some_iff.mp hk).1
      have : e' = e.val := by simp [hposl] at hb; omega
      subst this
      rw [List.getElem?_append_right (by omega), hposl] at hk
      obtain rfl : position = k := by simpa using hk
      obtain rfl : n = node := by
        rw [List.getElem?_eq_getElem he, ← hn] at hnode
        exact Option.some.inj hnode
      rw [hpos, filter_scope]

theorem lay_out_countable (p : Program) (hc : Countable p) :
    planning.layout.lay_out p ⦃ l => IsLayout p l ⦄ := by
  unfold planning.layout.lay_out planning.layout.lay_out_loop
  step as ⟨l, hsizes, hpositions⟩
  apply loop.spec_decr_nat
    (measure := fun (q : Layout × Usize) => p.terms.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ p.terms.val.length ∧ PlacedTerms p q.2.val q.1)
  · rintro ⟨l, e⟩ ⟨he, h⟩
    unfold planning.layout.lay_out_loop.body
    simp only at he h ⊢
    split_ifs with hlt
    · have he' : e.val < p.terms.val.length := by scalar_tac
      have hp := place_term_spec p hc l e he' h
      step with hp as ⟨l', hl'⟩
      step as ⟨e', he''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [he'']
      exact hl'
    · simp only [spec_ok]
      have hen : e.val = p.terms.val.length := by scalar_tac
      rw [hen] at h
      refine ⟨?_, h.positions, h.position⟩
      rw [h.sizes, List.take_length]
      rfl
  · refine ⟨by simp, ?_, by simp [hpositions], by simp [hpositions]⟩
    rw [hsizes]
    apply List.ext_getElem?
    intro j
    by_cases hj : j < p.scopes.val.length <;> simp [hj]

/-- Every term has the next position in its scope. -/
theorem lay_out_spec (p : Program) (hsz : Sized p) (hpr : Premises p) :
    planning.layout.lay_out p ⦃ l => IsLayout p l ⦄ :=
  lay_out_countable p (countable hsz hpr)

/-! ## Numbers that can be too large for one -/

/-- The number, or none when it is too large. -/
def Saturates (a : Option Usize) (n : Nat) : Prop :=
  match a with
  | some a => a.val = n
  | none => Usize.max < n

@[step]
theorem plus_spec (a b : Option Usize) {m n : Nat} (ha : Saturates a m) (hb : Saturates b n) :
    planning.passes.plus a b ⦃ r => Saturates r (m + n) ⦄ := by
  unfold planning.passes.plus
  cases a with
  | none => simp only [spec_ok, Saturates] at *; omega
  | some a =>
    cases b with
    | none => simp only [spec_ok, Saturates] at *; omega
    | some b =>
      have h := Usize.checked_add_bv_spec a b
      simp only [spec_ok, Saturates] at *
      cases hr : Usize.checked_add a b with
      | none => simp only [hr] at h ⊢; omega
      | some r => simp only [hr] at h ⊢; omega

@[step]
theorem times_spec (a : Option Usize) (b : Usize) {m : Nat} (ha : Saturates a m) :
    planning.passes.times a b ⦃ r => Saturates r (m * b.val) ⦄ := by
  unfold planning.passes.times
  split_ifs with h0
  · simp [Saturates, h0]
  · have hb : 0 < b.val := by scalar_tac
    cases a with
    | none =>
      simp only [spec_ok, Saturates] at *
      have := Nat.le_mul_of_pos_right m hb
      omega
    | some a =>
      have h := Usize.checked_mul_bv_spec a b
      simp only [spec_ok, Saturates] at *
      subst ha
      cases hr : Usize.checked_mul a b with
      | none => simp only [hr] at h ⊢; exact h
      | some r => simp only [hr] at h ⊢; exact h.2.1

/-! ## The number of instances of every definition (6.6) -/

/-- What is there of a number of instances before any definition is counted. -/
noncomputable def baseCount (p : Program) (rows d : Nat) : Nat :=
  (if p.root.val = d then 1 else 0) + rowsOf p rows d + applicationsOf p p.applications.val d

/-- The number of applications of one definition in another. -/
def callsOf (p : Program) (d' : Fin p.definitions.val.length) (d : Nat) : Nat :=
  applicationsOf p (p.definitions.val[d']).applications.val d

/-- The number of instances of every definition, from the last to the first. -/
noncomputable def countOf (p : Program) (rows d : Nat) : Nat :=
  baseCount p rows d + ((List.finRange p.definitions.val.length).map fun d' =>
    if d < d'.val then countOf p rows d'.val * callsOf p d' d else 0).sum
termination_by p.definitions.val.length - d
decreasing_by omega

theorem isCount_countOf (p : Program) (rows : Nat) : IsCount p rows (countOf p rows) := by
  intro d
  rw [countOf]
  rfl

/-- There is one number of instances of every definition. -/
theorem isCount_unique {p : Program} {rows : Nat} {a b : Nat → Nat}
    (ha : IsCount p rows a) (hb : IsCount p rows b) :
    a = b := by
  funext d
  induction hn : p.definitions.val.length - d using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    subst hn
    rw [ha d, hb d]
    congr 2
    apply List.map_congr_left
    intro d' _
    split_ifs with h
    · rw [ih _ (by omega) d'.val rfl]
    · rfl

/-- The number of instances that the root and the definitions from `k` on make. -/
noncomputable def partialCount (p : Program) (rows k d : Nat) : Nat :=
  baseCount p rows d + ∑ d' : Fin p.definitions.val.length,
    if k ≤ d'.val ∧ d < d'.val then countOf p rows d'.val * callsOf p d' d else 0

theorem partialCount_last (p : Program) (rows d : Nat) :
    partialCount p rows p.definitions.val.length d = baseCount p rows d := by
  unfold partialCount
  rw [Finset.sum_eq_zero, Nat.add_zero]
  intro d' _
  rw [ite_eq_right]
  omega

theorem partialCount_eq (p : Program) (rows : Nat) {k d : Nat} (h : k ≤ d + 1) :
    partialCount p rows k d = countOf p rows d := by
  rw [countOf, partialCount, Fin.sum_univ_def]
  congr 2
  apply List.map_congr_left
  intro d' _
  have : (k ≤ d'.val ∧ d < d'.val) ↔ d < d'.val := by omega
  simp [this]

theorem applicationsOf_append (p : Program) (a b : List Usize) (d : Nat) :
    applicationsOf p (a ++ b) d = applicationsOf p a d + applicationsOf p b d := by
  simp [applicationsOf, List.filter_append]

theorem applicationsOf_zero {p : Program} {l : List Usize} {d : Nat}
    (h : ∀ e ∈ l, ∃ node application, p.terms.val[e.val]? = some node ∧
      node.term = .Apply application ∧ application.definition.val ≠ d) :
    applicationsOf p l d = 0 := by
  unfold applicationsOf
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  obtain ⟨node, application, hn, ht, hd⟩ := h e he
  simp [appliedBy, hn, ht, hd]

theorem partialCount_step (p : Program) (rows : Nat) (hc : Countable p)
    (k : Fin p.definitions.val.length) (d : Nat) :
    partialCount p rows k.val d =
      partialCount p rows (k.val + 1) d + countOf p rows k.val * callsOf p k d := by
  unfold partialCount
  rw [Nat.add_assoc]
  congr 1
  have hz : ¬ d < k.val → callsOf p k d = 0 := by
    intro hd
    apply applicationsOf_zero
    intro e he
    obtain ⟨node, application, hn, ht, hlt⟩ := hc.callee k.val _
      (List.getElem?_eq_getElem k.isLt) e he
    exact ⟨node, application, hn, ht, by omega⟩
  have hk : countOf p rows k.val * callsOf p k d = ∑ d' : Fin p.definitions.val.length,
      if k = d' then countOf p rows d'.val * callsOf p d' d else 0 := by
    rw [Finset.sum_ite_eq]
    simp
  rw [hk, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d' _
  by_cases he : k = d'
  · subst he
    by_cases hd : d < k.val
    · simp [hd]
    · simp [hd, hz hd]
  · have hne : k.val ≠ d'.val := fun h => he (Fin.ext h)
    have : (k.val ≤ d'.val ∧ d < d'.val) ↔ (k.val + 1 ≤ d'.val ∧ d < d'.val) := by omega
    simp only [this, he, ite_false, Nat.add_zero]

theorem rowsOf_zero {p : Program} (rows : Nat) (hc : Countable p) {d : Nat}
    (hd : p.definitions.val.length ≤ d) : rowsOf p rows d = 0 := by
  unfold rowsOf
  rw [ite_eq_right]
  rintro ⟨definition, hdef, x, hx, h⟩
  obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp h
  have := hc.rows definition hdef x hx d' hd'
  omega

theorem countOf_none (p : Program) (rows : Nat) (hc : Countable p) {d : Nat}
    (hd : p.definitions.val.length ≤ d) : countOf p rows d = 0 := by
  rw [← partialCount_eq p rows (k := p.definitions.val.length) (by omega), partialCount_last]
  unfold baseCount
  have hr := hc.root
  rw [ite_eq_right (by omega), Nat.zero_add, rowsOf_zero rows hc hd, Nat.zero_add]
  apply applicationsOf_zero
  intro e he
  obtain ⟨node, application, hn, ht, hlt⟩ := hc.rootCallee e he
  exact ⟨node, application, hn, ht, by omega⟩

/-- The numbers of a list of them, each none when it is too large. -/
def InstanceCounts (p : Program) (all : List (Option Usize)) (count : Nat → Nat) : Prop :=
  all.length = p.definitions.val.length ∧
  ∀ (d : Nat) (a : Option Usize), all[d]? = some a → Saturates a (count d)

theorem with_instances_spec (p : Program) (all : alloc.vec.Vec (Option Usize)) (d : Usize)
    (more : Option Usize) {count : Nat → Nat} {m : Nat} (hd : d.val < p.definitions.val.length)
    (h : InstanceCounts p all.val count) (hm : Saturates more m) :
    planning.bound.with_instances all d more ⦃ r =>
      InstanceCounts p r.val fun i => count i + if d.val = i then m else 0 ⦄ := by
  unfold planning.bound.with_instances
  have hlen := h.1
  step as ⟨o, ho⟩
  have hos : Saturates o (count d.val) := h.2 d.val o (by
    rw [ho]; exact List.getElem?_eq_getElem _)
  step as ⟨sum, hsum⟩
  step as ⟨x, back, hx, hback⟩
  subst hback
  refine ⟨by simp [hlen], fun i a hi => ?_⟩
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at hi
  by_cases hdi : d.val = i
  · subst hdi
    simp only [ite_true, hlen, hd, Option.some.injEq] at hi
    subst hi
    simpa using hsum
  · simp only [hdi, ite_false] at hi
    simpa [hdi] using h.2 i a hi

theorem callee_spec (node : Node) {application : Application}
    (h : node.term = .Apply application) :
    planning.bound.callee node ⦃ d => d = application.definition ⦄ := by
  unfold planning.bound.callee
  rw [h]
  simp

theorem count_applications_spec (p : Program) (applications : Slice Usize) (frames : Option Usize)
    (all : alloc.vec.Vec (Option Usize)) {count : Nat → Nat} {m : Nat}
    (hcallee : ∀ e ∈ applications.val, ∃ node application,
      p.terms.val[e.val]? = some node ∧ node.term = .Apply application ∧
      application.definition.val < p.definitions.val.length)
    (h : InstanceCounts p all.val count) (hm : Saturates frames m) :
    planning.bound.count_applications p applications frames all ⦃ r =>
      InstanceCounts p r.val fun d => count d + m * applicationsOf p applications.val d ⦄ := by
  unfold planning.bound.count_applications planning.bound.count_applications_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Option Usize) × Usize) =>
      applications.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ applications.val.length ∧ InstanceCounts p q.1.val fun d =>
      count d + m * applicationsOf p (applications.val.take q.2.val) d)
  · rintro ⟨all, i⟩ ⟨hi, h⟩
    unfold planning.bound.count_applications_loop.body
    simp only at hi h ⊢
    split_ifs with hlt
    · have hi' : i.val < applications.val.length := by scalar_tac
      step as ⟨e, he⟩
      obtain ⟨node, application, hn, ht, hd⟩ := hcallee e (by rw [he]; exact List.getElem_mem hi')
      obtain ⟨hel, hnode⟩ := List.getElem?_eq_some_iff.mp hn
      step as ⟨node', hnode'⟩
      rw [hnode] at hnode'
      subst hnode'
      have hcs := callee_spec node' ht
      step with hcs as ⟨d, hd'⟩
      subst hd'
      have hw := with_instances_spec p all application.definition frames hd h hm
      step with hw as ⟨all', hall'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi'', List.take_succ_eq_append_getElem hi', ← he]
      refine ⟨hall'.1, fun j a hj => ?_⟩
      have := hall'.2 j a hj
      simp only [applicationsOf_append]
      have hone : applicationsOf p [e] j = if application.definition.val = j then 1 else 0 := by
        by_cases hj : application.definition.val = j <;>
          simp [applicationsOf, appliedBy, hn, ht, hj]
      rw [hone, Nat.mul_add, ← Nat.add_assoc]
      simpa using this
    · simp only [spec_ok]
      have : i.val = applications.val.length := by scalar_tac
      rw [this, List.take_length] at h
      exact h
  · refine ⟨by simp, ?_⟩
    simpa [applicationsOf] using h

theorem count_definition_spec (p : Program) (rows : Nat) (hc : Countable p)
    (all : alloc.vec.Vec (Option Usize)) (d : Usize) (hd : d.val < p.definitions.val.length)
    (h : InstanceCounts p all.val (partialCount p rows (d.val + 1))) :
    planning.bound.count_definition p all d ⦃ r => InstanceCounts p r.val (partialCount p rows d.val) ⦄ := by
  unfold planning.bound.count_definition
  have hlen := h.1
  step as ⟨frames, hframes⟩
  step as ⟨definition, hdefinition⟩
  have hf : Saturates frames (countOf p rows d.val) := by
    rw [← partialCount_eq p rows (Nat.le_refl (d.val + 1))]
    exact h.2 d.val frames (by rw [hframes]; exact List.getElem?_eq_getElem _)
  have hca := count_applications_spec p (alloc.vec.Vec.deref definition.applications) frames all
    (fun e he => by
      rw [deref_val] at he
      obtain ⟨node, application, hn, ht, hlt⟩ := hc.callee d.val definition
        (by rw [hdefinition]; exact List.getElem?_eq_getElem hd) e he
      exact ⟨node, application, hn, ht, by omega⟩) h hf
  refine spec_mono hca fun r hr => ⟨hr.1, fun i a hi => ?_⟩
  have := hr.2 i a hi
  rw [deref_val, hdefinition] at this
  rw [partialCount_step p rows hc ⟨d.val, hd⟩]
  exact this

theorem is_row_parameter_spec (parameters : Slice Parameter) (d x : Usize)
    (hx : x.val < parameters.val.length) :
    planning.bound.is_row_parameter parameters d x ⦃ b => b = true ↔
      rowDefinition parameters.val[x.val].declared = some d ⦄ := by
  unfold planning.bound.is_row_parameter
  step as ⟨q, hq⟩
  step as ⟨o, ho⟩
  rw [← hq, ← ho]
  unfold planning.bound.is_row_definition
  cases o <;> simp

theorem has_rows_in_spec (parameters : Slice Parameter) (d : Usize) :
    planning.bound.has_rows_in parameters d ⦃ b => b = true ↔
      ∃ x ∈ parameters.val, rowDefinition x.declared = some d ⦄ := by
  unfold planning.bound.has_rows_in
  refine spec_mono (any_loop_spec (Slice.len parameters) (planning.bound.is_row_parameter parameters d)
    (P := fun i => ∃ h : i < parameters.val.length,
      rowDefinition parameters.val[i].declared = some d) (fun i hi => ?_)) fun b hb => ?_
  · have hi' : i.val < parameters.val.length := by scalar_tac
    refine spec_mono (is_row_parameter_spec parameters d i hi') fun b hb => ?_
    rw [hb]
    exact ⟨fun h => ⟨hi', h⟩, fun ⟨_, h⟩ => h⟩
  · rw [hb, ← exists_getElem]
    constructor
    · rintro ⟨i, -, h, hp⟩; exact ⟨i, h, hp⟩
    · rintro ⟨i, h, hp⟩; exact ⟨i, by simpa using h, h, hp⟩

theorem has_rows_spec (p : Program) (d : Usize) :
    planning.bound.has_rows p d ⦃ b => b = true ↔ ∃ definition ∈ p.definitions.val,
      ∃ x ∈ definition.parameters.val, rowDefinition x.declared = some d ⦄ := by
  unfold planning.bound.has_rows
  refine spec_mono (any_loop_spec (alloc.vec.Vec.len p.definitions) (planning.bound.has_rows_of p d)
    (P := fun i => ∃ h : i < p.definitions.val.length,
      ∃ x ∈ p.definitions.val[i].parameters.val, rowDefinition x.declared = some d)
    (fun i hi => ?_)) fun b hb => ?_
  · have hi' : i.val < p.definitions.val.length := by scalar_tac
    unfold planning.bound.has_rows_of
    step as ⟨q, hq⟩
    refine spec_mono (has_rows_in_spec _ d) fun b hb => ?_
    rw [hb, deref_val, hq]
    exact ⟨fun h => ⟨hi', h⟩, fun ⟨_, h⟩ => h⟩
  · rw [hb, ← exists_getElem p.definitions.val
      (fun q => ∃ x ∈ q.parameters.val, rowDefinition x.declared = some d)]
    constructor
    · rintro ⟨i, -, h, hp⟩; exact ⟨i, h, hp⟩
    · rintro ⟨i, h, hp⟩; exact ⟨i, by simpa using h, h, hp⟩

theorem rows_of_spec (p : Program) (rows d : Usize) :
    planning.bound.rows_of p rows d ⦃ n => n.val = rowsOf p rows.val d.val ⦄ := by
  unfold planning.bound.rows_of rowsOf
  have h := has_rows_spec p d
  step with h as ⟨b, hb⟩
  have he : b = true ↔ ∃ definition ∈ p.definitions.val, ∃ x ∈ definition.parameters.val,
      (rowDefinition x.declared).map (·.val) = some d.val := by
    rw [hb]
    have hv : ∀ o : Option Usize, o.map (·.val) = some d.val ↔ o = some d := by
      intro o
      cases o with
      | none => simp
      | some a =>
        simp only [Option.map_some, Option.some.injEq]
        exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩
    simp only [hv]
  simp only [← he]
  split_ifs <;> simp

theorem count_rows_spec (p : Program) (rows : Usize) (all : alloc.vec.Vec (Option Usize))
    {count : Nat → Nat} (h : InstanceCounts p all.val count) :
    planning.bound.count_rows p rows all ⦃ r =>
      InstanceCounts p r.val fun d => count d + rowsOf p rows.val d ⦄ := by
  unfold planning.bound.count_rows planning.bound.count_rows_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Option Usize) × Usize) =>
      p.definitions.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ p.definitions.val.length ∧ InstanceCounts p q.1.val fun d =>
      count d + if d < q.2.val then rowsOf p rows.val d else 0)
  · rintro ⟨all, i⟩ ⟨hi, h⟩
    unfold planning.bound.count_rows_loop.body
    simp only at hi h ⊢
    split_ifs with hlt
    · have hi' : i.val < p.definitions.val.length := by scalar_tac
      have hr := rows_of_spec p rows i
      step with hr as ⟨n, hn⟩
      have hw := with_instances_spec p all i (some n) hi' h (m := n.val) (by simp [Saturates])
      step with hw as ⟨all', hall'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ⟨hall'.1, fun j a hj => ?_⟩, by scalar_tac⟩
      have := hall'.2 j a hj
      simp only [hi''] at this ⊢
      rcases Nat.lt_trichotomy j i.val with hlt | heq | hgt
      · rw [ite_eq_left hlt, ite_eq_right (by omega : ¬ i.val = j)] at this
        rw [ite_eq_left (by omega)]
        exact this
      · subst heq
        simpa [hn] using this
      · rw [ite_eq_right (by omega : ¬ j < i.val), ite_eq_right (by omega : ¬ i.val = j)] at this
        rw [ite_eq_right (by omega : ¬ j < i.val + 1)]
        exact this
    · simp only [spec_ok]
      refine ⟨h.1, fun j a hj => ?_⟩
      have := h.2 j a hj
      have hb := (List.getElem?_eq_some_iff.mp hj).1
      have hl := h.1
      have hji : j < i.val := by scalar_tac
      simpa [hji] using this
  · exact ⟨by simp, by simpa using h⟩

@[step]
theorem no_numbers_spec (count : Usize) :
    planning.passes.no_numbers count ⦃ v => v.val = List.replicate count.val (some 0#usize) ⦄ := by
  unfold planning.passes.no_numbers planning.passes.no_numbers_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Option Usize) × Usize) => count.val - q.2.val)
    (inv := fun q => q.2.val ≤ count.val ∧ q.1.val = List.replicate q.2.val (some 0#usize))
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold planning.passes.no_numbers_loop.body
    simp only at hi hv ⊢
    split_ifs with hc
    · have hl : v.length < Usize.max := by
        have : v.length = i.val := by simp [alloc.vec.Vec.length, hv]
        scalar_tac
      step as ⟨v', hv'⟩
      step as ⟨i', hi'⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv', hv, hi', List.replicate_succ']
    · simp only [spec_ok]
      rw [hv]
      congr 1
      scalar_tac
  · simp

@[step]
theorem count_instances_spec (p : Program) (rows : Usize) (hc : Countable p) :
    planning.bound.count_instances p rows ⦃ r => InstanceCounts p r.val (countOf p rows.val) ⦄ := by
  unfold planning.bound.count_instances planning.bound.count_instances_loop
  step as ⟨v, hv⟩
  have hv' : InstanceCounts p v.val fun _ => 0 := by
    refine ⟨by simp [hv], fun d a hd => ?_⟩
    rw [hv] at hd
    obtain rfl : some 0#usize = a := by
      have := List.getElem?_eq_some_iff.mp hd
      simpa using this.2
    simp [Saturates]
  have hw := with_instances_spec p v p.root (some 1#usize) (m := 1) hc.root hv'
    (by simp [Saturates])
  step with hw as ⟨root, hroot⟩
  have hr := count_rows_spec p rows root hroot
  step with hr as ⟨with_rows, hwith⟩
  have hca := count_applications_spec p (alloc.vec.Vec.deref p.applications) (some 1#usize)
    with_rows (m := 1) (fun e he => hc.rootCallee e (by simpa using he)) hwith
    (by simp [Saturates])
  step with hca as ⟨all, hall⟩
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Option Usize) × Usize) => q.2.val)
    (inv := fun q => q.2.val ≤ p.definitions.val.length ∧
      InstanceCounts p q.1.val (partialCount p rows.val q.2.val))
  · rintro ⟨all, d⟩ ⟨hd, h⟩
    unfold planning.bound.count_instances_loop.body
    simp only at hd h ⊢
    split_ifs with hlt
    · step as ⟨d', hd'⟩
      have hdef := count_definition_spec p rows.val hc all d' (by scalar_tac) (by
        have : d'.val + 1 = d.val := by scalar_tac
        rw [this]; exact h)
      step with hdef as ⟨all', hall'⟩
      exact ⟨by scalar_tac, hall', by scalar_tac⟩
    · simp only [spec_ok]
      have h0 : d.val = 0 := by scalar_tac
      refine ⟨h.1, fun i a hi => ?_⟩
      rw [← partialCount_eq p rows.val (Nat.zero_le (i + 1)), ← h0]
      exact h.2 i a hi
  · refine ⟨by simp, hall.1, fun i a hi => ?_⟩
    have := hall.2 i a hi
    simp only [alloc.vec.Vec.len_val, partialCount_last]
    simpa [baseCount] using this

/-! ## The number of frames of every scope (6.6) -/

/-- The number of frames of every scope, from the first to the last. -/
def frameCount (p : Program) (instances : Nat → Nat) (s : Nat) : Nat :=
  match p.scopes.val[s]? with
  | none => 0
  | some scope =>
    framesOf p instances (fun t => if _h : t < s then frameCount p instances t else 0) scope
termination_by s

/-- The frames of a scope are from those of the scopes before it. -/
theorem framesOf_congr {p : Program} (hb : Bodied p) (instances : Nat → Nat) {f g : Nat → Nat}
    {s : Nat} {scope : Scope} (hs : p.scopes.val[s]? = some scope) (h : ∀ t < s, f t = g t) :
    framesOf p instances f scope = framesOf p instances g scope := by
  cases scope with
  | Body e d =>
    obtain ⟨node, each, list, hn, ht, hlt, hl⟩ := hb s e d hs
    simp only [framesOf, hn, ht, hl, h _ hlt]
  | _ => rfl

theorem isFrames_frameCount {p : Program} (hb : Bodied p) (instances : Nat → Nat) :
    IsFrames p instances (frameCount p instances) := by
  intro s
  rw [frameCount]
  cases hs : p.scopes.val[s]? with
  | none => rfl
  | some scope =>
    refine framesOf_congr hb instances hs fun t ht => ?_
    simp [ht]

theorem frameCount_eq {p : Program} (hb : Bodied p) (instances : Nat → Nat) {s : Nat}
    {scope : Scope} (hs : p.scopes.val[s]? = some scope) :
    frameCount p instances s = framesOf p instances (frameCount p instances) scope := by
  have := isFrames_frameCount hb instances s
  rwa [hs] at this

/-- There is one number of frames of every scope. -/
theorem isFrames_unique {p : Program} (hb : Bodied p) {instances f g : Nat → Nat}
    (hf : IsFrames p instances f) (hg : IsFrames p instances g) : f = g := by
  funext s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rw [hf s, hg s]
    cases hs : p.scopes.val[s]? with
    | none => rfl
    | some scope => exact framesOf_congr hb instances hs ih

/-- There is one bound of a program whose premises hold. -/
theorem isBound_unique {p : Program} {limit m n : Nat} (hp : Premises p)
    (hm : IsBound p limit m) (hn : IsBound p limit n) : m = n := by
  obtain ⟨a, f, ha, hf, hm⟩ := hm
  obtain ⟨b, g, hb, hg, hn⟩ := hn
  obtain rfl := isCount_unique ha hb
  obtain rfl := isFrames_unique (bodied hp) hf hg
  rw [hm, hn]

theorem instances_of_spec (p : Program) (rows : Nat) (hc : Countable p)
    (instances : Slice (Option Usize)) (d : Usize) (h : InstanceCounts p instances.val (countOf p rows)) :
    planning.bound.instances_of instances d ⦃ r => Saturates r (countOf p rows d.val) ⦄ := by
  unfold planning.bound.instances_of
  dsimp only
  have hlen := h.1
  split_ifs with hd
  · step as ⟨r, hr⟩
    exact h.2 d.val r (by rw [hr]; exact List.getElem?_eq_getElem _)
  · rw [countOf_none p rows hc (by scalar_tac)]
    simp [Saturates]

theorem list_length_spec (p : Program) (node : Node) {each : Each} {list : Node}
    (ht : node.term = .Each each) (hl : p.terms.val[each.list.val]? = some list) :
    planning.bound.list_length p node ⦃ n => n.val = lengthOf list.ty ⦄ := by
  unfold planning.bound.list_length
  rw [ht]
  simp only
  obtain ⟨hlt, hlist⟩ := List.getElem?_eq_some_iff.mp hl
  step as ⟨n, hn⟩
  rw [hlist] at hn
  subst hn
  exact length_spec n.ty

theorem frames_of_spec (p : Program) (rows : Nat) (hc : Countable p)
    (instances frames : Slice (Option Usize)) (f : Nat → Nat) (s : Nat) (scope : Scope)
    (hs : p.scopes.val[s]? = some scope) (h : InstanceCounts p instances.val (countOf p rows))
    (hlen : frames.val.length = s)
    (hf : ∀ (t : Nat) (a : Option Usize), frames.val[t]? = some a → Saturates a (f t)) :
    planning.bound.frames_of p instances frames scope ⦃ r =>
      Saturates r (framesOf p (countOf p rows) f scope) ⦄ := by
  unfold planning.bound.frames_of
  cases scope with
  | Root => simp [Saturates, framesOf]
  | Definition d => exact instances_of_spec p rows hc instances d h
  | Provider d => exact instances_of_spec p rows hc instances d h
  | Predicate d x => exact instances_of_spec p rows hc instances d h
  | Body e d =>
    obtain ⟨node, each, list, hn, ht, hlt, hl⟩ := hc.bodies s e d hs
    simp only [framesOf, hn, ht, hl]
    unfold planning.bound.body_frames
    obtain ⟨hel, hnode⟩ := List.getElem?_eq_some_iff.mp hn
    step as ⟨n, hn'⟩
    rw [hnode] at hn'
    subst hn'
    have hi : planning.bound.instances_of frames n.scope ⦃ r => Saturates r (f n.scope.val) ⦄ := by
      unfold planning.bound.instances_of
      dsimp only
      split_ifs with hd
      · step as ⟨r, hr⟩
        exact hf n.scope.val r (by rw [hr]; exact List.getElem?_eq_getElem _)
      · scalar_tac
    step with hi as ⟨o, ho⟩
    have hll := list_length_spec p n ht hl
    step with hll as ⟨i, hi'⟩
    rw [← hi']
    exact times_spec o i ho

/-- The numbers of frames of scopes, each none when it is too large. -/
def FrameCounts (p : Program) (rows : Nat) (all : List (Option Usize)) : Prop :=
  ∀ (s : Nat) (a : Option Usize), all[s]? = some a →
    Saturates a (frameCount p (countOf p rows) s)

theorem count_frames_spec (p : Program) (rows : Nat) (hc : Countable p)
    (instances : Slice (Option Usize)) (h : InstanceCounts p instances.val (countOf p rows)) :
    planning.bound.count_frames p instances ⦃ r => r.val.length = p.scopes.val.length ∧
      FrameCounts p rows r.val ⦄ := by
  unfold planning.bound.count_frames planning.bound.count_frames_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (Option Usize) × Usize) =>
      p.scopes.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ p.scopes.val.length ∧ q.1.val.length = q.2.val ∧
      FrameCounts p rows q.1.val)
  · rintro ⟨all, s⟩ ⟨hs, hlen, hall⟩
    unfold planning.bound.count_frames_loop.body
    simp only at hs hlen hall ⊢
    split_ifs with hlt
    · have hs' : s.val < p.scopes.val.length := by scalar_tac
      have hscope := List.getElem?_eq_getElem hs'
      step as ⟨scope, hscope'⟩
      rw [← hscope'] at hscope
      have hf := frames_of_spec p rows hc instances (alloc.vec.Vec.deref all)
        (frameCount p (countOf p rows)) s.val scope hscope h (by rw [deref_val, hlen])
        (by rw [deref_val]; exact hall)
      step with hf as ⟨more, hmore⟩
      rw [← frameCount_eq hc.bodies (countOf p rows) hscope] at hmore
      unfold math.vectors.pushed
      have hl : all.length < Usize.max := by scalar_tac
      step as ⟨all', hall'⟩
      step as ⟨s', hs''⟩
      refine ⟨by scalar_tac, by simp [hall', hlen, hs''], fun t a ha => ?_, by scalar_tac⟩
      rw [hall'] at ha
      rcases Nat.lt_or_ge t s.val with hlt' | hge
      · rw [List.getElem?_append_left (by omega)] at ha
        exact hall t a ha
      · have hb := (List.getElem?_eq_some_iff.mp ha).1
        have : t = s.val := by simp [hlen] at hb; omega
        subst this
        rw [List.getElem?_append_right (by omega), hlen] at ha
        obtain rfl : more = a := by simpa using ha
        exact hmore
    · simp only [spec_ok]
      exact ⟨by scalar_tac, hall⟩
  · refine ⟨by simp, by simp, fun t a ha => ?_⟩
    simp at ha

end Lemma.Proofs
