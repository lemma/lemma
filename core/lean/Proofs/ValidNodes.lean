import Proofs.ValidNodesTrees

/-! Part 3 of `TreesValid`: what is known of a node of a program that is written of a typed tree.

`NodeAt` is all that the proofs of the premises of one node use: none of them looks at a tree. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

/-! ## Nodes -/

/-- The parts of a term, in the order of those of a tree. Literal arguments are none. -/
def operandsOf : Term → List Usize
  | .Project e _ _ => [e]
  | .Primitive _ es => es.val
  | .Junction _ es => es.val
  | .Choose d bs => d :: bs.val.flatMap fun b => [b.condition, b.body]
  | .Probe e => [e]
  | .List es => es.val
  | .Each each => each.list :: match each.operator with
    | .Sum (.Owned _ o) => [o]
    | _ => []
  | .End _ list => [list]
  | .Quantity q => q.owner.toList
  | .Magnitude m => [m.measure]
  | .Sized _ es (.Keep _) => es.val
  | .Sized _ es (.Fresh _ owner) => owner.toList ++ es.val
  | .Apply a => ((a.arguments.val.filter fun x => !x.literal).map (·.term)) ++
      a.providers.val.map (·.term)
  | _ => []

/-- A term is arranged: what `FormArranged` says of its form, and the definitions of a projection
ascend. -/
def TermArranged : Term → Prop
  | .Number r => Lowest r
  | .Ratio r => Lowest r
  | .Quantity q => Lowest q.number
  | .Date d => d.placed = false → Calendar.ValidOffset (Calendar.offset d.date)
  | .Time x => x.placed = false → Calendar.ValidOffset x.time.offset.val
  | .Apply a => Arranging.Ascending (a.arguments.val.map (·.parameter)) ∧
      Arranging.Ascending (a.providers.val.map (·.implicit))
  | .Project _ _ ds => Arranging.Ascending ds.val
  | _ => True

/-- A scope of the program is written for a scope: its definition, whether it is of a body, and the
types of its variables. -/
structure ScopeAs (p : Program) (s : Usize) (Γ : Meaning.Scope) : Prop where
  scope : ∃ scope, p.scopes.val[s.val]? = some scope ∧
    Γ.definition = (definitionOf scope).map (·.val) ∧
    (Γ.body = true ↔ ∃ e d, scope = .Body e d)
  inside : ∀ d, Γ.definition = some d → d < p.definitions.val.length
  binders : Γ.binders = (variablesOf p s).map fun v =>
    writtenType (WrittenTypes.countOf p Γ) v.declared

/-- No operand of a projection is the place of a parameter: a tree reads a parameter by `Read`. -/
def OwnApart (p : Program) : Prop := ∀ (c : Usize) m (b : Usize) label ds n x,
  p.terms.val[c.val]? = some m → m.term = .Project b label ds → p.terms.val[b.val]? = some n →
  n.term ≠ .Parameter x

/-- A node is written for what a rule asks, in a scope with so many parameters. -/
structure Shown (p : Program) (P : Meaning.Program) (count : Nat) (scope a : Usize) (h : Hyp) :
    Prop where
  node : ∃ n, p.terms.val[a.val]? = some n ∧ n.scope = scope ∧ (∀ x, n.term ≠ .Given x) ∧
    (∀ x, n.term ≠ .Parameter x) ∧ (writtenType count n.ty).Fits h.ty
  written : WrittenTerm p count a h.term
  formed : Meaning.WellFormed P h.scope h.ty

/-- What is known of a node: what it is written for, and the rule that types it, with the nodes of what
the rule asks. -/
structure NodeAt (p : Program) (P : Meaning.Program) (S : Meaning.Signature) (R : Meaning.Ranking)
    (e : Usize) (node : Node) (Γ : Meaning.Scope) (T : Meaning.Term) (parts : List Hyp)
    (body : Option Hyp) (literals : List LiteralUse) : Prop where
  written : WrittenProgram p P
  signature : WrittenSignature p S
  typed : Meaning.TypedWith P S (some R)
  arrangedTypes : ∀ d ∈ p.definitions.val, (∀ x ∈ d.parameters.val, TypeArranged x.declared) ∧
    ∀ o ∈ d.outlets.val, TypeArranged o.declared
  ownApart : OwnApart p
  found : p.terms.val[e.val]? = some node
  notGiven : ∀ x, node.term ≠ .Given x
  notOwn : ∀ x, node.term ≠ .Parameter x
  scope : ScopeAs p node.scope Γ
  term : WrittenTerm p (WrittenTypes.countOf p Γ) e T
  rule : Rule P S Γ T parts body literals (writtenType (WrittenTypes.countOf p Γ) node.ty)
  formed : Meaning.WellFormed P Γ (writtenType (WrittenTypes.countOf p Γ) node.ty)
  arranged : TypeArranged node.ty
  termArranged : TermArranged node.term
  operands : List.Forall₂ (Shown p P (WrittenTypes.countOf p Γ) node.scope) (operandsOf node.term) parts
  /-- The definitions of a projection are those that its operand is asked to be of. -/
  project : ∀ a label ds, node.term = .Project a label ds → ∀ h ∈ parts,
    h.ty = .item (.inst (numbersOf ds.val)) ∨ ∃ d, ds.val = [d] ∧ h.ty = .item (.row d.val)
  /-- The body of a list operator, in a scope of its own. -/
  body : ∀ a, node.term = .Each a → ∃ h, body = some h ∧
    Shown p P (WrittenTypes.countOf p Γ) a.scope a.body h ∧ ScopeAs p a.scope h.scope ∧
    (∃ d, Γ.definition = some d.val ∧ p.scopes.val[a.scope.val]? = some (.Body e d)) ∧
    node.scope.val < a.scope.val
  /-- The term of the element of a `find`. -/
  element : ∀ a y, node.term = .Each a → a.operator = .Find y → ∃ n, p.terms.val[y.val]? = some n ∧
    n.scope = a.scope ∧ n.ty = node.ty ∧ ∃ k, n.term = .Binder k ∧
      k.val = (variablesOf p node.scope).length
  /-- A literal argument is a term of the definition that is applied. -/
  literal : ∀ a, node.term = .Apply a → ∀ b ∈ a.arguments.val, b.literal = true →
    ∃ u ∈ literals, u.parameter = b.parameter.val ∧ ∃ callee,
      p.definitions.val[a.definition.val]? = some callee ∧
      Shown p P callee.parameters.val.length callee.scope b.term u.hyp
  /-- An application is listed by its name, and is one of the program. -/
  listed : ∀ a, node.term = .Apply a → match Γ.definition with
    | none => p.applications.val[a.name.val]? = some e
    | some d => ∃ y, p.definitions.val[d]? = some y ∧ y.applications.val[a.name.val]? = some e
  applies : ∀ f n arguments providers, T = .apply f n arguments providers →
    Meaning.Applies P Γ.definition f n arguments providers

/-! ## Of a tree -/

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-- What is known of a program that is written of a typed tree. -/
structure Setting (t : ir.tree.Program) (p : Program) (P : Meaning.Program) (S : Meaning.Signature)
    (R : Meaning.Ranking) (A : Spot → SpotInfo) (N : Places) : Prop where
  program : TreeProgram t P
  signature : TreeSignature t S
  typed : Meaning.TypedWith P S (some R)
  arranged : Arranged t
  tree : TypedTree t P S R A
  number : ir.numbering.number t = ok (some p)
  counted : Counted p
  numbered : NumberedAs t p N

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidNodes

open Specification Arranging ir.program Valid

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-! ## Forms that are written -/

theorem put_operands {bodies : Nat → Option ir.numbering.Placed} {literal : Nat → Nat → Option Usize}
    {found : Usize} {f : ir.tree.Form} {ps : List Usize} {term : Term}
    (h : Put bodies literal found f ps term) : operandsOf term = ps := by
  cases h with
  | each _ ho => cases ho <;> rfl
  | apply _ _ h3 _ h5 => simp only [operandsOf, (put_places h3).1, h5]
  | _ => rfl

theorem put_tree {bodies : Nat → Option ir.numbering.Placed} {literal : Nat → Nat → Option Usize}
    {found : Usize} {f : ir.tree.Form} {ps : List Usize} {term : Term}
    (h : Put bodies literal found f ps term) :
    (∀ x, term ≠ .Parameter x) ∧ ∀ x, term ≠ .Given x := by
  cases h <;> exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem put_arranged {bodies : Nat → Option ir.numbering.Placed} {literal : Nat → Nat → Option Usize}
    {found : Usize} {f : ir.tree.Form} {ps : List Usize} {term : Term}
    (h : Put bodies literal found f ps term) (hf : FormArranged f)
    (hp : ∀ label ds, f = .Project label ds → Arranging.Ascending ds.val) : TermArranged term := by
  cases h with
  | number => exact hf
  | ratio => exact hf
  | date => exact hf
  | time => exact hf
  | quantity => exact hf
  | owned => exact hf
  | project hd =>
    simp only [TermArranged, hd]
    exact hp _ _ rfl
  | apply _ _ h3 h4 =>
    refine ⟨?_, ?_⟩
    · rw [(put_places h3).2]
      exact hf.1
    · rw [h4]
      exact hf.2
  | _ => exact trivial

/-- The body of a list operator that is written. -/
theorem put_each {bodies : Nat → Option ir.numbering.Placed} {literal : Nat → Nat → Option Usize}
    {found : Usize} {f : ir.tree.Form} {ps : List Usize} {a : Each}
    (h : Put bodies literal found f ps (.Each a)) : ∃ b pl, Specification.bodyOf f = some b ∧
      bodies b = some pl ∧ a.body = pl.place ∧ a.scope = pl.scope ∧
      ∀ y, a.operator = .Find y → findBody f = some b ∧ y = found := by
  cases h with
  | each hb ho =>
    refine ⟨_, _, rfl, hb, rfl, rfl, fun y hy => ?_⟩
    cases ho with
    | find => cases hy; exact ⟨rfl, rfl⟩
    | _ => cases hy
  | sum _ hb => exact ⟨_, _, rfl, hb, rfl, rfl, fun y hy => by cases hy⟩
  | sumOwned _ hb => exact ⟨_, _, rfl, hb, rfl, rfl, fun y hy => by cases hy⟩

theorem put_body {bodies : Nat → Option ir.numbering.Placed} {literal : Nat → Nat → Option Usize}
    {found : Usize} {f : ir.tree.Form} {ps : List Usize} {term : Term}
    (h : Put bodies literal found f ps term) {b : Nat} (hb : Specification.bodyOf f = some b) :
    ∃ a, term = .Each a ∧ (findBody f = some b → a.operator = .Find found) := by
  cases h with
  | each _ ho =>
    refine ⟨_, rfl, fun hf => ?_⟩
    cases ho with
    | find => rfl
    | _ => cases hf
  | sum => exact ⟨_, rfl, fun hf => by cases hf⟩
  | sumOwned => exact ⟨_, rfl, fun hf => by cases hf⟩
  | _ => cases hb

theorem put_project {bodies : Nat → Option ir.numbering.Placed} {literal : Nat → Nat → Option Usize}
    {found : Usize} {f : ir.tree.Form} {ps : List Usize} {a label : Usize}
    {ds : alloc.vec.Vec Usize} (h : Put bodies literal found f ps (.Project a label ds)) :
    ps = [a] ∧ ∃ ds', f = .Project label ds' ∧ ds.val = ds'.val := by
  cases h with
  | project hd => exact ⟨rfl, _, rfl, hd⟩

theorem put_apply {bodies : Nat → Option ir.numbering.Placed} {literal : Nat → Nat → Option Usize}
    {found : Usize} {f : ir.tree.Form} {ps : List Usize} {y : Application}
    (h : Put bodies literal found f ps (.Apply y)) : ∃ a, f = .Apply a ∧ y.definition = a.definition ∧
      y.name = a.name ∧ ∃ ps', PutArguments (literal a.definition.val) a.arguments.val ps'
        y.arguments.val := by
  cases h with
  | apply h1 h2 h3 => exact ⟨_, rfl, h1, h2, _, h3⟩

theorem find_body {f : ir.tree.Form} {b : Nat} (h : findBody f = some b) :
    Specification.bodyOf f = some b := by
  unfold findBody at h
  split at h
  · exact h
  · cases h

/-! ## Places -/

theorem body_place {d : Option Nat} {b : Nat} {pl : ir.numbering.Placed}
    (h : N.body t d b = some pl) : ∃ f us, d = some f ∧ (Spot.body f b).terms t = some us ∧
      pl = ⟨N.term (.body f b) (us.length - 1), N.scope (.body f b), N.element (.body f b)⟩ := by
  unfold Places.body at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, rfl, e, he, h⟩ := h
  obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain rfl := Option.some.inj h
  exact ⟨f, us, rfl, hus, by simp [Places.root, hus]⟩

theorem literal_place {f k : Nat} {e : Usize} (h : N.literal t f k = some e) :
    ∃ us, (Spot.literal f k).terms t = some us ∧ e = N.term (.literal f k) (us.length - 1) := by
  obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨us, hus, by simp [Places.root, hus]⟩

theorem root_place {s : Spot} {ts : List ir.tree.Term} (hs : s.terms t = some ts) :
    N.root t s = N.term s (ts.length - 1) := by
  simp [Places.root, hs]

/-! ## Of a tree that is written down -/

theorem spot_typed (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) : SpotTyped P S (s.site t) ts (A s) := h.tree.typed s ts hs

theorem info_of (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} (hx : ts[i]? = some x) :
    ∃ info, (A s).infos[i]? = some info := some_at (spot_typed h hs).length.symm hx

theorem term_of (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {info : Info} (hi : (A s).infos[i]? = some info) :
    ∃ x, ts[i]? = some x := some_at (spot_typed h hs).length hi

theorem definition_from (h : Valid.Setting t p P S R A N) {f : Nat} {z : ir.tree.Definition}
    (hz : t.definitions.val[f]? = some z) : ∃ F : Usize, ∃ y, F.val = f ∧
      p.definitions.val[F.val]? = some y ∧ ∃ literals first last before after, DefinitionAt t
        ⟨p.terms.val, p.scopes.val, p.«variables».val, literals⟩ N F z y first last before after := by
  obtain ⟨hl, hd⟩ := h.numbered.definitions
  obtain ⟨F, rfl⟩ := usize_of _ (List.getElem?_eq_some_iff.mp hz).1
  obtain ⟨y, hy⟩ := some_at hl.symm hz
  exact ⟨F, y, rfl, hy, hd F z y hz hy⟩

theorem definition_to (h : Valid.Setting t p P S R A N) {F : Usize} {y : Definition}
    (hy : p.definitions.val[F.val]? = some y) : ∃ z, t.definitions.val[F.val]? = some z ∧
      ∃ literals first last before after, DefinitionAt t
        ⟨p.terms.val, p.scopes.val, p.«variables».val, literals⟩ N F z y first last before after := by
  obtain ⟨hl, hd⟩ := h.numbered.definitions
  obtain ⟨z, hz⟩ := some_at hl hy
  exact ⟨z, hz, hd F z y hz hy⟩

theorem count_definition {Γ : Meaning.Scope} {F : Usize} {y : Definition}
    (hy : p.definitions.val[F.val]? = some y) (hd : Γ.definition = some F.val) :
    WrittenTypes.countOf p Γ = y.parameters.val.length := by
  simp only [WrittenTypes.countOf, hd, Option.bind_some, hy]

theorem count_root {Γ : Meaning.Scope} (hd : Γ.definition = none) : WrittenTypes.countOf p Γ = 0 := by
  simp only [WrittenTypes.countOf, hd, Option.bind_none]

theorem variables_eq {p : Program} {s : Usize} {vs : alloc.vec.Vec Variable} {l : List Variable}
    (h : p.«variables».val[s.val]? = some vs) (hl : vs.val = l) : variablesOf p s = l := by
  simp only [variablesOf, h, hl]

theorem scope_root (h : Valid.Setting t p P S R A N) {Γ : Meaning.Scope} (hd : Γ.definition = none)
    (hb : Γ.body = false) (hv : Γ.binders = []) : ScopeAs p 0#usize Γ := by
  obtain ⟨h1, vs, h2, h3⟩ := h.numbered.top
  refine ⟨⟨.Root, h1, by simp [hd, definitionOf], ?_⟩, fun d hd' => ?_, ?_⟩
  · rw [hb]
    exact ⟨(fun h => by cases h), (fun ⟨_, _, h⟩ => by cases h)⟩
  · rw [hd] at hd'
    cases hd'
  · rw [variables_eq h2 h3, hv, List.map_nil]

theorem scope_definition (h : Valid.Setting t p P S R A N) {Γ : Meaning.Scope} {F : Usize} {y : Definition}
    (hy : p.definitions.val[F.val]? = some y) (hd : Γ.definition = some F.val)
    (hb : Γ.body = false) (hv : Γ.binders = []) :
    ScopeAs p y.scope Γ ∧ ScopeAs p y.provider_scope Γ := by
  obtain ⟨z, hz, literals, first, last, before, after, hat⟩ := definition_to h hy
  have hin : ∀ d, Γ.definition = some d → d < p.definitions.val.length := by
    intro d hd'
    rw [hd] at hd'
    obtain rfl := Option.some.inj hd'
    exact (List.getElem?_eq_some_iff.mp hy).1
  refine ⟨⟨⟨_, hat.scope, by simp [hd, definitionOf], ?_⟩, hin, ?_⟩,
    ⟨⟨_, hat.providerScope, by simp [hd, definitionOf], ?_⟩, hin, ?_⟩⟩
  · rw [hb]
    exact ⟨(fun h => by cases h), (fun ⟨_, _, h⟩ => by cases h)⟩
  · obtain ⟨vs, h2, h3⟩ := hat.binders
    rw [variables_eq h2 h3, hv, List.map_nil]
  · rw [hb]
    exact ⟨(fun h => by cases h), (fun ⟨_, _, h⟩ => by cases h)⟩
  · obtain ⟨vs, h2, h3⟩ := hat.providerBinders
    rw [variables_eq h2 h3, hv, List.map_nil]

/-- The scope of the predicates of a parameter. -/
theorem scope_predicate (h : Valid.Setting t p P S R A N) {Γ : Meaning.Scope} {F x : Usize} {y : Definition}
    {b : Parameter} (hy : p.definitions.val[F.val]? = some y)
    (hx : y.parameters.val[x.val]? = some b) (hd : Γ.definition = some F.val)
    (hb : Γ.body = false) (hv : Γ.binders = [writtenType y.parameters.val.length b.declared]) :
    ScopeAs p b.scope Γ := by
  obtain ⟨z, hz, literals, first, last, before, after, hat⟩ := definition_to h hy
  obtain ⟨a, ha⟩ := some_at hat.parameters.1 hx
  have hpar := hat.parameters.2 x.val a b ha hx
  refine ⟨?_, fun d hd' => ?_, ?_⟩
  · obtain ⟨k, -, hk⟩ := hpar.scope
    refine ⟨_, hk, by simp [hd, definitionOf], ?_⟩
    rw [hb]
    exact ⟨(fun h => by cases h), (fun ⟨_, _, h⟩ => by cases h)⟩
  · rw [hd] at hd'
    obtain rfl := Option.some.inj hd'
    exact (List.getElem?_eq_some_iff.mp hy).1
  · obtain ⟨vs, h2, h3⟩ := hpar.binders
    rw [variables_eq h2 h3, hv, count_definition hy hd]
    simp [hpar.declared]

/-- A part of a list operator that is in a tree. -/
theorem body_spot {s : Spot} {f b : Nat} {us : List ir.tree.Term}
    (hf : s.definition = some f) (hs : (Spot.body f b).terms t = some us) :
    (Spot.body f b).site t = s.site t := by
  obtain ⟨z, hz⟩ := spot_definition hs rfl
  rw [site_of rfl hz, site_of hf hz]

theorem body_variables (h : Valid.Setting t p P S R A N) {f b : Nat} {us : List ir.tree.Term}
    (hs : (Spot.body f b).terms t = some us) :
    variablesOf p (N.scope (.body f b)) = ((Spot.body f b).binderTypes t).map (⟨·⟩) ∧
    (N.element (.body f b)).val = ((Spot.body f b).binderTypes t).length - 1 := by
  obtain ⟨z, hz⟩ := spot_definition hs rfl
  obtain ⟨F, y, rfl, hy, literals, first, last, before, after, hat⟩ := definition_from h hz
  rw [body_terms hz] at hs
  obtain ⟨body, hb, -⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨vs, h1, h2, h3⟩ := hat.bodyBinders b body hb
  have : (Spot.body F.val b).binderTypes t = body.variables.val := by
    simp [Spot.binderTypes, hz, hb]
  rw [this]
  exact ⟨variables_eq h1 h2, h3⟩

theorem body_scope (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term} {i f b : Nat}
    {x : ir.tree.Term} (hf : s.definition = some f) (hs : s.terms t = some ts)
    (hx : ts[i]? = some x) (hb : Specification.bodyOf x.form = some b) : ∃ F : Usize, F.val = f ∧
      p.scopes.val[(N.scope (.body f b)).val]? = some (.Body (N.term s i) F) ∧
      (N.scope s).val < (N.scope (.body f b)).val := by
  obtain ⟨z, hz⟩ := spot_definition hs hf
  obtain ⟨F, y, rfl, hy, literals, first, last, before, after, hat⟩ := definition_from h hz
  exact ⟨F, rfl, hat.bodies s ts i x b hf hs hx hb⟩

end Lemma.Proofs.ValidNodes

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program ValidNodes

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-- What numbering writes is written for the program of the tree. -/
theorem Setting.written (h : Setting t p P S R A N) : WrittenProgram p P :=
  number_writes t p P h.number h.program h.counted.terms

/-- The declared types are the same, and the signature is as they are written. -/
theorem Setting.writtenSignature (h : Setting t p P S R A N) : WrittenSignature p S := by
  refine ⟨fun F family hF => ?_, fun f x y b hy hb => ?_, fun f r y o hy ho => ?_, fun g i hi => ?_,
    fun g i hi => ?_⟩
  · obtain ⟨hl, hall⟩ := h.numbered.families
    obtain ⟨z, hz⟩ := some_at hl hF
    rw [(hall F z family hz hF).1]
    exact h.signature.kind F z hz
  · obtain ⟨F, rfl⟩ := usize_of _ (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨z, hz, literals, first, last, before, after, hat⟩ := definition_to h hy
    obtain ⟨a, ha⟩ := some_at hat.parameters.1 hb
    rw [(hat.parameters.2 x a b ha hb).declared, hat.parameters.1]
    exact h.signature.parameter _ x z a hz ha
  · obtain ⟨F, rfl⟩ := usize_of _ (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨z, hz, literals, first, last, before, after, hat⟩ := definition_to h hy
    obtain ⟨a, ha⟩ := some_at hat.outlets.1 ho
    rw [(hat.outlets.2 r a o ha ho).2.1, hat.parameters.1]
    exact h.signature.result _ r z a hz ha
  · obtain ⟨hl, hall⟩ := h.numbered.implicits
    obtain ⟨z, hz⟩ := some_at hl hi
    rw [(hall g z i hz hi).1]
    exact h.signature.implicit g z hz
  · obtain ⟨hl, hall⟩ := h.numbered.implicits
    obtain ⟨z, hz⟩ := some_at hl hi
    rw [(hall g z i hz hi).2.1]
    exact h.signature.fixed g z hz

/-- The scope of a spot is written for what is known of it: by the kinds of the scopes and by their
variables, which have the types that are written for those of the scope. The scope of a spot of a
definition has the number of its parameters. -/
theorem Setting.scopeAs (h : Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) : ScopeAs p (N.scope s) (A s).scope ∧
      WrittenTypes.countOf p (A s).scope = (s.site t).count := by
  have hΓ := h.tree.scope s ts hs
  cases hf : s.definition with
  | none =>
    have hd := hΓ.definition.trans hf
    obtain ⟨g, rfl⟩ : ∃ g, s = .root g := by
      cases s <;> first | exact ⟨_, rfl⟩ | cases hf
    refine ⟨?_, by rw [count_root hd, site_root hf]⟩
    rw [h.numbered.rootScopes]
    exact scope_root h hd (by rw [hΓ.body]; rfl) (by rw [hΓ.binders]; rfl)
  | some f =>
    obtain ⟨z, hz⟩ := spot_definition hs hf
    obtain ⟨F, y, rfl, hy, literals, first, last, before, after, hat⟩ := definition_from h hz
    have hd := hΓ.definition.trans hf
    have hcount : WrittenTypes.countOf p (A s).scope = (s.site t).count := by
      rw [count_definition hy hd, site_of hf hz, hat.parameters.1]
      rfl
    refine ⟨?_, hcount⟩
    by_cases hb : s.isBody = true
    · obtain ⟨f', b, rfl⟩ : ∃ f' b, s = .body f' b := by
        cases s <;> first | exact ⟨_, _, rfl⟩ | cases hb
      obtain rfl := Option.some.inj hf
      obtain ⟨s', ts', i, x, hf', hs', hx, hbx, -⟩ := operator_of h.program hs
      obtain ⟨F', hF, hsc, -⟩ := body_scope h hf' hs' hx hbx
      refine ⟨⟨_, hsc, by simp [hd, definitionOf, hF], ?_⟩, fun d hd' => ?_, ?_⟩
      · rw [hΓ.body]
        exact ⟨fun _ => ⟨_, _, rfl⟩, fun _ => rfl⟩
      · rw [hd] at hd'
        obtain rfl := Option.some.inj hd'
        exact (List.getElem?_eq_some_iff.mp hy).1
      · rw [hΓ.binders, (body_variables h hs).1, hcount, List.map_map]
        rfl
    · have hb : s.isBody = false := by simpa using hb
      by_cases hp : ∃ f' x c, s = .predicate f' x c
      · obtain ⟨f', x, c, rfl⟩ := hp
        obtain rfl := Option.some.inj hf
        have hs' := hs
        simp only [Spot.terms, Spot.parameterAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
        obtain ⟨q, ⟨z', hz', hq⟩, -⟩ := hs
        rw [hz] at hz'
        obtain rfl := Option.some.inj hz'
        obtain ⟨X, rfl⟩ := usize_of _ (List.getElem?_eq_some_iff.mp hq).1
        obtain ⟨b, hbb⟩ := some_at hat.parameters.1.symm hq
        have hpar := hat.parameters.2 X.val q b hq hbb
        rw [hpar.predicateScopes c]
        refine scope_predicate h hy hbb hd (by rw [hΓ.body]; rfl) ?_
        rw [hΓ.binders, site_of rfl hz, hpar.declared, hat.parameters.1]
        simp [Spot.binderTypes, Spot.parameterAt, hz, hq, siteOf]
      · have hv : (A s).scope.binders = [] := by
          rw [hΓ.binders]
          cases s <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ hp | cases hb
        have hsc := scope_definition h hy hd (by rw [hΓ.body, hb]) hv
        rw [hat.scopes s hf hb fun x c hc => hp ⟨_, x, c, hc⟩]
        split
        · exact hsc.2
        · exact hsc.1

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidNodes

open Specification Arranging ir.program Valid

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-! ## The order of spots -/

/-- A body is after the bodies before it, and the other spots of a definition are after its bodies. The
definitions are in order. -/
def order (t : ir.tree.Program) : Spot → ℕ ×ₗ ℕ
  | .body f b => toLex (2 * f, b)
  | .root _ => toLex (2 * t.definitions.val.length, 0)
  | s => toLex (2 * s.definition.getD 0 + 1, 0)

theorem order_body (hP : TreeProgram t P) {s : Spot} {ts : List ir.tree.Term} {f b : Nat}
    {x : ir.tree.Term} (hf : s.definition = some f) (hs : s.terms t = some ts) (hx : x ∈ ts)
    (hb : Specification.bodyOf x.form = some b) : order t (.body f b) < order t s := by
  have hr := TreesAccepted.trees_refer (spot_trees hP hs) x hx
  have hlt := TreesAccepted.refers_body hr hb
  cases s <;> simp only [Spot.definition, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
    simp only [order, Prod.Lex.toLex_lt_toLex, Spot.definition, Option.getD_some]
  · exact .inr ⟨trivial, hlt⟩
  all_goals exact .inl (by omega)

theorem order_literal (hP : TreeProgram t P) {s : Spot} {ts : List ir.tree.Term}
    {x : ir.tree.Term} (hs : s.terms t = some ts) (hx : x ∈ ts) {a : ir.tree.Application}
    (ha : x.form = .Apply a) {y : ir.tree.Argument} (hy : y ∈ a.arguments.val) {k : Usize}
    (hk : y.literal = some k) : order t (.literal a.definition.val k.val) < order t s := by
  have hr := TreesAccepted.trees_refer (spot_trees hP hs) x hx
  rw [ha] at hr
  have hlt := (hr y hy k hk).1
  cases hf : s.definition with
  | none =>
    rw [site_root hf] at hlt
    simp only at hlt
    cases s <;> simp only [Spot.definition, reduceCtorEq] at hf
    simp only [order, Prod.Lex.toLex_lt_toLex, Spot.definition, Option.getD_some]
    exact .inl (by omega)
  | some f =>
    obtain ⟨z, hz⟩ := spot_definition hs hf
    rw [site_of hf hz] at hlt
    simp only [siteOf] at hlt
    cases s <;> simp only [Spot.definition, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
      simp only [order, Prod.Lex.toLex_lt_toLex, Spot.definition, Option.getD_some] <;>
      exact .inl (by omega)

/-! ## Terms -/

theorem tree_at (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} (hx : ts[i]? = some x) :
    ∃ term, p.terms.val[(N.term s i).val]? = some ⟨N.scope s, x.ty, term⟩ ∧
      Put (N.body t s.definition) (N.literal t) (N.found s i) x.form ((partsOf ts i).map (N.term s))
        term := (h.numbered.trees s ts hs).node i x hx

/-- The last term of a spot, with what is known of it. -/
theorem last_of (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {x : ir.tree.Term} {info : Info} (hx : ts.getLast? = some x)
    (hi : (A s).infos.getLast? = some info) : ts[ts.length - 1]? = some x ∧
      (A s).infos[ts.length - 1]? = some info := by
  refine ⟨last_at hx, ?_⟩
  rw [← (spot_typed h hs).length]
  exact last_at hi

/-- The body of a list operator of a spot. -/
theorem body_known (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i f b : Nat} {x : ir.tree.Term} {info : Info} (hx : ts[i]? = some x)
    (hi : (A s).infos[i]? = some info) (hf : s.definition = some f)
    (hb : Specification.bodyOf x.form = some b) {us : List ir.tree.Term}
    (hus : (Spot.body f b).terms t = some us) : ∃ hyp u l, info.body = some hyp ∧
      us[us.length - 1]? = some u ∧ (A (.body f b)).infos[us.length - 1]? = some l ∧
      AsAsked (s.site t).count (A (.body f b)).scope (l, u.ty) hyp ∧
      hyp.scope = (A (.body f b)).scope.at info.level := by
  obtain ⟨hyp, h1, ⟨u, l, hu, hl, has⟩, h2⟩ := (h.tree.body s ts i x info f b us hs hx hi hf hb hus).asked
  obtain ⟨hu, hl⟩ := last_of h hus hu hl
  exact ⟨hyp, u, l, h1, hu, hl, has, h2⟩

/-- A literal argument of an application of a spot. -/
theorem literal_known (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {info : Info} (hx : ts[i]? = some x)
    (hi : (A s).infos[i]? = some info) {a : ir.tree.Application} (ha : x.form = .Apply a)
    {y : ir.tree.Argument} (hy : y ∈ a.arguments.val) {k : Usize} (hk : y.literal = some k) :
    ∃ u ∈ info.literals, u.parameter = y.parameter.val ∧
      ∃ us z l, (Spot.literal a.definition.val k.val).terms t = some us ∧
        us[us.length - 1]? = some z ∧
        (A (.literal a.definition.val k.val)).infos[us.length - 1]? = some l ∧
        l.term = u.hyp.term ∧ l.level.rank ≤ u.level.rank ∧
        (writtenType ((Spot.literal a.definition.val k.val).site t).count z.ty).Fits u.hyp.ty := by
  obtain ⟨u, hu, hp, us, z, l, h1, h2, h3, h4⟩ := h.tree.literal s ts i x info hs hx hi a ha y hy k hk
  obtain ⟨h2, h3⟩ := last_of h h1 h2 h3
  exact ⟨u, hu, hp, us, z, l, h1, h2, h3, h4⟩

theorem node_of (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {info : Info} (hx : ts[i]? = some x)
    (hi : (A s).infos[i]? = some info) : NodeTyped P S (s.site t) (A s).scope (A s).heights x info
      (partInfos ts (A s).infos i) := (spot_typed h hs).node i x info hx hi

theorem unique_argument {args : List (Nat × Bool × Meaning.Term)} (hn : (args.map (·.1)).Nodup)
    {c d : Nat × Bool × Meaning.Term} (hc : c ∈ args) (hd : d ∈ args) (he : c.1 = d.1) : c = d :=
  List.inj_on_of_nodup_map hn hc hd he

theorem written_all (h : Valid.Setting t p P S R A N) : ∀ (o : ℕ ×ₗ ℕ) (s : Spot), order t s = o →
    ∀ ts, s.terms t = some ts → ∀ (i : Nat) (info : Info), (A s).infos[i]? = some info →
      WrittenTerm p (s.site t).count (N.term s i) info.term := by
  intro o
  induction o using WellFoundedLT.induction with
  | _ o ih =>
  intro s ho ts hs i
  subst ho
  induction i using Nat.strong_induction_on with
  | _ i ihi =>
  intro info hi
  obtain ⟨x, hx⟩ := term_of h hs hi
  have hlt := (List.getElem?_eq_some_iff.mp hx).1
  have hnode := node_of h hs hx hi
  obtain ⟨term, hn, hput⟩ := tree_at h hs hx
  refine put_written hput hnode.composes hn rfl ?_ ?_ ?_
  · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
    refine forall_of (part_infos (spot_typed h hs).length hlt).length_eq fun k j c hj hc => ?_
    obtain ⟨y, -, hy, -⟩ := forall_at (part_infos (spot_typed h hs).length hlt) hj hc
    exact ihi j (parts_before (List.mem_of_getElem? hj)) c.1 hy
  · intro b pl T' hb hpl hT
    obtain ⟨f, us, hf, hus, rfl⟩ := body_place hpl
    obtain ⟨hyp, u, l, h1, hu, hl, has, -⟩ := body_known h hs hx hi hf hb hus
    have hr := hnode.rule
    rw [h1] at hr
    rw [body_term hr] at hT
    obtain rfl := Option.some.inj hT
    rw [has.term, ← body_spot hf hus]
    exact ih _ (order_body h.program hf hs (List.mem_of_getElem? hx) hb) _ rfl us hus _ _ hl
  · intro a n args providers ha hT k y c j z hy hj hc hyc hz definition hd
    obtain ⟨us, hus, rfl⟩ := literal_place hz
    have hmem := List.mem_of_getElem? hy
    obtain ⟨v, hv, hvp, us', w, l, hus', hw, hl, hlt, -⟩ := literal_known h hs hx hi ha hmem hj
    rw [hus] at hus'
    obtain rfl := Option.some.inj hus'
    have hr := hnode.rule
    rw [hT] at hr
    obtain ⟨ls, D, rfl', hnd, -⟩ := rule_literals hr
    rw [rfl'] at hv
    have hu := (use_of hv).1
    have he : c = (v.parameter, true, v.hyp.term) := unique_argument hnd (List.mem_of_getElem? hc) hu
      (by rw [hvp, hyc])
    rw [he, ← hlt]
    have hw := ih _ (order_literal h.program hs (List.mem_of_getElem? hx) ha hmem hj) _ rfl us hus _ _ hl
    obtain ⟨z', hz', literals, first, last, before, after, hat⟩ := definition_to h hd
    rw [site_of rfl hz'] at hw
    rw [hat.parameters.1]
    exact hw

/-! ## Applications -/

/-- A term of a spot that is no body and no literal argument is a term of its definition, or is a path. -/
theorem demand_native {s : Spot} {hyp : Hyp} (hd : Demand t P S R s hyp) :
    hyp.term ∈ P.terms s.definition ∨ Simple hyp.term := by
  cases hd with
  | @default f x D q e L hD hq he =>
    refine .inl (List.mem_append_left _ ?_)
    simp only [hD, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, List.mem_flatMap]
    exact .inl (.inl ⟨q, List.mem_of_getElem? hq, by simp [he]⟩)
  | owner _ _ _ _ _ hπ => exact .inr (path_simple _ _ hπ)
  | @predicate f x c D q r hD hq hr =>
    refine .inl (List.mem_append_left _ ?_)
    simp only [hD, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, List.mem_flatMap]
    exact .inl (.inl ⟨q, List.mem_of_getElem? hq, .inr (List.mem_map_of_mem (List.mem_of_getElem? hr))⟩)
  | @result f r D q hD hq =>
    refine .inl (List.mem_append_left _ ?_)
    simp only [hD, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append]
    exact .inl (.inr (List.mem_map_of_mem (List.mem_of_getElem? hq)))
  | @provider f i D g e L hD hq =>
    refine .inl (List.mem_append_left _ ?_)
    simp only [hD, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append]
    exact .inr (List.mem_map.mpr ⟨(g, e), List.mem_of_getElem? hq, rfl⟩)
  | @scale f i d s xs e L _ _ hu he =>
    refine .inl (List.mem_append_right _ ?_)
    unfold Meaning.Program.unit at hu
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
    obtain ⟨units, hF, hu⟩ := hu
    refine List.mem_flatMap.mpr ⟨units, List.mem_of_getElem? hF, List.mem_flatMap.mpr
      ⟨_, List.mem_of_getElem? hu, ?_⟩⟩
    exact List.mem_map.mpr ⟨(f, e), List.mem_filter.mpr ⟨he, by simp⟩, rfl⟩
  | root hg => exact .inl (List.mem_of_getElem? hg)

/-- The terms occur in a term of the definition, or have no applications and no operators. -/
def Native (P : Meaning.Program) (d : Option Nat) (infos : List Info) : Prop :=
  (∃ T ∈ P.terms d, ∀ info ∈ infos, Meaning.Occurs T info.term) ∨ ∀ info ∈ infos, Simple info.term

theorem occurs_in (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {l : Info} (hl : (A s).infos.getLast? = some l) :
    ∀ info ∈ (A s).infos, Meaning.Occurs l.term info.term := by
  intro info hmem
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have hlen := (spot_typed h hs).length
  exact occurs_last h.program hs (spot_typed h hs) hl (ts.length - (i + 1)) i info (by omega) hi

theorem literal_simple_of (h : Valid.Setting t p P S R A N) {f k : Nat} {us : List ir.tree.Term}
    (hs : (Spot.literal f k).terms t = some us) {l : Info}
    (hl : (A (.literal f k)).infos.getLast? = some l) : Simple l.term := by
  obtain ⟨z, hz⟩ := spot_definition hs rfl
  have hk := hs
  rw [literal_terms hz] at hk
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨x, hx, a, ha, rfl, b, hb, n, hn, rfl⟩ :=
    h.program.used.literals f z k hz (List.getElem?_eq_some_iff.mp hy).1
  obtain ⟨s', ts', hs', hx⟩ := spot_of_program hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨info, hinfo⟩ := info_of h hs' hi
  obtain ⟨u, hu, -, us', w, l', hus', -, hl', hterm, -⟩ := literal_known h hs' hi hinfo ha hb hn
  rw [hs] at hus'
  obtain rfl := Option.some.inj hus'
  have hlast := last_at hl
  rw [(spot_typed h hs).length, hl'] at hlast
  obtain rfl := Option.some.inj hlast
  have hlit : Meaning.IsLiteralArgument l'.term := by
    rw [hterm]
    have hnode := node_of h hs' hi hinfo
    have hr := hnode.rule
    have hc := hnode.composes
    rw [ha] at hc
    generalize info.term = T at hr hc
    generalize (partInfos ts' (A s').infos i).map (·.1.term) = Ts at hc
    cases hc with
    | apply =>
      obtain ⟨ls, D, e, -, -, -, hall⟩ := rule_literals hr
      rw [e] at hu
      exact hall _ _ (use_of hu).1
  exact literal_simple (typed_literal (spot_typed h hs) hl hlit)

theorem native_plain (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) (hb : s.isBody = false) : Native P s.definition (A s).infos := by
  by_cases hl : s.isLiteral = true
  · obtain ⟨f, k, rfl⟩ : ∃ f k, s = .literal f k := by
      cases s <;> first | exact ⟨_, _, rfl⟩ | cases hl
    refine .inr fun info hi => ?_
    obtain ⟨l, hlast⟩ : ∃ l, (A (.literal f k)).infos.getLast? = some l := by
      cases he : (A (.literal f k)).infos.getLast? with
      | none => rw [List.getLast?_eq_none_iff.mp he] at hi; simp at hi
      | some l => exact ⟨l, rfl⟩
    exact simple_occurs (literal_simple_of h hs hlast) (occurs_in h hs hlast info hi)
  · obtain ⟨hyp, hd, x, l, hx, hlast, has⟩ := h.tree.demand s ts hs hb (by simpa using hl)
    have ho := occurs_in h hs hlast
    have hterm : hyp.term = l.term := has.term
    rcases demand_native hd with hT | hT
    · refine .inl ⟨_, hT, ?_⟩
      rw [hterm]
      exact ho
    · rw [hterm] at hT
      exact .inr fun info hi => simple_occurs hT (ho info hi)

theorem native_body (h : Valid.Setting t p P S R A N) {f : Nat} {z : ir.tree.Definition}
    (hz : t.definitions.val[f]? = some z) : ∀ (n b : Nat) us, n + b = z.bodies.val.length →
    (Spot.body f b).terms t = some us → Native P (some f) (A (.body f b)).infos := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b us hn hs
    obtain ⟨s, ts, i, x, hf, hts, hx, hb, hlater⟩ := operator_of h.program hs
    obtain ⟨info, hi⟩ := info_of h hts hx
    have hmem := List.mem_of_getElem? hi
    have hs' : Native P (some f) (A s).infos := by
      by_cases hbody : s.isBody = true
      · obtain ⟨f', b', rfl⟩ : ∃ f' b', s = .body f' b' := by
          cases s <;> first | exact ⟨_, _, rfl⟩ | cases hbody
        obtain rfl := Option.some.inj hf
        have hlt := hlater b' rfl
        have hts' := hts
        rw [body_terms hz] at hts'
        obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp hts'
        have := (List.getElem?_eq_some_iff.mp hy).1
        exact ih (z.bodies.val.length - b') (by omega) b' ts (by omega) hts
      · have := native_plain h hts (by simpa using hbody)
        rwa [hf] at this
    obtain ⟨hyp, u, l, h1, hu, hl, has, -⟩ := body_known h hts hx hi hf hb hs
    have hr := (node_of h hts hx hi).rule
    rw [h1] at hr
    have hbt := body_term hr
    rw [has.term] at hbt
    have hlast : (A (.body f b)).infos.getLast? = some l := by
      rw [List.getLast?_eq_getElem?, (spot_typed h hs).length]
      exact hl
    have ho := occurs_in h hs hlast
    rcases hs' with ⟨T, hT, hall⟩ | hall
    · exact .inl ⟨T, hT, fun y hy => occurs_trans (hall info hmem)
        (.part (body_part hbt) (ho y hy))⟩
    · rw [simple_body (hall info hmem)] at hbt
      cases hbt

theorem native (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) : Native P s.definition (A s).infos := by
  by_cases hbody : s.isBody = true
  · obtain ⟨f, b, rfl⟩ : ∃ f b, s = .body f b := by
      cases s <;> first | exact ⟨_, _, rfl⟩ | cases hbody
    obtain ⟨z, hz⟩ := spot_definition hs rfl
    have hs' := hs
    rw [body_terms hz] at hs'
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp hs'
    have := (List.getElem?_eq_some_iff.mp hy).1
    exact native_body h hz (z.bodies.val.length - b) b ts (by omega) hs
  · exact native_plain h hs (by simpa using hbody)

theorem applies_of (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {info : Info} (hi : (A s).infos[i]? = some info) {f n : Nat}
    {arguments : List (Nat × Bool × Meaning.Term)} {providers : List (Nat × Meaning.Term)}
    (hT : info.term = .apply f n arguments providers) :
    Meaning.Applies P s.definition f n arguments providers := by
  have hmem := List.mem_of_getElem? hi
  rcases native h hs with ⟨T, hT', hall⟩ | hall
  · refine ⟨T, hT', ?_⟩
    rw [← hT]
    exact hall info hmem
  · exact absurd hT ((hall info hmem _ .self).1 f n arguments providers)

/-! ## Every node -/

theorem classify (h : Valid.Setting t p P S R A N) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) :
    (∃ s : Spot, ∃ ts i x, s.terms t = some ts ∧ ts[i]? = some x ∧ e = N.term s i) ∨
    (∃ f x : Usize, ∃ y b, p.definitions.val[f.val]? = some y ∧ y.parameters.val[x.val]? = some b ∧
      node.scope = y.scope ∧ node.ty = b.declared ∧
      (e = b.term ∧ node.term = .Parameter x ∨ e = b.given ∧ node.term = .Given x)) ∨
    ∃ s : Spot, ∃ ts i x b, s.terms t = some ts ∧ ts[i]? = some x ∧ findBody x.form = some b ∧
      e = N.found s i := by
  have hlt := (List.getElem?_eq_some_iff.mp hn).1
  rcases h.numbered.all e.val hlt with ⟨s, ts, hs, h1, h2⟩ | ⟨f, x, y, b, hy, hb, he⟩
  · rcases (h.numbered.trees s ts hs).all e.val h1 h2 with ⟨i, hi, he⟩ | ⟨i, x, b, hx, hb, he⟩
    · exact .inl ⟨s, ts, i, _, hs, List.getElem?_eq_getElem hi, UScalar.eq_of_val_eq he⟩
    · exact .inr (.inr ⟨s, ts, i, x, b, hs, hx, hb, UScalar.eq_of_val_eq he⟩)
  · obtain ⟨F, rfl⟩ := usize_of _ (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨z, hz, literals, first, last, before, after, hat⟩ := definition_to h hy
    obtain ⟨a, ha⟩ := some_at hat.parameters.1 hb
    have hpar := hat.parameters.2 x a b ha hb
    rcases he with he | he
    · obtain ⟨k, rfl, hk⟩ := hpar.own
      rw [← he, hn] at hk
      obtain rfl := Option.some.inj hk
      exact .inr (.inl ⟨F, k, y, b, hy, hb, rfl, hpar.declared.symm, .inl ⟨UScalar.eq_of_val_eq he, rfl⟩⟩)
    · obtain ⟨k, rfl, hk⟩ := hpar.given
      rw [← he, hn] at hk
      obtain rfl := Option.some.inj hk
      exact .inr (.inl ⟨F, k, y, b, hy, hb, rfl, hpar.declared.symm, .inr ⟨UScalar.eq_of_val_eq he, rfl⟩⟩)

/-- The node of the element of a `find`. -/
theorem found_at (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i b : Nat} {x : ir.tree.Term} (hx : ts[i]? = some x)
    (hb : findBody x.form = some b) : ∃ f us, s.definition = some f ∧
      (Spot.body f b).terms t = some us ∧ p.terms.val[(N.found s i).val]? =
        some ⟨N.scope (.body f b), x.ty, .Binder (N.element (.body f b))⟩ := by
  obtain ⟨pl, hpl, hn, -⟩ := (h.numbered.trees s ts hs).elements i x b hx hb
  obtain ⟨f, us, hf, hus, rfl⟩ := body_place hpl
  exact ⟨f, us, hf, hus, hn⟩

theorem own_apart (h : Valid.Setting t p P S R A N) : OwnApart p := by
  intro c m b label ds n x hc hm hb hx
  rcases classify h hc with ⟨s, ts, i, y, hs, hy, rfl⟩ | ⟨f, k, y, d, -, -, -, -, he⟩ |
    ⟨s, ts, i, y, d, hs, hy, hd, rfl⟩
  · obtain ⟨term, hn, hput⟩ := tree_at h hs hy
    rw [hc] at hn
    obtain rfl := Option.some.inj hn
    simp only at hm
    subst hm
    obtain ⟨hps, -⟩ := put_project hput
    obtain ⟨j, hj, hjb⟩ := List.mem_map.mp (hps ▸ List.mem_singleton_self b : b ∈ _)
    have hlt := (List.getElem?_eq_some_iff.mp hy).1
    have hj' := List.getElem?_eq_getElem ((parts_before hj).trans hlt)
    obtain ⟨term', hn', hput'⟩ := tree_at h hs hj'
    rw [hjb, hb] at hn'
    obtain rfl := Option.some.inj hn'
    exact (put_tree hput').1 x hx
  · rcases he with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [hm] at he <;> cases he
  · obtain ⟨f, us, -, -, hn⟩ := found_at h hs hy hd
    rw [hc] at hn
    obtain rfl := Option.some.inj hn
    cases hm

/-- The variables of a body are those of the scope of its operator, and one more. -/
theorem body_count (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i f b : Nat} {x : ir.tree.Term} (hx : ts[i]? = some x)
    (hf : s.definition = some f) (hb : Specification.bodyOf x.form = some b) {us : List ir.tree.Term}
    (hus : (Spot.body f b).terms t = some us) :
    (N.element (.body f b)).val = (variablesOf p (N.scope s)).length := by
  obtain ⟨info, hi⟩ := info_of h hs hx
  obtain ⟨hyp, u, l, h1, -, -, -, hsc⟩ := body_known h hs hx hi hf hb hus
  have hr := (node_of h hs hx hi).rule
  rw [h1] at hr
  obtain ⟨e, E, E', n, -, hsc', -⟩ := rule_body hr
  have hbind : (A (.body f b)).scope.binders = (A s).scope.binders ++ [.item E] := by
    have := congrArg Meaning.Scope.binders (hsc.symm.trans hsc')
    exact this
  have hl := congrArg List.length hbind
  have h2 := (h.tree.scope _ _ hus).binders
  have h3 := (h.scopeAs hs).1.binders
  rw [h2, List.length_map, List.length_append, List.length_singleton, h3, List.length_map] at hl
  rw [(body_variables h hus).2]
  omega

end Lemma.Proofs.ValidNodes

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program ValidNodes

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-- A term of a spot is written for what it is in the meaning. By induction over the index, with the
parts before it: `Put` writes the form, and `Composes` says what it is of those. Bodies and literal
arguments are written as well, by `numbered` and by their last terms, over the order in which a tree is
whole: a body has only bodies before it, and an application only definitions before its own
(`number_writes` has this of the last term of every spot, and here it is of all). -/
theorem Setting.writtenTerm (h : Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {info : Info} (hi : (A s).infos[i]? = some info) :
    WrittenTerm p (s.site t).count (N.term s i) info.term :=
  written_all h _ s rfl ts hs i info hi

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidNodes

open Specification Arranging ir.program Valid

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-! ## The parts of a node -/

theorem scope_at {s : Usize} {Γ : Meaning.Scope} (h : ScopeAs p s Γ) (L : Meaning.Level) :
    ScopeAs p s (Γ.at L) := ⟨h.scope, h.inside, h.binders⟩

theorem formed_at {Γ : Meaning.Scope} {T : Meaning.Ty} (h : Meaning.WellFormed P Γ T)
    (L : Meaning.Level) : Meaning.WellFormed P (Γ.at L) T :=
  WrittenTypes.type_more (Γ := Γ) (Γ' := Γ.at L) rfl le_rfl h

theorem composes_apply {site : TreeSite} {a : ir.tree.Application} {Ts : List Meaning.Term}
    {T : Meaning.Term} (h : Composes site (.Apply a) Ts T) :
    ∃ args providers, T = .apply a.definition.val a.name.val args providers := by
  cases h
  exact ⟨_, _, rfl⟩

theorem types_arranged (h : Valid.Setting t p P S R A N) : ∀ d ∈ p.definitions.val,
    (∀ x ∈ d.parameters.val, TypeArranged x.declared) ∧
      ∀ o ∈ d.outlets.val, TypeArranged o.declared := by
  intro y hy
  obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp hy
  obtain ⟨F, rfl⟩ := usize_of _ (List.getElem?_eq_some_iff.mp hf).1
  obtain ⟨z, hz, literals, first, last, before, after, hat⟩ := definition_to h hf
  have hz' := List.mem_of_getElem? hz
  refine ⟨fun b hb => ?_, fun o ho => ?_⟩
  · obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp hb
    obtain ⟨a, ha⟩ := some_at hat.parameters.1 hx
    rw [(hat.parameters.2 x a b ha hx).declared]
    refine h.arranged.types _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨z, hz', ?_⟩))
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? ha))
  · obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp ho
    obtain ⟨a, ha⟩ := some_at hat.outlets.1 hx
    rw [(hat.outlets.2 x a o ha hx).2.1]
    refine h.arranged.types _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨z, hz', ?_⟩))
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? ha))

theorem spot_mem {s : Spot} {ts : List ir.tree.Term} (hs : s.terms t = some ts) {x : ir.tree.Term}
    (hx : x ∈ ts) : x ∈ programTerms t := (spot_length hs).2 x hx

theorem shown_operands (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {info : Info} (hx : ts[i]? = some x)
    (hi : (A s).infos[i]? = some info) :
    List.Forall₂ (Shown p P (s.site t).count (N.scope s)) ((partsOf ts i).map (N.term s))
      info.parts := by
  have hnode := node_of h hs hx hi
  have hparts := part_infos (spot_typed h hs).length (List.getElem?_eq_some_iff.mp hx).1
  have hl := hparts.length_eq
  have hl' := hnode.asked.length_eq
  refine List.forall₂_map_left_iff.mpr (forall_of (hl.trans hl') fun k j hyp hj hh => ?_)
  obtain ⟨c, hc⟩ := some_at hl hj
  obtain ⟨y, hy, hcj, hty⟩ := forall_at hparts hj hc
  have has := forall_at hnode.asked hc hh
  obtain ⟨term, hn, hput⟩ := tree_at h hs hy
  refine ⟨⟨_, hn, rfl, (put_tree hput).2, (put_tree hput).1, ?_⟩, ?_, ?_⟩
  · have := has.fits
    rwa [hty] at this
  · rw [has.term]
    exact h.writtenTerm hs hcj
  · exact hnode.askedFormed hyp (List.mem_of_getElem? hh)

theorem shown_body (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i f b : Nat} {x : ir.tree.Term} {info : Info} (hx : ts[i]? = some x)
    (hi : (A s).infos[i]? = some info) (hf : s.definition = some f)
    (hb : Specification.bodyOf x.form = some b) {us : List ir.tree.Term}
    (hus : (Spot.body f b).terms t = some us)
    (hw : ∀ hyp, info.body = some hyp → Meaning.WellFormed P hyp.scope hyp.ty) :
    ∃ hyp, info.body = some hyp ∧ Shown p P (s.site t).count (N.scope (.body f b))
      (N.term (.body f b) (us.length - 1)) hyp ∧ ScopeAs p (N.scope (.body f b)) hyp.scope := by
  obtain ⟨hyp, u, l, h1, hu, hl, has, hsc⟩ := body_known h hs hx hi hf hb hus
  obtain ⟨term, hn, hput⟩ := tree_at h hus hu
  refine ⟨hyp, h1, ⟨⟨_, hn, rfl, (put_tree hput).2, (put_tree hput).1, has.fits⟩, ?_, hw hyp h1⟩, ?_⟩
  · rw [has.term, ← body_spot hf hus]
    exact h.writtenTerm hus hl
  · rw [hsc]
    exact scope_at (h.scopeAs hus).1 _

theorem shown_literal (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {info : Info} (hx : ts[i]? = some x)
    (hi : (A s).infos[i]? = some info) {a : ir.tree.Application} (ha : x.form = .Apply a)
    {y : ir.tree.Argument} (hy : y ∈ a.arguments.val) {k : Usize} (hk : y.literal = some k) {e : Usize}
    (he : N.literal t a.definition.val k.val = some e) :
    ∃ u ∈ info.literals, u.parameter = y.parameter.val ∧ ∃ callee,
      p.definitions.val[a.definition.val]? = some callee ∧
      Shown p P callee.parameters.val.length callee.scope e u.hyp := by
  obtain ⟨us, hus, rfl⟩ := literal_place he
  obtain ⟨u, hu, hup, us', w, l, hus', hw, hl, hterm, -, hfits⟩ := literal_known h hs hx hi ha hy hk
  rw [hus] at hus'
  obtain rfl := Option.some.inj hus'
  obtain ⟨z, hz⟩ := spot_definition hus rfl
  obtain ⟨F, callee, hF, hcallee, literals, first, last, before, after, hat⟩ := definition_from h hz
  have hcount : ((Spot.literal a.definition.val k.val).site t).count =
      callee.parameters.val.length := by
    rw [site_of rfl hz, hat.parameters.1]
    rfl
  have hscope := hat.scopes (.literal a.definition.val k.val) (by rw [hF]; rfl) rfl
    fun _ _ h => by cases h
  simp only [Spot.isProvider, Bool.false_eq_true, ite_false] at hscope
  obtain ⟨term, hn, hput⟩ := tree_at h hus hw
  rw [hF] at hcallee
  refine ⟨u, hu, hup, callee, hcallee, ⟨_, hn, hscope, (put_tree hput).2, (put_tree hput).1, ?_⟩, ?_, ?_⟩
  · rw [← hcount]
    exact hfits
  · rw [← hcount, ← hterm]
    exact h.writtenTerm hus hl
  · have hnode := node_of h hs hx hi
    have hc := hnode.composes
    rw [ha] at hc
    obtain ⟨args, providers, hT⟩ := composes_apply hc
    have hr := hnode.rule
    rw [hT] at hr
    obtain ⟨ls, D, hlits, -, hD, hx', -⟩ := rule_literals hr
    rw [hlits] at hu
    obtain ⟨hmem, -, hsc, hty⟩ := use_of hu
    rw [hsc, hty]
    refine WrittenTypes.ranked_formed ?_
    have hlt := hx' _ _ _ hmem
    exact ((h.typed.definitions _ D hD).parameters _ _ (List.getElem?_eq_getElem hlt)).wellFormed

/-- What a rule asks of a body is well formed. -/
theorem body_formed (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {info : Info} (hx : ts[i]? = some x)
    (hi : (A s).infos[i]? = some info) :
    ∀ hyp, info.body = some hyp → Meaning.WellFormed P hyp.scope hyp.ty :=
  (node_of h hs hx hi).bodyFormed

theorem node_at (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {info : Info} (hx : ts[i]? = some x)
    (hi : (A s).infos[i]? = some info)
    (hw : ∀ hyp, info.body = some hyp → Meaning.WellFormed P hyp.scope hyp.ty) :
    ∃ node, p.terms.val[(N.term s i).val]? = some node ∧
      node.scope = N.scope s ∧ node.ty = x.ty ∧
      NodeAt p P S R (N.term s i) node ((A s).scope.at info.level) info.term info.parts info.body
        info.literals := by
  obtain ⟨term, hn, hput⟩ := tree_at h hs hx
  have hnode := node_of h hs hx hi
  obtain ⟨hsc, hcount⟩ := h.scopeAs hs
  have hcount : WrittenTypes.countOf p ((A s).scope.at info.level) = (s.site t).count := hcount
  have hdef : ((A s).scope.at info.level).definition = s.definition :=
    (h.tree.scope s ts hs).definition
  have hops := put_operands hput
  have hmem := spot_mem hs (List.mem_of_getElem? hx)
  refine ⟨_, hn, rfl, rfl, ?_⟩
  refine
    { written := h.written
      signature := h.writtenSignature
      typed := h.typed
      arrangedTypes := types_arranged h
      ownApart := own_apart h
      found := hn
      notGiven := (put_tree hput).2
      notOwn := (put_tree hput).1
      scope := scope_at hsc _
      term := ?_
      rule := ?_
      formed := ?_
      arranged := hnode.arranged
      termArranged := put_arranged hput (h.arranged.forms x hmem) fun label ds hf =>
        (hnode.project label ds hf).1
      operands := ?_
      project := ?_
      body := ?_
      element := ?_
      literal := ?_
      listed := ?_
      applies := ?_ }
  · rw [hcount]
    exact h.writtenTerm hs hi
  · rw [hcount]
    exact hnode.rule
  · rw [hcount]
    exact formed_at hnode.formed _
  · rw [hcount, hops]
    exact shown_operands h hs hx hi
  · intro a label ds ht
    simp only at ht
    subst ht
    obtain ⟨-, ds', hf, hds⟩ := put_project hput
    rw [hds]
    exact (hnode.project label ds' hf).2
  · intro a ht
    simp only at ht
    subst ht
    obtain ⟨b, pl, hb, hpl, h1, h2, -⟩ := put_each hput
    obtain ⟨f, us, hf, hus, rfl⟩ := body_place hpl
    obtain ⟨hyp, hbody, hshown, hscope⟩ := shown_body h hs hx hi hf hb hus hw
    obtain ⟨F, hF, hk, hlt⟩ := body_scope h hf hs hx hb
    rw [hcount, h1, h2]
    exact ⟨hyp, hbody, hshown, hscope, ⟨F, by rw [hdef, hf, hF], hk⟩, hlt⟩
  · intro a y ht hy
    simp only at ht
    subst ht
    obtain ⟨b, pl, hb, hpl, -, h2, h3⟩ := put_each hput
    obtain ⟨hfind, rfl⟩ := h3 y hy
    obtain ⟨f, us, hf, hus, rfl⟩ := body_place hpl
    obtain ⟨f', us', hf', -, hn'⟩ := found_at h hs hx hfind
    rw [hf] at hf'
    obtain rfl := Option.some.inj hf'
    exact ⟨_, hn', h2.symm, rfl, _, rfl, body_count h hs hx hf hb hus⟩
  · intro y ht b hb hbl
    simp only at ht
    subst ht
    obtain ⟨a, hf, hdefn, -, ps', hputs⟩ := put_apply hput
    obtain ⟨z, hz, k, hk, hparam, hplace⟩ := put_literal hputs b hb hbl
    rw [hdefn, ← hparam]
    exact shown_literal h hs hx hi hf hz hk hplace
  · intro y ht
    simp only at ht
    subst ht
    obtain ⟨a, hf, -, hname, -⟩ := put_apply hput
    rw [hname]
    cases hd : s.definition with
    | none =>
      rw [hdef, hd]
      exact h.numbered.applications s ts i x a hd hs hx hf
    | some f =>
      rw [hdef, hd]
      obtain ⟨z, hz⟩ := spot_definition hs hd
      obtain ⟨F, d, rfl, hd', literals, first, last, before, after, hat⟩ := definition_from h hz
      exact ⟨d, hd', hat.applications s ts i x a hd hs hx hf⟩
  · intro f n arguments providers hT
    rw [hdef]
    exact applies_of h hs hi hT

end Lemma.Proofs.ValidNodes

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program ValidNodes

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-- What is known of the node of a term of a spot. The rule is that of `NodeTyped`; the operands are the
parts, by `Put` and `partsOf`; the body of an operator is that of `BodyTyped`; literal arguments by
`TypedTree.literal`, and the names of applications by `NumberedAs`. Every application of a spot occurs in
a term of the program: the spot is a term of its definition (`Meaning.Program.terms`), or is the body of
an operator that is in one, and no application is in an owner or in a literal argument
(`WrittenTypes.path_flat`, `literal_plain`). The owners of a literal argument are paths by
`typed_literal` of its spot: the application that uses it (`Used.literals`) says that it is a literal
argument (`Rule.apply`), and is of its tree (`Composes.apply`). -/
theorem Setting.node (h : Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {info : Info} (hx : ts[i]? = some x)
    (hi : (A s).infos[i]? = some info) : ∃ node, p.terms.val[(N.term s i).val]? = some node ∧
      node.scope = N.scope s ∧ node.ty = x.ty ∧
      NodeAt p P S R (N.term s i) node ((A s).scope.at info.level) info.term info.parts info.body
        info.literals :=
  node_at h hs hx hi (body_formed h hs hx hi)

/-- Every node is of a term of a spot, or is that of a parameter or of its request value, or is that of
the element of a `find`. By `NumberedAs.all` and `TreeAt.all`. -/
theorem Setting.cases (h : Setting t p P S R A N) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) :
    (∃ s : Spot, ∃ ts i x info, s.terms t = some ts ∧ ts[i]? = some x ∧ (A s).infos[i]? = some info ∧
      e = N.term s i) ∨
    (∃ f x : Usize, ∃ y b, p.definitions.val[f.val]? = some y ∧ y.parameters.val[x.val]? = some b ∧
      node.scope = y.scope ∧ node.ty = b.declared ∧
      (e = b.term ∧ node.term = .Parameter x ∨ e = b.given ∧ node.term = .Given x)) ∨
    ∃ s : Spot, ∃ ts i x info a, s.terms t = some ts ∧ ts[i]? = some x ∧ (A s).infos[i]? = some info ∧
      ∃ each, p.terms.val[(N.term s i).val]? = some each ∧ each.term = .Each a ∧
        a.operator = .Find e ∧ node.scope = a.scope ∧ node.ty = x.ty ∧ ∃ k, node.term = .Binder k ∧
          k.val = (variablesOf p (N.scope s)).length := by
  rcases classify h hn with ⟨s, ts, i, x, hs, hx, rfl⟩ | hp | ⟨s, ts, i, x, b, hs, hx, hb, rfl⟩
  · obtain ⟨info, hi⟩ := info_of h hs hx
    exact .inl ⟨s, ts, i, x, info, hs, hx, hi, rfl⟩
  · exact .inr (.inl hp)
  · obtain ⟨info, hi⟩ := info_of h hs hx
    obtain ⟨f, us, hf, hus, hn'⟩ := found_at h hs hx hb
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    have hbody := find_body hb
    obtain ⟨term, hterm, hput⟩ := tree_at h hs hx
    obtain ⟨a, rfl, hfind⟩ := put_body hput hbody
    obtain ⟨b', pl, hb', hpl, -, h2, -⟩ := put_each hput
    rw [hbody] at hb'
    obtain rfl := Option.some.inj hb'
    obtain ⟨f', us', hf', -, rfl⟩ := body_place hpl
    rw [hf] at hf'
    obtain rfl := Option.some.inj hf'
    exact .inr (.inr ⟨s, ts, i, x, info, a, hs, hx, hi, _, hterm, rfl, hfind hb, h2.symm, rfl, _, rfl,
      body_count h hs hx hf hbody hus⟩)

end Lemma.Proofs.Valid
