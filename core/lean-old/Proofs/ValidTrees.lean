import Proofs.ValidCaps

/-! What `TreesValid` says of trees, with the types of every term: for parts 1 to 4.

A spot is where a tree of a program is. The terms of a spot are in postfix order, so a term is at an
index, and its parts are at indices before it. A typed tree has, for every term of every spot, the rule
that types it, with a level and a layer. It says nothing of how the tree is written down. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

/-! ## Spots -/

/-- Where a tree is: the body of a list operator of a definition, the default, the owner or a predicate
of a parameter, a result, a provider, a scale or a literal argument; or a root binding term. -/
inductive Spot where
  | body (f b : Nat)
  | default (f x : Nat)
  | owner (f x : Nat)
  | predicate (f x c : Nat)
  | result (f r : Nat)
  | provider (f i : Nat)
  | scale (f i : Nat)
  | literal (f k : Nat)
  | root (g : Nat)
deriving DecidableEq

namespace Spot

/-- The definition that the spot is in. -/
def definition : Spot → Option Nat
  | .body f _ => some f
  | .default f _ => some f
  | .owner f _ => some f
  | .predicate f _ _ => some f
  | .result f _ => some f
  | .provider f _ => some f
  | .scale f _ => some f
  | .literal f _ => some f
  | .root _ => none

def isBody : Spot → Bool
  | .body _ _ => true
  | _ => false

def isProvider : Spot → Bool
  | .provider _ _ => true
  | _ => false

def isLiteral : Spot → Bool
  | .literal _ _ => true
  | _ => false

/-- The parameter of a definition of a tree. -/
def parameterAt (t : ir.tree.Program) (f x : Nat) : Option ir.tree.Parameter := do
  let d ← t.definitions.val[f]?
  d.parameters.val[x]?

/-- The terms of the spot. -/
def terms (t : ir.tree.Program) : Spot → Option (List ir.tree.Term)
  | .body f b => do
    let d ← t.definitions.val[f]?
    let x ← d.bodies.val[b]?
    some x.terms.val
  | .default f x => do
    let q ← parameterAt t f x
    let e ← q.default
    some e.val
  | .owner f x => do
    let q ← parameterAt t f x
    let e ← q.owner
    some e.val
  | .predicate f x c => do
    let q ← parameterAt t f x
    let y ← q.predicates.val[c]?
    some y.condition.val
  | .result f r => do
    let d ← t.definitions.val[f]?
    let o ← d.outlets.val[r]?
    some o.body.val
  | .provider f i => do
    let d ← t.definitions.val[f]?
    let b ← d.providers.val[i]?
    some b.term.val
  | .scale f i => do
    let d ← t.definitions.val[f]?
    let s ← d.scales.val[i]?
    some s.term.val
  | .literal f k => do
    let d ← t.definitions.val[f]?
    let l ← d.literals.val[k]?
    some l.terms.val
  | .root g => do
    let i ← t.implicits.val[g]?
    some i.root.val

/-- The types of the variables of the spot. -/
def binderTypes (t : ir.tree.Program) : Spot → List Ty
  | .body f b => ((do
    let d ← t.definitions.val[f]?
    let x ← d.bodies.val[b]?
    some x.variables.val : Option (List Ty))).getD []
  | .predicate f x _ => (parameterAt t f x).toList.map (·.declared)
  | _ => []

/-- Where the terms of the spot are. -/
def site (t : ir.tree.Program) (s : Spot) : TreeSite :=
  match s.definition with
  | none => ⟨t.definitions.val, t.definitions.val.length, [], 0⟩
  | some f => match t.definitions.val[f]? with
    | some d => siteOf t.definitions.val f d
    | none => ⟨t.definitions.val, f, [], 0⟩

end Spot

/-! ## Indices of parts -/

/-- The indices of terms that are part of no other yet, after the terms. -/
def stackOf (ts : List ir.tree.Term) : List Nat :=
  ts.zipIdx.foldl (fun st x => st.take (st.length - partCount x.1.form) ++ [x.2]) []

/-- The indices of the parts of a term. -/
def partsOf (ts : List ir.tree.Term) (i : Nat) : List Nat :=
  match ts[i]? with
  | some x => let st := stackOf (ts.take i); st.drop (st.length - partCount x.form)
  | none => []

/-! ## What is known of terms -/

/-- What is known of a term: what it is in the meaning; its level, and its layer among the terms of
that level; and what its rule asks of its parts, of its body and of its literal arguments. -/
structure Info where
  term : Meaning.Term
  level : Meaning.Level
  layer : Nat
  parts : List Hyp
  body : Option Hyp
  literals : List LiteralUse

/-- A place in the order of the ranking: a rank, then a layer of the ranking of the meaning, then a
layer of the terms. -/
structure Height where
  rank : Nat
  level : Nat
  layer : Nat

def Height.AtMost (a b : Height) : Prop := a.rank < b.rank ∨ (a.rank = b.rank ∧
  (a.level < b.level ∨ (a.level = b.level ∧ a.layer ≤ b.layer)))

def Info.height (x : Info) : Height := ⟨x.level.rank, x.level.layer, x.layer⟩

/-- What is known of a spot: its scope, how high what its variables are bound to is, and what is known
of its terms. -/
structure SpotInfo where
  scope : Meaning.Scope
  heights : List Height
  infos : List Info

/-- What is known of the parts of a term, with their types. -/
def partInfos (ts : List ir.tree.Term) (infos : List Info) (i : Nat) : List (Info × Ty) :=
  (partsOf ts i).filterMap fun j => do
    let x ← ts[j]?
    let info ← infos[j]?
    some (info, x.ty)

/-! ## Typed trees -/

/-- A part is as a rule asks: in a scope, at its level, with a type that fits. -/
structure AsAsked (count : Nat) (Γ : Meaning.Scope) (c : Info × Ty) (h : Hyp) : Prop where
  scope : h.scope = Γ.at c.1.level
  term : h.term = c.1.term
  fits : (writtenType count c.2).Fits h.ty

/-- A term of a spot is typed by its rule, with its type. -/
structure NodeTyped (P : Meaning.Program) (S : Meaning.Signature) (site : TreeSite) (Γ : Meaning.Scope)
    (heights : List Height) (x : ir.tree.Term) (info : Info) (parts : List (Info × Ty)) : Prop where
  composes : Composes site x.form (parts.map (·.1.term)) info.term
  rule : Rule P S (Γ.at info.level) info.term info.parts info.body info.literals
    (writtenType site.count x.ty)
  formed : Meaning.WellFormed P Γ (writtenType site.count x.ty)
  arranged : TypeArranged x.ty
  asked : List.Forall₂ (AsAsked site.count Γ) parts info.parts
  askedFormed : ∀ h ∈ info.parts, Meaning.WellFormed P h.scope h.ty
  bodyFormed : ∀ h, info.body = some h → Meaning.WellFormed P h.scope h.ty
  /-- The definitions of a projection are those that its operand is asked to be of. -/
  project : ∀ label ds, x.form = .Project label ds → Arranging.Ascending ds.val ∧ ∀ h ∈ info.parts,
    h.ty = .item (.inst (numbersOf ds.val)) ∨ ∃ d, ds.val = [d] ∧ h.ty = .item (.row d.val)
  /-- The parts have layers below that of the term. -/
  layers : ∀ c ∈ parts, c.1.layer < info.layer
  /-- A variable is not higher than what reads it. -/
  binder : ∀ k, x.form = .Binder k → ∃ h, heights[k.val]? = some h ∧ h.AtMost info.height

/-- The terms of a spot are typed. -/
structure SpotTyped (P : Meaning.Program) (S : Meaning.Signature) (site : TreeSite)
    (ts : List ir.tree.Term) (I : SpotInfo) : Prop where
  length : I.infos.length = ts.length
  node : ∀ (i : Nat) x info, ts[i]? = some x → I.infos[i]? = some info →
    NodeTyped P S site I.scope I.heights x info (partInfos ts I.infos i)

/-- The tree of a spot is as is asked: its last term is. -/
def Meets (count : Nat) (ts : List ir.tree.Term) (I : SpotInfo) (h : Hyp) : Prop :=
  ∃ x info, ts.getLast? = some x ∧ I.infos.getLast? = some info ∧
    AsAsked count I.scope (info, x.ty) h

/-- What is asked of a spot that is not a body and not a literal argument, by `Meaning.TypedWith` with
a ranking. -/
inductive Demand (t : ir.tree.Program) (P : Meaning.Program) (S : Meaning.Signature)
    (R : Meaning.Ranking) : Spot → Hyp → Prop
  | default {f x D q e} {L : Meaning.Level} : P.definitions[f]? = some D →
      D.parameters[x]? = some q → q.default = some e → L.rank < (R.parameter f x).rank →
      Demand t P S R (.default f x)
        ⟨(Meaning.Scope.of f).ranked (some R) false fun _ => L, e, S.parameter f x⟩
  | owner {f x D q F ω m π ds} {L : Meaning.Level} : P.definitions[f]? = some D →
      D.parameters[x]? = some q → q.measure = some (F, some ω) →
      (S.parameter f x).base.measured = some m → m.origin = .one π ds → ω.path = some π →
      L.rank < (R.parameter f x).rank →
      (∀ u ∈ m.units, Meaning.UnitBelow P R m.family u L.rank) →
      Demand t P S R (.owner f x)
        ⟨(Meaning.Scope.of f).ranked (some R) false fun _ => L, ω, .item (.inst ds)⟩
  | predicate {f x c D q r} : P.definitions[f]? = some D → D.parameters[x]? = some q →
      q.predicates[c]? = some r →
      Demand t P S R (.predicate f x c)
        ⟨(Meaning.Scope.predicate f (S.parameter f x)).ranked (some R) false (·.parameter f x),
          r.condition, .item .boolean⟩
  | result {f r D q} : P.definitions[f]? = some D → D.results[r]? = some q →
      Demand t P S R (.result f r)
        ⟨(Meaning.Scope.of f).ranked (some R) false (·.result f r), q.body, S.result f r⟩
  | provider {f i D g e} {L : Meaning.Level} : P.definitions[f]? = some D →
      D.providers[i]? = some (g, e) → L.rank < R.implicit g →
      Demand t P S R (.provider f i)
        ⟨(Meaning.Scope.of f).ranked (some R) true fun _ => L, e, S.implicit g⟩
  | scale {f i} {d : ir.tree.Definition} {s : ir.tree.DefinedScale} {xs e} {L : Meaning.Level} :
      t.definitions.val[f]? = some d → d.scales.val[i]? = some s →
      P.unit s.family.val s.unit.val = some (.dynamic xs) → (f, e) ∈ xs →
      L.rank < R.unit s.family.val s.unit.val →
      Demand t P S R (.scale f i)
        ⟨(Meaning.Scope.of f).ranked (some R) false fun _ => L, e, .item .number⟩
  | root {g e} {L : Meaning.Level} : P.implicits[g]? = some e → L.rank < R.implicit g →
      Demand t P S R (.root g)
        ⟨Meaning.Scope.root.ranked (some R) false fun _ => L, e, S.implicit g⟩

/-- What the variables of a spot that is not a body are bound to: the variable of a predicate has the
rank of its parameter. -/
def Spot.heights (R : Meaning.Ranking) : Spot → List Height
  | .predicate f x _ => [⟨(R.parameter f x).rank, 0, 0⟩]
  | _ => []

/-- The scope of a spot. -/
structure SpotScope (t : ir.tree.Program) (R : Meaning.Ranking) (s : Spot) (Γ : Meaning.Scope) :
    Prop where
  definition : Γ.definition = s.definition
  body : Γ.body = s.isBody
  binders : Γ.binders = (s.binderTypes t).map (writtenType (s.site t).count)
  reader : ∃ r, Γ.reader = some r ∧ r.ranking = R ∧ (s.isBody = false → r.provider = s.isProvider)

/-- The body of a list operator of a spot, with what is known of the operator and of the spots. -/
structure BodyTyped (t : ir.tree.Program) (A : Spot → SpotInfo) (s : Spot) (parts : List (Info × Ty))
    (info : Info) (sb : Spot) (ts : List ir.tree.Term) : Prop where
  /-- The body is as the rule asks. -/
  asked : ∃ h, info.body = some h ∧ Meets (s.site t).count ts (A sb) h ∧
    h.scope = (A sb).scope.at info.level
  levels : ∀ y ∈ (A sb).infos, y.level = info.level
  /-- The variable is as high as the list, which is the first part. -/
  heights : ∃ c, parts.head? = some c ∧ (A sb).heights = (A s).heights ++ [c.1.height]
  /-- The terms of the body are above the list, and below the operator, with room for the term of the
  element of a `find`. -/
  layers : ∀ c, parts.head? = some c → ∀ y ∈ (A sb).infos, c.1.layer < y.layer ∧
    y.layer + 1 < info.layer

/-- A tree is typed, with what is known of its spots. -/
structure TypedTree (t : ir.tree.Program) (P : Meaning.Program) (S : Meaning.Signature)
    (R : Meaning.Ranking) (A : Spot → SpotInfo) : Prop where
  typed : ∀ (s : Spot) ts, s.terms t = some ts → SpotTyped P S (s.site t) ts (A s)
  scope : ∀ (s : Spot) ts, s.terms t = some ts → SpotScope t R s (A s).scope
  heights : ∀ (s : Spot) ts, s.terms t = some ts → s.isBody = false → (A s).heights = s.heights R
  demand : ∀ (s : Spot) ts, s.terms t = some ts → s.isBody = false → s.isLiteral = false →
    ∃ h, Demand t P S R s h ∧ Meets (s.site t).count ts (A s) h
  /-- The body of a list operator. -/
  body : ∀ (s : Spot) ts (i : Nat) x info f b us, s.terms t = some ts → ts[i]? = some x →
    (A s).infos[i]? = some info → s.definition = some f → bodyOf x.form = some b →
    (Spot.body f b).terms t = some us →
    BodyTyped t A s (partInfos ts (A s).infos i) info (.body f b) us
  /-- A literal argument of an application fits what the rule asks, with a rank that is not higher. -/
  literal : ∀ (s : Spot) ts (i : Nat) x info, s.terms t = some ts → ts[i]? = some x →
    (A s).infos[i]? = some info → ∀ a, x.form = .Apply a → ∀ y ∈ a.arguments.val, ∀ k,
    y.literal = some k → ∃ u ∈ info.literals, u.parameter = y.parameter.val ∧
      ∃ us z l, (Spot.literal a.definition.val k.val).terms t = some us ∧
        us.getLast? = some z ∧ (A (.literal a.definition.val k.val)).infos.getLast? = some l ∧
        l.term = u.hyp.term ∧ l.level.rank ≤ u.level.rank ∧
        (writtenType ((Spot.literal a.definition.val k.val).site t).count z.ty).Fits u.hyp.ty

/-! ## Facts of indices -/

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidTrees

open Specification Valid

theorem stack_snoc (ts : List ir.tree.Term) (x : ir.tree.Term) : stackOf (ts ++ [x]) =
    (stackOf ts).take ((stackOf ts).length - partCount x.form) ++ [ts.length] := by
  simp [stackOf, List.zipIdx_append]

theorem parts_at {ts : List ir.tree.Term} {i : Nat} {x : ir.tree.Term} (h : ts[i]? = some x) :
    partsOf ts i = (stackOf (ts.take i)).drop ((stackOf (ts.take i)).length - partCount x.form) := by
  simp [partsOf, h]

theorem parts_left {ts : List ir.tree.Term} (us : List ir.tree.Term) {i : Nat} (h : i < ts.length) :
    partsOf (ts ++ us) i = partsOf ts i := by
  have hx := List.getElem?_eq_getElem h
  rw [parts_at hx, parts_at (List.getElem?_append_left h ▸ hx),
    List.take_append_of_le_length (by omega)]

theorem stack_before {ts : List ir.tree.Term} {j : Nat} (h : j ∈ stackOf ts) : j < ts.length := by
  induction ts using List.reverseRecOn generalizing j with
  | nil => simp [stackOf] at h
  | append_singleton ts x ih =>
    rw [stack_snoc] at h
    simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton] at h ⊢
    rcases h with h | rfl
    · have := ih (List.mem_of_mem_take h)
      omega
    · omega

theorem stack_length {ds : List ir.tree.Definition} {before n k : Nat} {ts : List ir.tree.Term}
    (h : Trees ds before n ts k) : (stackOf ts).length = k := by
  induction h with
  | nil => simp [stackOf]
  | term _ _ ih =>
    rw [stack_snoc, List.length_append, List.length_take, ih, List.length_singleton]
    omega

theorem stack_append {ds : List ir.tree.Definition} {before n k : Nat} (ts : List ir.tree.Term)
    {us : List ir.tree.Term} (h : Trees ds before n us k) :
    stackOf (ts ++ us) = stackOf ts ++ (stackOf us).map (· + ts.length) := by
  induction h with
  | nil => simp [stackOf]
  | @term us t k hr h ih =>
    rw [← List.append_assoc, stack_snoc, stack_snoc, ih, List.map_append]
    simp only [List.length_append, List.length_map, stack_length h, Nat.add_sub_cancel]
    rw [show (stackOf ts).length + (k + partCount t.form) - partCount t.form =
      (stackOf ts).length + k by omega, List.take_length_add_append, List.map_take]
    simp [Nat.add_comm]

end Lemma.Proofs.ValidTrees

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program ValidTrees

/-- The parts of a term are at indices before it: the stack has only those. -/
theorem parts_before {ts : List ir.tree.Term} {i j : Nat} (h : j ∈ partsOf ts i) : j < i := by
  cases hx : ts[i]? with
  | none => simp [partsOf, hx] at h
  | some x =>
    rw [parts_at hx] at h
    have := stack_before (List.mem_of_mem_drop h)
    rw [List.length_take] at this
    omega

/-- The last term of terms that are one tree after another has the last of them as parts. -/
theorem parts_last {ds : List ir.tree.Definition} {before n k : Nat} {ts : List ir.tree.Term}
    {x : ir.tree.Term} (h : Trees ds before n ts (k + partCount x.form)) :
    partsOf (ts ++ [x]) ts.length = (stackOf ts).drop k ∧
    stackOf (ts ++ [x]) = (stackOf ts).take k ++ [ts.length] := by
  have hl := stack_length h
  have hx : (ts ++ [x])[ts.length]? = some x := by simp
  rw [parts_at hx, stack_snoc, List.take_left, hl, Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

/-- The stack of trees one after another, each a tree: their last indices. With a term more, its parts
are the last ones of them. -/
theorem parts_length {ds : List ir.tree.Definition} {before n k : Nat} {ts : List ir.tree.Term}
    (h : Trees ds before n ts k) :
    (stackOf ts).length = k ∧ ∀ (i : Nat) x, ts[i]? = some x → (partsOf ts i).length = partCount x.form := by
  refine ⟨stack_length h, ?_⟩
  induction h with
  | nil => intro i x hx; simp at hx
  | @term ts t k hr h ih =>
    intro i x hx
    rcases Nat.lt_or_ge i ts.length with hi | hi
    · rw [parts_left _ hi]
      exact ih i x (List.getElem?_append_left hi ▸ hx)
    · obtain rfl : i = ts.length := by
        have := (List.getElem?_eq_some_iff.mp hx).1
        rw [List.length_append, List.length_singleton] at this
        omega
      obtain rfl : t = x := by simpa using hx
      rw [(parts_last h).1, List.length_drop, stack_length h]
      omega

/-- Trees one after another: the parts of a term of the first are the same, and those of a term of the
second are moved by the number of the terms of the first. -/
theorem parts_append {ds : List ir.tree.Definition} {before n j k : Nat} {ts us : List ir.tree.Term}
    (h : Trees ds before n ts j) (h' : Trees ds before n us k) :
    stackOf (ts ++ us) = stackOf ts ++ (stackOf us).map (· + ts.length) ∧
    (∀ i, i < ts.length → partsOf (ts ++ us) i = partsOf ts i) ∧
    ∀ i, i < us.length →
      partsOf (ts ++ us) (ts.length + i) = (partsOf us i).map (· + ts.length) := by
  refine ⟨stack_append ts h', fun i hi => parts_left _ hi, ?_⟩
  · induction h' with
    | nil => intro i hi; simp at hi
    | @term us t k hr h' ih =>
      intro i hi
      rw [← List.append_assoc]
      rcases Nat.lt_or_ge i us.length with hlt | hge
      · rw [parts_left _ (by rw [List.length_append]; omega), parts_left _ hlt]
        exact ih i hlt
      · obtain rfl : i = us.length := by
          rw [List.length_append, List.length_singleton] at hi
          omega
        have hs := stack_append ts h'
        have hx : (ts ++ us ++ [t])[ts.length + us.length]? = some t := by
          rw [← List.length_append]; simp
        rw [(parts_last h').1, parts_at hx, List.take_left' (by simp), hs]
        simp only [List.length_append, List.length_map, stack_length h', stack_length h]
        rw [show j + (k + partCount t.form) - partCount t.form = j + k by omega,
          ← stack_length h, List.drop_length_add_append, List.map_drop]

/-- Every term of a tree but the last is part of one term: the stack ends with the last one alone, and
each step takes indices off it only as parts. -/
theorem part_of_one {ds : List ir.tree.Definition} {before n : Nat} {ts : List ir.tree.Term}
    (h : Trees ds before n ts 1) : ∀ i, i + 1 < ts.length → ∃ j, i < j ∧ j < ts.length ∧
      i ∈ partsOf ts j := by
  have all : ∀ {k : Nat} {ts : List ir.tree.Term}, Trees ds before n ts k → ∀ i, i < ts.length →
      i ∈ stackOf ts ∨ ∃ j, i < j ∧ j < ts.length ∧ i ∈ partsOf ts j := by
    intro k ts h
    induction h with
    | nil => intro i hi; simp at hi
    | @term ts t k hr h ih =>
      intro i hi
      obtain ⟨h1, h2⟩ := parts_last h
      rw [List.length_append, List.length_singleton] at hi ⊢
      rw [h2]
      rcases Nat.lt_or_ge i ts.length with hlt | hge
      · rcases ih i hlt with hs | ⟨j, hij, hj, hp⟩
        · rw [← List.take_append_drop k (stackOf ts)] at hs
          rcases List.mem_append.mp hs with hs | hs
          · exact .inl (List.mem_append_left _ hs)
          · exact .inr ⟨ts.length, hlt, by omega, by rw [h1]; exact hs⟩
        · exact .inr ⟨j, hij, by omega, by rw [parts_left _ hj]; exact hp⟩
      · obtain rfl : i = ts.length := by omega
        exact .inl (by simp)
  intro i hi
  refine (all h i (by omega)).resolve_left fun hs => ?_
  generalize hk : 1 = k at h
  cases h with
  | nil => simp at hi
  | @term ts t k hr h =>
    obtain rfl : k = 0 := by omega
    rw [(parts_last h).2] at hs
    simp at hs hi
    omega

end Lemma.Proofs.Valid
