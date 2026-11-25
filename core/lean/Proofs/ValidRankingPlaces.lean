import Proofs.ValidRowsLists

/-! Part 4 of `TreesValid`: the places of terms and of scopes. A place is of one term, and a scope of one
spot, but for the predicates of a parameter and for scopes without variables. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.ValidRanking

open Specification Arranging ir.program Valid

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-! ## Spots -/

theorem spot_definition {s : Spot} {ts : List ir.tree.Term} (hs : s.terms t = some ts) {f : Nat}
    (hf : s.definition = some f) : ∃ z, t.definitions.val[f]? = some z := by
  cases s <;> simp only [Spot.definition, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
    simp only [Spot.terms, Spot.parameterAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  case body => obtain ⟨d, hd, -⟩ := hs; exact ⟨d, hd⟩
  case default => obtain ⟨q, ⟨d, hd, -⟩, -⟩ := hs; exact ⟨d, hd⟩
  case owner => obtain ⟨q, ⟨d, hd, -⟩, -⟩ := hs; exact ⟨d, hd⟩
  case predicate => obtain ⟨q, ⟨d, hd, -⟩, -⟩ := hs; exact ⟨d, hd⟩
  case result => obtain ⟨d, hd, -⟩ := hs; exact ⟨d, hd⟩
  case provider => obtain ⟨d, hd, -⟩ := hs; exact ⟨d, hd⟩
  case scale => obtain ⟨d, hd, -⟩ := hs; exact ⟨d, hd⟩
  case literal => obtain ⟨d, hd, -⟩ := hs; exact ⟨d, hd⟩

theorem terms_body {f b : Nat} {z : ir.tree.Definition} (hz : t.definitions.val[f]? = some z)
    {x : ir.tree.Body} (hx : z.bodies.val[b]? = some x) :
    (Spot.body f b).terms t = some x.terms.val := by
  simp [Spot.terms, hz, hx]

theorem terms_default {f x : Nat} {z : ir.tree.Definition} (hz : t.definitions.val[f]? = some z)
    {q : ir.tree.Parameter} (hq : z.parameters.val[x]? = some q) :
    (Spot.default f x).terms t = q.default.map (·.val) := by
  simp only [Spot.terms, Spot.parameterAt, hz, hq, Option.bind_eq_bind, Option.bind_some]
  cases q.default <;> rfl

theorem terms_owner {f x : Nat} {z : ir.tree.Definition} (hz : t.definitions.val[f]? = some z)
    {q : ir.tree.Parameter} (hq : z.parameters.val[x]? = some q) :
    (Spot.owner f x).terms t = q.owner.map (·.val) := by
  simp only [Spot.terms, Spot.parameterAt, hz, hq, Option.bind_eq_bind, Option.bind_some]
  cases q.owner <;> rfl

theorem terms_predicate {f x c : Nat} {z : ir.tree.Definition} (hz : t.definitions.val[f]? = some z)
    {q : ir.tree.Parameter} (hq : z.parameters.val[x]? = some q) {y : ir.tree.Predicate}
    (hy : q.predicates.val[c]? = some y) :
    (Spot.predicate f x c).terms t = some y.condition.val := by
  simp [Spot.terms, Spot.parameterAt, hz, hq, hy]

theorem terms_result {f r : Nat} {z : ir.tree.Definition} (hz : t.definitions.val[f]? = some z)
    {o : ir.tree.Outlet} (ho : z.outlets.val[r]? = some o) :
    (Spot.result f r).terms t = some o.body.val := by
  simp [Spot.terms, hz, ho]

theorem terms_provider {f i : Nat} {z : ir.tree.Definition} (hz : t.definitions.val[f]? = some z)
    {b : ir.tree.Provider} (hb : z.providers.val[i]? = some b) :
    (Spot.provider f i).terms t = some b.term.val := by
  simp [Spot.terms, hz, hb]

theorem terms_scale {f i : Nat} {z : ir.tree.Definition} (hz : t.definitions.val[f]? = some z)
    {b : ir.tree.DefinedScale} (hb : z.scales.val[i]? = some b) :
    (Spot.scale f i).terms t = some b.term.val := by
  simp [Spot.terms, hz, hb]

theorem terms_root {g : Nat} {i : ir.tree.Implicit} (hg : t.implicits.val[g]? = some i) :
    (Spot.root g).terms t = some i.root.val := by
  simp [Spot.terms, hg]

/-! ## Definitions -/

theorem definition_at (hN : NumberedAs t p N) {f : Nat} {z : ir.tree.Definition}
    (hz : t.definitions.val[f]? = some z) : ∃ u : Usize, u.val = f ∧ ∃ y ls a b c d,
      p.definitions.val[f]? = some y ∧
      DefinitionAt t ⟨p.terms.val, p.scopes.val, p.«variables».val, ls⟩ N u z y a b c d := by
  obtain ⟨hlen, hdef⟩ := hN.definitions
  have hlt := (List.getElem?_eq_some_iff.mp hz).1
  obtain ⟨u, rfl⟩ := exists_index t.definitions hlt
  have hy := List.getElem?_eq_getElem (l := p.definitions.val) (i := u.val) (by omega)
  obtain ⟨ls, a, b, c, d, hd⟩ := hdef u z _ hz hy
  exact ⟨u, rfl, _, ls, a, b, c, d, hy, hd⟩

/-- A definition that is written is of one of the tree. -/
theorem definition_of (hN : NumberedAs t p N) {f : Nat} {y : Definition}
    (hy : p.definitions.val[f]? = some y) : ∃ u : Usize, u.val = f ∧ ∃ z ls a b c d,
      t.definitions.val[f]? = some z ∧
      DefinitionAt t ⟨p.terms.val, p.scopes.val, p.«variables».val, ls⟩ N u z y a b c d := by
  have hlt := (List.getElem?_eq_some_iff.mp hy).1
  rw [hN.definitions.1] at hlt
  have hz := List.getElem?_eq_getElem hlt
  obtain ⟨u, hu, y', ls, a, b, c, d, hy', hd⟩ := definition_at hN hz
  rw [hy] at hy'
  obtain rfl := Option.some.inj hy'
  exact ⟨u, hu, _, ls, a, b, c, d, hz, hd⟩

/-- A parameter that is written is of one of the tree. -/
theorem parameter_of (hN : NumberedAs t p N) {f x : Nat} {y : Definition} {b : Parameter}
    (hy : p.definitions.val[f]? = some y) (hb : y.parameters.val[x]? = some b) :
    ∃ u : Usize, u.val = f ∧ ∃ z q ls, t.definitions.val[f]? = some z ∧
      z.parameters.val[x]? = some q ∧ p.scopes.val[y.scope.val]? = some (.Definition u) ∧
      ParameterAt t ⟨p.terms.val, p.scopes.val, p.«variables».val, ls⟩ N u x y.scope q b := by
  obtain ⟨u, hu, z, ls, _, _, _, _, hz, hd⟩ := definition_of hN hy
  have hlt := (List.getElem?_eq_some_iff.mp hb).1
  rw [hd.parameters.1] at hlt
  have hq := List.getElem?_eq_getElem hlt
  exact ⟨u, hu, z, _, ls, hz, hq, hd.scope, hd.parameters.2 x _ _ hq hb⟩

/-! ## Places of terms -/

theorem put_term {bodies : Nat → Option ir.numbering.Placed} {literal : Nat → Nat → Option Usize}
    {found : Usize} {form : ir.tree.Form} {parts : List Usize} {term : Term}
    (h : Put bodies literal found form parts term) :
    (∀ x, term ≠ .Parameter x) ∧ ∀ x, term ≠ .Given x := by
  cases h <;> exact ⟨fun _ => nofun, fun _ => nofun⟩

theorem term_node (hN : NumberedAs t p N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} (hx : ts[i]? = some x) :
    ∃ term, p.terms.val[(N.term s i).val]? = some ⟨N.scope s, x.ty, term⟩ ∧
      Put (N.body t s.definition) (N.literal t) (N.found s i) x.form
        ((partsOf ts i).map (N.term s)) term := (hN.trees s ts hs).node i x hx

theorem place_lt (hN : NumberedAs t p N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} (hi : i < ts.length) :
    (N.term s i).val < p.terms.val.length := by
  obtain ⟨term, h, -⟩ := term_node hN hs (List.getElem?_eq_getElem hi)
  exact (List.getElem?_eq_some_iff.mp h).1

/-- Nodes of two spots are apart, so a node between those of two spots is of one. -/
theorem same_spot (hN : NumberedAs t p N) {s s' : Spot} {ts ts' : List ir.tree.Term}
    (hs : s.terms t = some ts) (hs' : s'.terms t = some ts') {e : Nat} (h1 : N.first s ≤ e)
    (h2 : e < N.last s) (h3 : N.first s' ≤ e) (h4 : e < N.last s') : s = s' := by
  by_contra hne
  rcases hN.apart s s' ts ts' hs hs' hne with h | h <;> omega

theorem place_one (hN : NumberedAs t p N) {s s' : Spot} {ts ts' : List ir.tree.Term}
    (hs : s.terms t = some ts) (hs' : s'.terms t = some ts') {i j : Nat} (hi : i < ts.length)
    (hj : j < ts'.length) (h : (N.term s i).val = (N.term s' j).val) : s = s' ∧ i = j := by
  have h1 := (hN.trees s ts hs).within i hi
  have h2 := (hN.trees s' ts' hs').within j hj
  obtain rfl := same_spot hN hs hs' (e := (N.term s i).val) h1.1 h1.2 (by omega) (by omega)
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy i j with hl | hl | hl
  · have := (hN.trees s ts hs).order i j hl hj
    omega
  · exact hl
  · have := (hN.trees s ts hs).order j i hl hi
    omega

theorem found_within (hN : NumberedAs t p N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {b : Nat} (hx : ts[i]? = some x)
    (hb : findBody x.form = some b) : N.first s ≤ (N.found s i).val ∧
      (N.found s i).val < N.last s ∧ (N.found s i).val + 1 = (N.term s i).val := by
  have hT := hN.trees s ts hs
  obtain ⟨pl, -, -, h⟩ := hT.elements i x b hx hb
  have := (hT.within i (List.getElem?_eq_some_iff.mp hx).1).2
  exact ⟨hT.foundWithin i x b hx hb, by omega, h⟩

theorem found_apart (hN : NumberedAs t p N) {s s' : Spot} {ts ts' : List ir.tree.Term}
    (hs : s.terms t = some ts) (hs' : s'.terms t = some ts') {i j : Nat} {x : ir.tree.Term} {b : Nat}
    (hx : ts[i]? = some x) (hb : findBody x.form = some b) (hj : j < ts'.length) :
    (N.found s i).val ≠ (N.term s' j).val := by
  intro h
  obtain ⟨h1, h2, h3⟩ := found_within hN hs hx hb
  have h4 := (hN.trees s' ts' hs').within j hj
  obtain rfl := same_spot hN hs hs' (e := (N.found s i).val) h1 h2 (by omega) (by omega)
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  have hT := hN.trees s ts hs
  rcases Nat.lt_trichotomy i j with hl | hl | hl
  · have := hT.order i j hl hj
    omega
  · subst hl
    omega
  · have := hT.foundAfter i x b hx hb j hl
    omega

theorem found_one (hN : NumberedAs t p N) {s s' : Spot} {ts ts' : List ir.tree.Term}
    (hs : s.terms t = some ts) (hs' : s'.terms t = some ts') {i j : Nat} {x x' : ir.tree.Term}
    {b b' : Nat} (hx : ts[i]? = some x) (hb : findBody x.form = some b) (hx' : ts'[j]? = some x')
    (hb' : findBody x'.form = some b') (h : (N.found s i).val = (N.found s' j).val) :
    s = s' ∧ i = j := by
  obtain ⟨-, -, h3⟩ := found_within hN hs hx hb
  obtain ⟨-, -, h3'⟩ := found_within hN hs' hx' hb'
  exact place_one hN hs hs' (List.getElem?_eq_some_iff.mp hx).1 (List.getElem?_eq_some_iff.mp hx').1
    (by omega)

theorem found_node (hN : NumberedAs t p N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} {b : Nat} (hx : ts[i]? = some x)
    (hb : findBody x.form = some b) : ∃ scope k,
      p.terms.val[(N.found s i).val]? = some ⟨scope, x.ty, .Binder k⟩ := by
  obtain ⟨pl, -, h, -⟩ := (hN.trees s ts hs).elements i x b hx hb
  exact ⟨_, _, h⟩

/-- The place of a parameter, and that of its request value, are of that parameter only. -/
theorem own_one (hN : NumberedAs t p N) {f f' x x' : Nat} {y y' : Definition} {b b' : Parameter}
    (hy : p.definitions.val[f]? = some y) (hb : y.parameters.val[x]? = some b)
    (hy' : p.definitions.val[f']? = some y') (hb' : y'.parameters.val[x']? = some b')
    (h : b.term.val = b'.term.val ∨ b.given.val = b'.given.val) : f = f' ∧ x = x' := by
  obtain ⟨u, rfl, z, q, ls, hz, hq, hsc, hp⟩ := parameter_of hN hy hb
  obtain ⟨u', rfl, z', q', ls', hz', hq', hsc', hp'⟩ := parameter_of hN hy' hb'
  have hone : ∀ {k k' : Usize} {T T' : Ty} {f : Usize → Term} (_ : Function.Injective f),
      (⟨y.scope, T, f k⟩ : Node) = ⟨y'.scope, T', f k'⟩ → k.val = x → k'.val = x' →
      u.val = u'.val ∧ x = x' := by
    intro k k' T T' f hf he hk hk'
    simp only [Node.mk.injEq] at he
    obtain ⟨he1, -, he3⟩ := he
    obtain rfl := hf he3
    refine ⟨?_, hk.symm.trans hk'⟩
    rw [he1, hsc'] at hsc
    simp only [Option.some.injEq, Scope.Definition.injEq] at hsc
    rw [hsc]
  rcases h with h | h
  · obtain ⟨k, hk, hn⟩ := hp.own
    obtain ⟨k', hk', hn'⟩ := hp'.own
    simp only at hn hn'
    rw [h, hn'] at hn
    exact hone (f := Term.Parameter) (fun _ _ h => Term.Parameter.inj h)
      (Option.some.inj hn).symm hk hk'
  · obtain ⟨k, hk, hn⟩ := hp.given
    obtain ⟨k', hk', hn'⟩ := hp'.given
    simp only at hn hn'
    rw [h, hn'] at hn
    exact hone (f := Term.Given) (fun _ _ h => Term.Given.inj h) (Option.some.inj hn).symm hk hk'

/-! ## Functions of places -/

/-- What is so of one at most is a function. -/
theorem function_of {B : Type} [Inhabited B] {Q : Nat → B → Prop}
    (h : ∀ e v v', Q e v → Q e v' → v = v') : ∃ g : Nat → B, ∀ e v, Q e v → g e = v := by
  classical
  refine ⟨fun e => if h : ∃ v, Q e v then h.choose else default, fun e v hv => ?_⟩
  have hex : ∃ v, Q e v := ⟨v, hv⟩
  simp only [dite_eq_left hex]
  exact h e _ _ hex.choose_spec hv

/-! ## Infos -/

theorem info_term (h : TypedTree t P S R A) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {info : Info} (hi : (A s).infos[i]? = some info) :
    ∃ x, ts[i]? = some x := by
  have := (List.getElem?_eq_some_iff.mp hi).1
  rw [(h.typed s ts hs).length] at this
  exact ⟨_, List.getElem?_eq_getElem this⟩

theorem term_info (h : TypedTree t P S R A) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} (hx : ts[i]? = some x) :
    ∃ info, (A s).infos[i]? = some info := by
  have := (List.getElem?_eq_some_iff.mp hx).1
  rw [← (h.typed s ts hs).length] at this
  exact ⟨_, List.getElem?_eq_getElem this⟩

/-- The layers of all terms are bounded. -/
theorem layers_bounded (hN : NumberedAs t p N) (h : TypedTree t P S R A) : ∃ B, ∀ (s : Spot) ts
    (i : Nat) info, s.terms t = some ts → (A s).infos[i]? = some info → info.layer ≤ B := by
  obtain ⟨g, hg⟩ := function_of (Q := fun e v => ∃ (s : Spot) (ts : List ir.tree.Term) (i : Nat)
      (info : Info), s.terms t = some ts ∧ (A s).infos[i]? = some info ∧ e = (N.term s i).val ∧
      v = info.layer) (by
    rintro e v v' ⟨s, ts, i, info, hs, hi, rfl, rfl⟩ ⟨s', ts', i', info', hs', hi', he, rfl⟩
    obtain ⟨x, hx⟩ := info_term h hs hi
    obtain ⟨x', hx'⟩ := info_term h hs' hi'
    obtain ⟨rfl, rfl⟩ := place_one hN hs hs' (List.getElem?_eq_some_iff.mp hx).1
      (List.getElem?_eq_some_iff.mp hx').1 he
    rw [hi] at hi'
    rw [Option.some.inj hi'])
  refine ⟨(Finset.range p.terms.val.length).sup g, fun s ts i info hs hi => ?_⟩
  obtain ⟨x, hx⟩ := info_term h hs hi
  rw [← hg (N.term s i).val info.layer ⟨s, ts, i, info, hs, hi, rfl, rfl⟩]
  exact Finset.le_sup (f := g) (Finset.mem_range.mpr
    (place_lt hN hs (List.getElem?_eq_some_iff.mp hx).1))

/-! ## Bodies -/

/-- The body of a list operator that is written. -/
theorem put_body {f : Option Nat} {found : Usize} {form : ir.tree.Form} {parts : List Usize}
    {term : Term} (h : Put (N.body t f) (N.literal t) found form parts term) {b : Nat}
    (hb : bodyOf form = some b) : ∃ g us op a, f = some g ∧ (Spot.body g b).terms t = some us ∧
      term = .Each ⟨op, a, N.root t (.body g b), N.scope (.body g b)⟩ ∧ parts.head? = some a ∧
      (∀ y, op = .Find y → findBody form = some b ∧ y = found) ∧
      ∀ F o, op = .Sum (.Owned F o) → parts = [a, o] := by
  have known : ∀ {b : Nat} {pl : ir.numbering.Placed}, N.body t f b = some pl → ∃ g us, f = some g ∧
      (Spot.body g b).terms t = some us ∧ pl.place = N.root t (.body g b) ∧
      pl.scope = N.scope (.body g b) := by
    intro b pl hpl
    unfold Places.body at hpl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hpl
    obtain ⟨g, hg, place, hplace, hpl⟩ := hpl
    obtain rfl := Option.some.inj hpl
    unfold Places.rootOf at hplace
    obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp hplace
    exact ⟨g, us, hg, hus, rfl, rfl⟩
  cases h with
  | each hpl hop =>
    simp only [bodyOf, Option.some.injEq] at hb
    subst hb
    obtain ⟨g, us, rfl, hus, h1, h2⟩ := known hpl
    refine ⟨g, us, _, _, rfl, hus, by rw [h1, h2], rfl, ?_, ?_⟩
    · rintro y rfl
      cases hop
      exact ⟨rfl, rfl⟩
    · rintro F o rfl
      cases hop
  | sum _ hpl =>
    simp only [bodyOf, Option.some.injEq] at hb
    subst hb
    obtain ⟨g, us, rfl, hus, h1, h2⟩ := known hpl
    exact ⟨g, us, _, _, rfl, hus, by rw [h1, h2], rfl, fun _ h => (by cases h),
      fun _ _ h => (by cases h)⟩
  | sumOwned _ hpl =>
    simp only [bodyOf, Option.some.injEq] at hb
    subst hb
    obtain ⟨g, us, rfl, hus, h1, h2⟩ := known hpl
    refine ⟨g, us, _, _, rfl, hus, by rw [h1, h2], rfl, fun _ h => (by cases h), ?_⟩
    intro F o ho
    cases ho
    rfl
  | _ => cases hb

/-- A list operator has its body in its definition, with a scope of its own. -/
theorem operator_body (hN : NumberedAs t p N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} (hx : ts[i]? = some x) {b : Nat}
    (hb : bodyOf x.form = some b) : ∃ u : Usize, ∃ us, s.definition = some u.val ∧
      (Spot.body u.val b).terms t = some us ∧
      p.scopes.val[(N.scope (.body u.val b)).val]? = some (.Body (N.term s i) u) ∧
      (N.scope s).val < (N.scope (.body u.val b)).val := by
  obtain ⟨term, -, hput⟩ := term_node hN hs hx
  obtain ⟨g, us, op, a, hg, hus, -⟩ := put_body hput hb
  obtain ⟨z, hz⟩ := spot_definition hs hg
  obtain ⟨u, rfl, y, ls, _, _, _, _, -, hd⟩ := definition_at hN hz
  obtain ⟨h1, h2⟩ := hd.bodies s ts i x b hg hs hx hb
  exact ⟨u, us, hg, hus, h1, h2⟩

/-- A body is of a list operator. -/
theorem body_operator (hu : Used t) {f b : Nat} {us : List ir.tree.Term}
    (hs : (Spot.body f b).terms t = some us) : ∃ (s : Spot) (ts : List ir.tree.Term) (i : Nat)
      (x : ir.tree.Term), s.definition = some f ∧ s.terms t = some ts ∧ ts[i]? = some x ∧
      bodyOf x.form = some b := by
  obtain ⟨z, hz⟩ := spot_definition hs rfl
  simp only [Spot.terms, hz, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hs
  obtain ⟨body, hbody, -⟩ := hs
  have hmem : b ∈ (definitionTerms z).filterMap fun x => bodyOf x.form := by
    rw [hu.operators z (List.mem_of_getElem? hz), List.mem_range]
    exact (List.getElem?_eq_some_iff.mp hbody).1
  obtain ⟨x, hx, hxb⟩ := List.mem_filterMap.mp hmem
  obtain ⟨spots, -, hspots, hterms⟩ := spot_terms hz
  rw [hterms] at hx
  obtain ⟨s, hsm, hxs⟩ := List.mem_flatMap.mp hx
  obtain ⟨hf, ts, hts⟩ := (hspots s).mp hsm
  rw [hts] at hxs
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hxs
  exact ⟨s, ts, i, x, hf, hts, hi, hxb⟩

/-! ## Scopes -/

/-- The scope of a spot that is not of a body: that of a predicate, or one without variables. -/
theorem spot_scope (hN : NumberedAs t p N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) (hb : s.isBody = false) : ∃ scope,
      p.scopes.val[(N.scope s).val]? = some scope ∧ match scope with
        | .Predicate f x => ∃ c, s = .predicate f.val x.val c
        | .Body _ _ => False
        | .Provider _ => s.isProvider = true
        | _ => s.isProvider = false ∧ ∀ f x c, s ≠ .predicate f x c := by
  cases hf : s.definition with
  | none =>
    cases s <;> simp only [Spot.definition, reduceCtorEq] at hf
    next g =>
      refine ⟨.Root, ?_, rfl, fun _ _ _ => nofun⟩
      rw [hN.rootScopes g]
      exact hN.top.1
  | some f =>
    obtain ⟨z, hz⟩ := spot_definition hs hf
    obtain ⟨u, rfl, y, ls, _, _, _, _, hy, hd⟩ := definition_at hN hz
    by_cases hp : ∃ x c, s = .predicate u.val x c
    · obtain ⟨x, c, rfl⟩ := hp
      simp only [Spot.terms, Spot.parameterAt, hz, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff] at hs
      obtain ⟨q, hq, -⟩ := hs
      have hlt := (List.getElem?_eq_some_iff.mp hq).1
      have hb' := List.getElem?_eq_getElem (l := y.parameters.val) (i := x)
        (by rw [hd.parameters.1]; exact hlt)
      have hpar := hd.parameters.2 x q _ hq hb'
      obtain ⟨k, hk, hsc⟩ := hpar.scope
      refine ⟨.Predicate u k, ?_, c, by rw [hk]⟩
      rw [hpar.predicateScopes c]
      exact hsc
    · have hne : ∀ x c, s ≠ .predicate u.val x c := fun x c h => hp ⟨x, c, h⟩
      have hsc := hd.scopes s hf hb hne
      have hne' : ∀ f x c, s ≠ .predicate f x c := by
        rintro f x c rfl
        simp only [Spot.definition, Option.some.injEq] at hf
        exact hne x c (by rw [hf])
      cases hpr : s.isProvider with
      | true =>
        rw [hpr] at hsc
        refine ⟨.Provider u, ?_, rfl⟩
        rw [hsc]
        exact hd.providerScope
      | false =>
        rw [hpr] at hsc
        refine ⟨.Definition u, ?_, rfl, hne'⟩
        rw [hsc]
        exact hd.scope

/-- A variable of a scope has a height. -/
theorem heights_length (h : Valid.Setting t p P S R A N) : ∀ (n : Nat) (s : Spot) (ts : List ir.tree.Term),
    (N.scope s).val = n → s.terms t = some ts → (A s).heights.length = (A s).scope.binders.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s ts hn hs
    have hsc := h.tree.scope s ts hs
    cases hb : s.isBody with
    | false =>
      rw [h.tree.heights s ts hs hb, hsc.binders, List.length_map]
      cases s with
      | body => cases hb
      | predicate f x c =>
        simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
        obtain ⟨q, hq, -⟩ := hs
        simp [Spot.heights, Spot.binderTypes, hq]
      | _ => rfl
    | true =>
      cases s <;> simp only [Spot.isBody, reduceCtorEq] at hb
      next f b =>
        obtain ⟨s', ts', i, x, hf, hs', hx, hxb⟩ := body_operator h.program.used hs
        obtain ⟨u, us, hu, hus, -, hlt⟩ := operator_body h.numbered hs' hx hxb
        rw [hf] at hu
        obtain rfl := Option.some.inj hu
        obtain ⟨info, hi⟩ := term_info h.tree hs' hx
        have hbody := h.tree.body s' ts' i x info u.val b us hs' hx hi hf hxb hus
        obtain ⟨c, -, hheights⟩ := hbody.heights
        obtain ⟨hyp, hib, -, hscope⟩ := hbody.asked
        have hrule := ((h.tree.typed s' ts' hs').node i x info hx hi).rule
        rw [hib] at hrule
        obtain ⟨_, E, _, _, -, hbind, -⟩ := rule_body hrule
        have hlen := ih _ (by omega) s' ts' rfl hs'
        have h1 : (A (.body u.val b)).scope.binders = (A s').scope.binders ++ [.item E] := by
          have := congrArg (·.binders) (hscope.symm.trans hbind)
          exact this
        rw [hheights, h1, List.length_append, List.length_append, hlen]
        rfl

theorem heights_variables (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) : (A s).heights.length = (variablesOf p (N.scope s)).length := by
  rw [heights_length h _ s ts rfl hs, (h.scopeAs hs).1.binders, List.length_map]

end Lemma.Proofs.ValidRanking
