import Proofs.ValidDefinitionsPieces

/-! What the parts of numbering write of a definition (part 1b of `TreesValid`). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace Lemma.Proofs.ValidDefinitions

open Specification Arranging ir.program Valid
open TreesAccepted (bind_iff ok_inj loop_partial index_partial next_partial each_partial)

/-! ## The spots of a definition, in the order in which they are written -/

def bodySpots (f : Nat) (bodies : List ir.tree.Body) : List (Spot × List ir.tree.Term) :=
  bodies.zipIdx.map fun q => (.body f q.2, q.1.terms.val)

def parameterSpots (f x : Nat) (z : ir.tree.Parameter) : List (Spot × List ir.tree.Term) :=
  (z.default.toList.map fun e => (.default f x, e.val)) ++
    ((z.owner.toList.map fun e => (.owner f x, e.val)) ++
      z.predicates.val.zipIdx.map fun q => (.predicate f x q.2, q.1.condition.val))

def parametersSpots (f : Nat) (zs : List ir.tree.Parameter) : List (Spot × List ir.tree.Term) :=
  zs.zipIdx.flatMap fun q => parameterSpots f q.2 q.1

def spotList (f : Nat) (z : ir.tree.Definition) : List (Spot × List ir.tree.Term) :=
  bodySpots f z.bodies.val ++ (parametersSpots f z.parameters.val ++
    ((z.outlets.val.zipIdx.map fun q => (.result f q.2, q.1.body.val)) ++
      ((z.providers.val.zipIdx.map fun q => (.provider f q.2, q.1.term.val)) ++
        ((z.scales.val.zipIdx.map fun q => (.scale f q.2, q.1.term.val)) ++
          z.literals.val.zipIdx.map fun q => (.literal f q.2, q.1.terms.val)))))

theorem new_val {α : Type} : (alloc.vec.Vec.new α).val = [] := by simp

/-! ## Trees -/

/-- Pieces are written after terms. -/
structure Wrote (a b : alloc.vec.Vec Node) (bodies : Nat → Option ir.numbering.Placed)
    (literal : Nat → Nat → Option Usize) (ps : List Piece) : Prop where
  before : a.val <+: b.val
  chain : Chain b.val bodies literal a.val.length ps b.val.length

variable {bodies bodies' : Nat → Option ir.numbering.Placed}
  {literal : Nat → Nat → Option Usize} {ps qs : List Piece} {a b c : alloc.vec.Vec Node}

theorem Wrote.same (a : alloc.vec.Vec Node) : Wrote a a bodies literal [] :=
  ⟨List.prefix_refl _, .nil⟩

theorem Wrote.trans (h : Wrote a b bodies literal ps) (h' : Wrote b c bodies literal qs) :
    Wrote a c bodies literal (ps ++ qs) :=
  ⟨h.before.trans h'.before, (h.chain.later h'.before).append h'.chain⟩

theorem Wrote.known (h : Wrote a b bodies literal ps)
    (hb : ∀ b pl, bodies b = some pl → bodies' b = some pl) : Wrote a b bodies' literal ps :=
  ⟨h.before, h.chain.known hb fun _ _ _ h => h⟩

theorem write_prefix {terms : alloc.vec.Vec Node} {scope : Usize} {known : ir.numbering.Known}
    {tree : Slice ir.tree.Term} {w : ir.numbering.Written}
    (h : ir.numbering.write terms scope known tree = ok (some w)) : terms.val <+: w.terms.val :=
  (TreesAccepted.write_adds h).1

/-- A tree is written. -/
theorem write_wrote {terms : alloc.vec.Vec Node} {scope : Usize} {known : ir.numbering.Known}
    {tree : alloc.vec.Vec ir.tree.Term} {w : ir.numbering.Written}
    (h : ir.numbering.write terms scope known (alloc.vec.Vec.deref tree) = ok (some w))
    (hs : Small w.terms) (s : Spot) : ∃ g : Seg, g.key = (s, tree.val) ∧ g.scope = scope ∧
      g.root = w.place ∧ terms.val.length < w.terms.val.length ∧
      Wrote terms w.terms (knownBody known) (knownLiteral known) [.tree g] := by
  obtain ⟨hp, place, found, ht, hplace, -⟩ := write_tree h hs
  rw [deref_val] at ht hplace
  refine ⟨⟨s, scope, tree.val, terms.val.length, w.terms.val.length, place, found⟩, rfl, rfl,
    hplace.symm, tree_lt ht, hp, ?_⟩
  exact Chain.tree (ps := []) (g := ⟨s, scope, tree.val, terms.val.length, w.terms.val.length,
    place, found⟩) .nil ht

/-- A default or an owner. -/
def OptionAt (ps : List Piece) (s : Spot) (z : Option (alloc.vec.Vec ir.tree.Term))
    (y : Option Usize) : Prop :=
  (z = none ∧ y = none) ∨ ∃ e p, z = some e ∧ y = some p ∧ At ps s p

theorem OptionAt.left {s : Spot} {z : Option (alloc.vec.Vec ir.tree.Term)} {y : Option Usize}
    (h : OptionAt ps s z y) (qs : List Piece) : OptionAt (ps ++ qs) s z y := by
  rcases h with h | ⟨e, p, h1, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨e, p, h1, h2, h3.left qs⟩

theorem OptionAt.right {s : Spot} {z : Option (alloc.vec.Vec ir.tree.Term)} {y : Option Usize}
    (h : OptionAt qs s z y) (ps : List Piece) : OptionAt (ps ++ qs) s z y := by
  rcases h with h | ⟨e, p, h1, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨e, p, h1, h2, h3.right ps⟩

theorem write_default_prefix {terms : alloc.vec.Vec Node} {scope : Usize}
    {known : ir.numbering.Known} {x : Option (alloc.vec.Vec ir.tree.Term)}
    {w : ir.numbering.WrittenDefault}
    (h : ir.numbering.write_default terms scope known x = ok (some w)) :
    terms.val <+: w.terms.val :=
  (TreesAccepted.write_default_adds h).1

theorem write_default_wrote {terms : alloc.vec.Vec Node} {scope : Usize}
    {known : ir.numbering.Known} {x : Option (alloc.vec.Vec ir.tree.Term)}
    {w : ir.numbering.WrittenDefault}
    (h : ir.numbering.write_default terms scope known x = ok (some w)) (hs : Small w.terms)
    (s : Spot) : ∃ gs : List Seg, gs.map Seg.key = x.toList.map (fun e => (s, e.val)) ∧
      (∀ g ∈ gs, g.scope = scope) ∧
      Wrote terms w.terms (knownBody known) (knownLiteral known) (gs.map .tree) ∧
      OptionAt (gs.map .tree) s x w.place := by
  unfold ir.numbering.write_default at h
  cases x with
  | none =>
    simp only [Result.ok.injEq, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, by simp, .same _, .inl ⟨rfl, rfl⟩⟩
  | some e =>
    simp only [bind_iff] at h
    obtain ⟨o, ho, h⟩ := h
    cases o with
    | none => simp at h
    | some v =>
      simp only [Result.ok.injEq, Option.some.injEq] at h
      subst h
      obtain ⟨g, hk, hsc, hr, -, hw⟩ := write_wrote ho hs s
      refine ⟨[g], by simp [hk], by simpa using hsc, hw, .inr ⟨e, _, rfl, rfl, g, ?_, ?_, hr⟩⟩
      · simp [segs]
      · exact congrArg Prod.fst hk

/-! ## Lists of trees -/

/-- A loop that writes a tree for every element. -/
theorem each_wrote {α β ω : Type} (tree : Slice α) (step : Option ω → α → Result (Option ω))
    (terms : ω → alloc.vec.Vec Node) (known : ir.numbering.Known) (scope : Usize)
    (spot : Nat → Spot) (tm : α → alloc.vec.Vec ir.tree.Term) (out : ω → List β)
    (made : α → Usize → β) (R : ω → Prop) (hnone : ∀ a, step none a = ok none)
    (hstep : ∀ a w w', step (some w) a = ok (some w') → ∃ o,
      ir.numbering.write (terms w) scope known (alloc.vec.Vec.deref (tm a)) = ok (some o) ∧
      terms w' = o.terms ∧ (Small o.terms → (terms w).val.length < o.terms.val.length → R w →
        R w' ∧ out w' = out w ++ [made a o.place])) {w r : ω}
    (h : loop (fun (w, i) => if i < Slice.len tree then do
        let a ← Slice.index_usize tree i
        let w1 ← step w a
        let i1 ← i + 1#usize
        ok (cont (w1, i1)) else ok (done w)) (some w, 0#usize) = ok (some r)) :
    (terms w).val <+: (terms r).val ∧ (Small (terms r) → ∃ gs : List Seg,
      gs.map Seg.key = tree.val.zipIdx.map (fun q => (spot q.2, (tm q.1).val)) ∧
      (∀ g ∈ gs, g.scope = scope) ∧
      Wrote (terms w) (terms r) (knownBody known) (knownLiteral known) (gs.map .tree) ∧
      (R w → R r ∧ out r = out w ++ List.zipWith made tree.val (gs.map Seg.root))) := by
  have := each_partial tree step
    (fun i v => (terms w).val <+: (terms v).val ∧ (Small (terms v) → ∃ gs : List Seg,
      gs.map Seg.key = (tree.val.take i).zipIdx.map (fun q => (spot q.2, (tm q.1).val)) ∧
      (∀ g ∈ gs, g.scope = scope) ∧
      Wrote (terms w) (terms v) (knownBody known) (knownLiteral known) (gs.map .tree) ∧
      (R w → R v ∧ out v = out w ++ List.zipWith made (tree.val.take i) (gs.map Seg.root)))) hnone
    (fun i a v v' ha hi hv => by
      obtain ⟨o, ho, ht, hout⟩ := hstep a v v' hv
      have hp := write_prefix ho
      refine ⟨ht ▸ hi.1.trans hp, fun hs => ?_⟩
      rw [ht] at hs
      obtain ⟨gs, hk, hsc, hw, hgs⟩ := hi.2 (small_before hp hs)
      obtain ⟨g, hgk, hgs', hgr, hlt, hgw⟩ := write_wrote ho hs (spot i)
      have hlen : (tree.val.take i).length = gs.length := by
        have := congrArg List.length hk
        simpa using this.symm
      refine ⟨gs ++ [g], ?_, ?_, ?_, fun hR => ?_⟩
      · rw [take_zip ha]
        simp [hk, hgk]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hsc x hx
        · rw [List.mem_singleton.mp hx]; exact hgs'
      · rw [List.map_append, ht]
        exact hw.trans hgw
      · obtain ⟨hRv, hgs⟩ := hgs hR
        obtain ⟨hR', hout⟩ := hout hs hlt hRv
        refine ⟨hR', ?_⟩
        rw [hout, hgs, take_next ha, List.map_append, List.zipWith_append (by simp [hlen])]
        simp [hgr])
    (fun v hv => by
      obtain rfl := Option.some.inj hv
      exact ⟨List.prefix_refl _, fun _ => ⟨[], by simp, by simp, .same _, fun hR => ⟨hR, by simp⟩⟩⟩) h
  rwa [List.take_length] at this

/-- What is made of an element with the root of its tree. -/
theorem zip_at {α β : Type} {list : List α} {gs : List Seg} {spot : Nat → Spot}
    {tm : α → alloc.vec.Vec ir.tree.Term} {made : α → Usize → β}
    (hk : gs.map Seg.key = list.zipIdx.map (fun q => (spot q.2, (tm q.1).val))) :
    (List.zipWith made list (gs.map Seg.root)).length = list.length ∧
    ∀ (c : Nat) x y, list[c]? = some x →
      (List.zipWith made list (gs.map Seg.root))[c]? = some y →
      ∃ e, y = made x e ∧ At (gs.map .tree) (spot c) e := by
  have hlen : list.length = gs.length := by
    have := congrArg List.length hk
    simpa using this.symm
  refine ⟨by simp [hlen], fun c x y hx hy => ?_⟩
  have hc := (List.getElem?_eq_some_iff.mp hx).1
  have hg : gs[c]? = some gs[c] := List.getElem?_eq_getElem (by omega)
  have hkc := congrArg (·[c]?) hk
  simp only [List.getElem?_map, hg, List.getElem?_zipIdx, hx, Option.map_some] at hkc
  simp only [List.getElem?_zipWith, hx, List.getElem?_map, hg, Option.map_some,
    Option.some.injEq] at hy
  refine ⟨gs[c].root, hy.symm, gs[c], ?_, ?_, rfl⟩
  · rw [segs_trees]
    exact List.getElem_mem _
  · have := congrArg Prod.fst (Option.some.inj hkc)
    simpa [Seg.key] using this

theorem write_predicates_wrote {terms : alloc.vec.Vec Node} {scope : Usize}
    {known : ir.numbering.Known} {list : alloc.vec.Vec ir.tree.Predicate}
    {w : ir.numbering.WrittenPredicates}
    (h : ir.numbering.write_predicates terms scope known (alloc.vec.Vec.deref list) = ok (some w))
    (hs : Small w.terms) (f x : Nat) : ∃ gs : List Seg,
      gs.map Seg.key = list.val.zipIdx.map (fun q => (.predicate f x q.2, q.1.condition.val)) ∧
      (∀ g ∈ gs, g.scope = scope) ∧
      Wrote terms w.terms (knownBody known) (knownLiteral known) (gs.map .tree) ∧
      w.predicates.val.length = list.val.length ∧ ∀ (c : Nat) a b, list.val[c]? = some a →
        w.predicates.val[c]? = some b → b.message = a.message ∧
          At (gs.map .tree) (.predicate f x c) b.condition := by
  obtain ⟨-, h⟩ := each_wrote (alloc.vec.Vec.deref list) (fun w c => ir.numbering.then_predicate w scope
    { bodies := known.bodies, literals := known.literals } c) (·.terms) known scope
    (.predicate f x ·) (·.condition) (·.predicates.val) (fun a e => ⟨e, a.message⟩) (fun _ => True)
    (fun _ => rfl) (fun c v v' hv => by
      simp only [ir.numbering.then_predicate, ir.numbering.write_predicate, bind_iff] at hv
      obtain ⟨o, ho, hv⟩ := hv
      cases o with
      | none => simp at hv
      | some x =>
        simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
        obtain ⟨_, hp, rfl⟩ := hv
        exact ⟨x, ho, rfl, fun _ _ _ => ⟨trivial, pushed_eq hp⟩⟩) h
  obtain ⟨gs, hk, hsc, hw, hout⟩ := h hs
  have hout := (hout trivial).2
  rw [deref_val] at hk hout
  obtain ⟨h1, h2⟩ := zip_at (made := fun (a : ir.tree.Predicate) e => Predicate.mk e a.message) hk
  simp only [new_val, List.nil_append] at hout
  rw [← hout] at h1 h2
  refine ⟨gs, hk, hsc, hw, h1, fun c a b ha hb => ?_⟩
  obtain ⟨e, rfl, he⟩ := h2 c a b ha hb
  exact ⟨rfl, he⟩

theorem write_providers_wrote {terms : alloc.vec.Vec Node} {scope : Usize}
    {known : ir.numbering.Known} {list : alloc.vec.Vec ir.tree.Provider}
    {w : ir.numbering.WrittenProviders}
    (h : ir.numbering.write_providers terms scope known (alloc.vec.Vec.deref list) = ok (some w))
    (hs : Small w.terms) (f : Nat) : ∃ gs : List Seg,
      gs.map Seg.key = list.val.zipIdx.map (fun q => (.provider f q.2, q.1.term.val)) ∧
      (∀ g ∈ gs, g.scope = scope) ∧
      Wrote terms w.terms (knownBody known) (knownLiteral known) (gs.map .tree) ∧
      w.providers.val.length = list.val.length ∧ ∀ (c : Nat) a b, list.val[c]? = some a →
        w.providers.val[c]? = some b → b.implicit = a.implicit ∧
          At (gs.map .tree) (.provider f c) b.term := by
  obtain ⟨-, h⟩ := each_wrote (alloc.vec.Vec.deref list) (fun w c => ir.numbering.then_provider w scope
    { bodies := known.bodies, literals := known.literals } c) (·.terms) known scope
    (.provider f ·) (·.term) (·.providers.val) (fun a e => ⟨a.implicit, e⟩) (fun _ => True)
    (fun _ => rfl) (fun c v v' hv => by
      simp only [ir.numbering.then_provider, ir.numbering.write_provider, bind_iff] at hv
      obtain ⟨o, ho, hv⟩ := hv
      cases o with
      | none => simp at hv
      | some x =>
        simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
        obtain ⟨_, hp, rfl⟩ := hv
        exact ⟨x, ho, rfl, fun _ _ _ => ⟨trivial, pushed_eq hp⟩⟩) h
  obtain ⟨gs, hk, hsc, hw, hout⟩ := h hs
  have hout := (hout trivial).2
  rw [deref_val] at hk hout
  obtain ⟨h1, h2⟩ := zip_at (made := fun (a : ir.tree.Provider) e => Provider.mk a.implicit e) hk
  simp only [new_val, List.nil_append] at hout
  rw [← hout] at h1 h2
  refine ⟨gs, hk, hsc, hw, h1, fun c a b ha hb => ?_⟩
  obtain ⟨e, rfl, he⟩ := h2 c a b ha hb
  exact ⟨rfl, he⟩

theorem write_literals_wrote {terms : alloc.vec.Vec Node} {site : ir.numbering.Site}
    {list : alloc.vec.Vec ir.tree.Literal} {w : ir.numbering.WrittenLiterals}
    (h : ir.numbering.write_literals terms site (alloc.vec.Vec.deref list) = ok (some w))
    (hs : Small w.terms) (f : Nat) : ∃ gs : List Seg,
      gs.map Seg.key = list.val.zipIdx.map (fun q => (.literal f q.2, q.1.terms.val)) ∧
      (∀ g ∈ gs, g.scope = site.scope) ∧
      Wrote terms w.terms (knownBody site.known) (knownLiteral site.known) (gs.map .tree) ∧
      w.places.val.length = list.val.length ∧ ∀ (c : Nat) a b, list.val[c]? = some a →
        w.places.val[c]? = some b → At (gs.map .tree) (.literal f c) b := by
  obtain ⟨-, h⟩ := each_wrote (alloc.vec.Vec.deref list) (fun w c => ir.numbering.then_literal w
    { definition := site.definition, scope := site.scope,
      known := { bodies := site.known.bodies, literals := site.known.literals } } c) (·.terms)
    site.known site.scope (.literal f ·) (·.terms) (·.places.val) (fun _ e => e) (fun _ => True)
    (fun _ => rfl) (fun c v v' hv => by
      simp only [ir.numbering.then_literal, ir.numbering.write_literal, bind_iff] at hv
      obtain ⟨o, ho, hv⟩ := hv
      cases o with
      | none => simp at hv
      | some x =>
        simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
        obtain ⟨_, hp, rfl⟩ := hv
        exact ⟨x, ho, rfl, fun _ _ _ => ⟨trivial, pushed_eq hp⟩⟩) h
  obtain ⟨gs, hk, hsc, hw, hout⟩ := h hs
  have hout := (hout trivial).2
  rw [deref_val] at hk hout
  obtain ⟨h1, h2⟩ := zip_at (made := fun (_ : ir.tree.Literal) (e : Usize) => e) hk
  simp only [new_val, List.nil_append] at hout
  rw [← hout] at h1 h2
  refine ⟨gs, hk, hsc, hw, h1, fun c a b ha hb => ?_⟩
  obtain ⟨e, rfl, he⟩ := h2 c a b ha hb
  exact he

theorem write_outlets_wrote {v w : ir.numbering.Writing} {site : ir.numbering.Site}
    {list : alloc.vec.Vec ir.tree.Outlet}
    (h : ir.numbering.write_outlets (some v) site (alloc.vec.Vec.deref list) = ok (some w))
    (hs : Small w.terms) (f : Nat) : w.scopes = v.scopes ∧ w.«variables» = v.«variables» ∧
      w.parameters = v.parameters ∧ (v.outlets.val = [] → ∃ gs : List Seg,
      gs.map Seg.key = list.val.zipIdx.map (fun q => (.result f q.2, q.1.body.val)) ∧
      (∀ g ∈ gs, g.scope = site.scope) ∧
      Wrote v.terms w.terms (knownBody site.known) (knownLiteral site.known) (gs.map .tree) ∧
      w.outlets.val.length = list.val.length ∧ ∀ (c : Nat) a b, list.val[c]? = some a →
        w.outlets.val[c]? = some b → b.label = a.label ∧ b.declared = a.declared ∧
          At (gs.map .tree) (.result f c) b.body) := by
  obtain ⟨-, h⟩ := each_wrote (alloc.vec.Vec.deref list) (fun w c => ir.numbering.then_outlet w
    { definition := site.definition, scope := site.scope,
      known := { bodies := site.known.bodies, literals := site.known.literals } } c) (·.terms)
    site.known site.scope (.result f ·) (·.body) (·.outlets.val)
    (fun a e => ⟨a.label, a.declared, e⟩)
    (fun x => x.scopes = v.scopes ∧ x.«variables» = v.«variables» ∧ x.parameters = v.parameters)
    (fun _ => rfl) (fun c v v' hv => by
      simp only [ir.numbering.then_outlet, ir.numbering.write_outlet, bind_iff] at hv
      obtain ⟨o, ho, hv⟩ := hv
      cases o with
      | none => simp at hv
      | some x =>
        simp only [ty_clone, bind_iff, Result.ok.injEq, Option.some.injEq] at hv
        obtain ⟨_, rfl, _, hp, rfl⟩ := hv
        exact ⟨x, ho, rfl, fun _ _ hR => ⟨hR, pushed_eq hp⟩⟩) h
  obtain ⟨gs, hk, hsc, hw, hout⟩ := h hs
  obtain ⟨⟨hR1, hR2, hR3⟩, hout⟩ := hout ⟨rfl, rfl, rfl⟩
  rw [deref_val] at hk hout
  obtain ⟨h1, h2⟩ := zip_at
    (made := fun (a : ir.tree.Outlet) e => Outlet.mk a.label a.declared e) hk
  refine ⟨hR1, hR2, hR3, fun hv => ?_⟩
  rw [hv, List.nil_append] at hout
  rw [← hout] at h1 h2
  refine ⟨gs, hk, hsc, hw, h1, fun c a b ha hb => ?_⟩
  obtain ⟨e, rfl, he⟩ := h2 c a b ha hb
  exact ⟨rfl, rfl, he⟩

/-- The scales: there are no more than terms, so none is left out. -/
theorem write_scales_wrote {v w : ir.numbering.WrittenScales} {site : ir.numbering.Site}
    {list : alloc.vec.Vec ir.tree.DefinedScale}
    (h : ir.numbering.write_scales v site (alloc.vec.Vec.deref list) = ok (some w))
    (hs : Small w.terms) (f : Nat) : ∃ gs : List Seg,
      gs.map Seg.key = list.val.zipIdx.map (fun q => (.scale f q.2, q.1.term.val)) ∧
      (∀ g ∈ gs, g.scope = site.scope) ∧
      Wrote v.terms w.terms (knownBody site.known) (knownLiteral site.known) (gs.map .tree) ∧
      (v.scales.val.length ≤ v.terms.val.length → w.scales.val.length ≤ w.terms.val.length ∧
        ∃ es : List ir.numbering.GivenScale, w.scales.val = v.scales.val ++ es ∧
        es.length = list.val.length ∧ ∀ (c : Nat) a b, list.val[c]? = some a → es[c]? = some b →
        ∃ e, b = ⟨site.definition, a.family, a.unit, e⟩ ∧ At (gs.map .tree) (.scale f c) e) := by
  obtain ⟨-, h⟩ := each_wrote (alloc.vec.Vec.deref list) (fun w c => ir.numbering.then_scale w
    { definition := site.definition, scope := site.scope,
      known := { bodies := site.known.bodies, literals := site.known.literals } } c) (·.terms)
    site.known site.scope (.scale f ·) (·.term) (·.scales.val)
    (fun a e => (⟨site.definition, a.family, a.unit, e⟩ : ir.numbering.GivenScale))
    (fun x => x.scales.val.length ≤ x.terms.val.length)
    (fun _ => rfl) (fun c v v' hv => by
      simp only [ir.numbering.then_scale, ir.numbering.write_scale, bind_iff] at hv
      obtain ⟨o, ho, hv⟩ := hv
      cases o with
      | none => simp at hv
      | some x =>
        simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
        obtain ⟨_, hp, rfl⟩ := hv
        refine ⟨x, ho, rfl, fun hsm hlt hR => ?_⟩
        have hp := added_eq hp
        have hsm : x.terms.val.length ≤ planning.sizes.SIZE.val := hsm
        rw [ite_eq_left (by simp only [planning.sizes.SIZE, ir.numbering.ROOM] at *; scalar_tac)] at hp
        refine ⟨?_, hp⟩
        simp only [hp, List.length_append, List.length_singleton]
        omega) h
  obtain ⟨gs, hk, hsc, hw, hout⟩ := h hs
  rw [deref_val] at hk
  simp only [deref_val] at hout
  obtain ⟨h1, h2⟩ := zip_at (made := fun (a : ir.tree.DefinedScale) e =>
    (⟨site.definition, a.family, a.unit, e⟩ : ir.numbering.GivenScale)) hk
  refine ⟨gs, hk, hsc, hw, fun hv => ?_⟩
  obtain ⟨hR, hout⟩ := hout hv
  exact ⟨hR, _, hout, h1, h2⟩

/-! ## Parameters -/

/-- A parameter is written, with what is known of its scopes and its trees. -/
structure ParamOk (E : Prop) (terms : List Node) (scopes : List Scope) (binders : List (alloc.vec.Vec Variable))
    (ps : List Piece) (f : Usize) (x : Nat) (scope : Usize) (z : ir.tree.Parameter) (y : Parameter) :
    Prop where
  label : y.label = z.label
  declared : y.declared = z.declared
  own : ∃ k : Usize, k.val = x ∧ terms[y.term.val]? = some ⟨scope, z.declared, .Parameter k⟩
  asked : ∃ k : Usize, k.val = x ∧ terms[y.given.val]? = some ⟨scope, z.declared, .Given k⟩
  default : OptionAt ps (.default f.val x) z.default y.default
  owner : OptionAt ps (.owner f.val x) z.owner y.owner
  predicates : y.predicates.val.length = z.predicates.val.length ∧
    ∀ (c : Nat) a b, z.predicates.val[c]? = some a → y.predicates.val[c]? = some b →
      b.message = a.message ∧ At ps (.predicate f.val x c) b.condition
  scope : scopes.length ≤ planning.sizes.SIZE.val →
    ∃ k : Usize, k.val = x ∧ scopes[y.scope.val]? = some (.Predicate f k)
  binders : E → scopes.length ≤ planning.sizes.SIZE.val → ∃ vs, binders[y.scope.val]? = some vs ∧ vs.val = [⟨z.declared⟩]

theorem ParamOk.later {E : Prop} {terms terms' : List Node} {scopes scopes' : List Scope}
    {binders binders' : List (alloc.vec.Vec Variable)} {f scope : Usize} {x : Nat}
    {z : ir.tree.Parameter} {y : Parameter} (h : ParamOk E terms scopes binders ps f x scope z y)
    (h1 : terms <+: terms') (h2 : scopes <+: scopes') (h3 : binders <+: binders') (qs : List Piece) :
    ParamOk E terms' scopes' binders' (ps ++ qs) f x scope z y where
  label := h.label
  declared := h.declared
  own := by obtain ⟨k, hk, h⟩ := h.own; exact ⟨k, hk, at_prefix h1 h⟩
  asked := by obtain ⟨k, hk, h⟩ := h.asked; exact ⟨k, hk, at_prefix h1 h⟩
  default := h.default.left qs
  owner := h.owner.left qs
  predicates := ⟨h.predicates.1, fun c a b ha hb =>
    ⟨(h.predicates.2 c a b ha hb).1, (h.predicates.2 c a b ha hb).2.left qs⟩⟩
  scope := fun hs => by
    obtain ⟨k, hk, h⟩ := h.scope (h2.length_le.trans hs)
    exact ⟨k, hk, at_prefix h2 h⟩
  binders := fun hE hs => by
    obtain ⟨vs, h, hv⟩ := h.binders hE (h2.length_le.trans hs)
    exact ⟨vs, at_prefix h3 h, hv⟩

theorem ParamOk.right {E : Prop} {terms : List Node} {scopes : List Scope}
    {binders : List (alloc.vec.Vec Variable)} {f scope : Usize} {x : Nat}
    {z : ir.tree.Parameter} {y : Parameter} (h : ParamOk E terms scopes binders qs f x scope z y)
    (ps : List Piece) : ParamOk E terms scopes binders (ps ++ qs) f x scope z y where
  label := h.label
  declared := h.declared
  own := h.own
  asked := h.asked
  default := h.default.right ps
  owner := h.owner.right ps
  predicates := ⟨h.predicates.1, fun c a b ha hb =>
    ⟨(h.predicates.2 c a b ha hb).1, (h.predicates.2 c a b ha hb).2.right ps⟩⟩
  scope := h.scope
  binders := h.binders

/-- The spot is none of a body, a provider or a predicate. -/
def Plain (s : Spot) : Prop := s.isBody = false ∧ s.isProvider = false ∧ ∀ f x c, s ≠ .predicate f x c

/-- What is written of parameters. -/
structure Params (E : Prop) (bodies : Nat → Option ir.numbering.Placed) (literal : Nat → Nat → Option Usize)
    (f scope : Usize) (start : ir.numbering.Writing) (list : List ir.tree.Parameter) (i : Nat)
    (v : ir.numbering.Writing) (ps : List Piece) : Prop where
  wrote : Wrote start.terms v.terms bodies literal ps
  keys : (segs ps).map Seg.key = parametersSpots f.val (list.take i)
  outlets : v.outlets = start.outlets
  length : v.parameters.val.length = i
  scopes : start.scopes.val <+: v.scopes.val
  binders : start.«variables».val <+: v.«variables».val
  count : v.scopes.val.length ≤ planning.sizes.SIZE.val →
    v.scopes.val.length = start.scopes.val.length + i
  others : ∀ (σ : Nat) e d, start.scopes.val.length ≤ σ → v.scopes.val[σ]? ≠ some (.Body e d)
  each : ∀ (x : Nat) a b, list[x]? = some a → v.parameters.val[x]? = some b →
    ParamOk E v.terms.val v.scopes.val v.«variables».val ps f x scope a b
  placed : ∀ g ∈ segs ps, (∃ (x c : Nat) (b : Parameter), g.spot = .predicate f.val x c ∧
    v.parameters.val[x]? = some b ∧ g.scope = b.scope) ∨ (Plain g.spot ∧ g.scope = scope)
  pairs : ∀ o o', Piece.pair o o' ∈ ps → ∃ (x : Nat) (b : Parameter),
    v.parameters.val[x]? = some b ∧ b.term = o ∧ b.given = o'

theorem variables_of_eq {declared : Ty} {v : alloc.vec.Vec Variable}
    (h : ir.numbering.variables_of declared = ok v) : v.val = [⟨declared⟩] := by
  unfold ir.numbering.variables_of at h
  simp only [ty_clone, bind_ok] at h
  simpa using pushed_eq h

theorem write_parameter_wrote {E : Prop} {w w' : ir.numbering.Writing} {site : ir.numbering.Site}
    {z : ir.tree.Parameter} (h : ir.numbering.write_parameter w site z = ok (some w'))
    (hlen : E → w.scopes.val.length = w.«variables».val.length) :
    w.terms.val <+: w'.terms.val ∧ w.scopes.val <+: w'.scopes.val ∧
      w.«variables».val <+: w'.«variables».val ∧
      (E → w'.scopes.val.length = w'.«variables».val.length) ∧
      (Small w'.terms → ∃ qs y,
        w'.parameters.val = w.parameters.val ++ [y] ∧ w'.outlets = w.outlets ∧
        (w'.scopes.val = w.scopes.val ++
            [.Predicate site.definition (alloc.vec.Vec.len w.parameters)] ∨
          (w'.scopes.val = w.scopes.val ∧ planning.sizes.SIZE.val < w.scopes.val.length)) ∧
        Wrote w.terms w'.terms (knownBody site.known) (knownLiteral site.known) qs ∧
        (segs qs).map Seg.key =
          parameterSpots site.definition.val w.parameters.val.length z ∧
        ParamOk E w'.terms.val w'.scopes.val w'.«variables».val qs site.definition
          w.parameters.val.length site.scope z y ∧
        (∀ g ∈ segs qs, (∃ c, g.spot = .predicate site.definition.val w.parameters.val.length c ∧
          g.scope = y.scope) ∨ (Plain g.spot ∧ g.scope = site.scope)) ∧
        ∀ o o', Piece.pair o o' ∈ qs → y.term = o ∧ y.given = o') := by
  simp only [ir.numbering.write_parameter, bind_iff] at h
  obtain ⟨n, hn, g, hg, o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some r =>
    simp only [ty_clone, bind_iff, Result.ok.injEq, Option.some.injEq] at h
    obtain ⟨_, rfl, sc, hsc, vs, hvs, vars, hvars, pars, hpars, rfl⟩ := h
    simp only
    obtain ⟨hn1, hn2⟩ := push_eq hn
    obtain ⟨hg1, hg2⟩ := push_eq hg
    have hp3 := (TreesAccepted.write_rules_adds ho).1
    have hp1 := added_prefix hn2
    have hp2 := added_prefix hg2
    refine ⟨hp1.trans (hp2.trans hp3), added_prefix hsc, added_prefix hvars,
      (fun hE => added_length hsc hvars (hlen hE)), fun hs => ?_⟩
    have hs2 : Small g.terms := small_before hp3 hs
    have hs1 : Small n.terms := small_before hp2 hs2
    have e1 := added_small hn2 hs1
    have e2 := added_small hg2 hs2
    have e3 : sc.val = w.scopes.val ++
          [.Predicate site.definition (alloc.vec.Vec.len w.parameters)] ∨
        (sc.val = w.scopes.val ∧ planning.sizes.SIZE.val < w.scopes.val.length) := by
      rw [added_eq hsc]
      split
      · exact .inl rfl
      · next hc =>
        refine .inr ⟨rfl, ?_⟩
        simp only [planning.sizes.SIZE, ir.numbering.ROOM] at *
        scalar_tac
    have e4 := fun (hE : E) (hss : sc.val.length ≤ planning.sizes.SIZE.val) =>
      added_small hvars (by rw [← added_length hsc hvars (hlen hE)]; exact hss)
    have e5 := pushed_eq hpars
    have e6 := variables_of_eq hvs
    simp only [ir.numbering.write_rules, bind_iff] at ho
    obtain ⟨od, hod, ho⟩ := ho
    cases od with
    | none => simp at ho
    | some d =>
      simp only [ir.numbering.write_owner, bind_iff] at ho
      obtain ⟨oo, hoo, ho⟩ := ho
      cases oo with
      | none => simp at ho
      | some ow =>
        simp only [bind_iff] at ho
        obtain ⟨op, hop, ho⟩ := ho
        cases op with
        | none => simp at ho
        | some p =>
          simp only [Result.ok.injEq, Option.some.injEq] at ho
          subst ho
          simp only at hs hp3 ⊢
          have hpp := (TreesAccepted.write_predicates_adds hop).1
          have hpo := write_default_prefix hoo
          have hso : Small ow.terms := small_before hpp hs
          have hsd : Small d.terms := small_before hpo hso
          obtain ⟨gs1, k1, c1, w1, a1⟩ := write_default_wrote hod hsd
            (.default site.definition.val w.parameters.val.length)
          obtain ⟨gs2, k2, c2, w2, a2⟩ := write_default_wrote hoo hso
            (.owner site.definition.val w.parameters.val.length)
          obtain ⟨gs3, k3, c3, w3, l3, a3⟩ := write_predicates_wrote hop hs
            site.definition.val w.parameters.val.length
          have hw0 : Wrote w.terms g.terms (knownBody site.known) (knownLiteral site.known)
              [.pair n.place g.place] := by
            refine ⟨hp1.trans hp2, ?_⟩
            have hl1 : n.terms.val.length = w.terms.val.length + 1 := by simp [e1]
            have hl2 : g.terms.val.length = n.place.val + 2 := by simp [e2, hl1, hn1]
            rw [hl2]
            refine Chain.pair (ps := []) (scope := site.scope) (ty := z.declared)
              (k := alloc.vec.Vec.len w.parameters) ?_ ?_ ?_ ?_
            · rw [hn1]; exact .nil
            · rw [hn1]
              refine at_prefix hp2 ?_
              rw [e1]; simp
            · rw [hg1, hl1, hn1]
            · rw [hg1, e2]; simp
          have hg0 : n.terms.val[n.place.val]? =
              some ⟨site.scope, z.declared, .Parameter (alloc.vec.Vec.len w.parameters)⟩ := by
            rw [e1, hn1]; simp
          have hg1' : g.terms.val[g.place.val]? =
              some ⟨site.scope, z.declared, .Given (alloc.vec.Vec.len w.parameters)⟩ := by
            rw [e2, hg1]; simp
          refine ⟨[.pair n.place g.place] ++ (gs1.map .tree ++ (gs2.map .tree ++ gs3.map .tree)),
            _, e5, trivial, e3, hw0.trans (w1.trans (w2.trans w3)), ?_, ?_, ?_, ?_⟩
          · rw [segs_append, segs_append, segs_append, segs_trees, segs_trees, segs_trees, segs_pair]
            simp only [List.nil_append, List.map_append, k1, k2, k3]
            rfl
          · refine ParamOk.right ?_ _
            exact {
              label := rfl
              declared := rfl
              own := ⟨_, by simp, at_prefix (hp2.trans hp3) hg0⟩
              asked := ⟨_, by simp, at_prefix hp3 hg1'⟩
              default := a1.left _
              owner := (a2.left _).right _
              predicates := ⟨l3, fun c a b ha hb =>
                ⟨(a3 c a b ha hb).1, ((a3 c a b ha hb).2.right _).right _⟩⟩
              scope := fun hss =>
                ⟨alloc.vec.Vec.len w.parameters, by simp, by rw [added_small hsc hss]; simp⟩
              binders := fun hE hss => ⟨vs, by rw [e4 hE hss]; simp [hlen hE], e6⟩ }
          · intro x hx
            rw [segs_append, segs_append, segs_append, segs_trees, segs_trees, segs_trees,
              segs_pair, List.nil_append] at hx
            have key : ∀ {gs : List Seg} {l : List (Spot × List ir.tree.Term)},
                gs.map Seg.key = l → x ∈ gs → ∃ q ∈ l, x.spot = q.1 := by
              intro gs l hl hm
              exact ⟨x.key, by rw [← hl]; exact List.mem_map_of_mem hm, rfl⟩
            rcases List.mem_append.mp hx with hx | hx
            · obtain ⟨q, hq, hs⟩ := key k1 hx
              obtain ⟨e, -, rfl⟩ := List.mem_map.mp hq
              exact .inr ⟨by rw [hs]; exact ⟨rfl, rfl, (fun _ _ _ => by simp)⟩, c1 x hx⟩
            · rcases List.mem_append.mp hx with hx | hx
              · obtain ⟨q, hq, hs⟩ := key k2 hx
                obtain ⟨e, -, rfl⟩ := List.mem_map.mp hq
                exact .inr ⟨by rw [hs]; exact ⟨rfl, rfl, fun _ _ _ => by simp⟩, c2 x hx⟩
              · obtain ⟨q, hq, hs⟩ := key k3 hx
                obtain ⟨e, -, rfl⟩ := List.mem_map.mp hq
                exact .inl ⟨e.2, hs, c3 x hx⟩
          · intro o o' hm
            rcases List.mem_append.mp hm with hm | hm
            · obtain ⟨rfl, rfl⟩ := Piece.pair.inj (List.mem_singleton.mp hm)
              exact ⟨rfl, rfl⟩
            · simp at hm

theorem write_parameters_wrote {E : Prop} {w w' : ir.numbering.Writing} {site : ir.numbering.Site}
    {list : alloc.vec.Vec ir.tree.Parameter}
    (h : ir.numbering.write_parameters w site (alloc.vec.Vec.deref list) = ok (some w'))
    (hlen : E → w.scopes.val.length = w.«variables».val.length) (hp : w.parameters.val = []) :
    w.terms.val <+: w'.terms.val ∧ w.scopes.val <+: w'.scopes.val ∧
      (E → w'.scopes.val.length = w'.«variables».val.length) ∧
      (Small w'.terms → ∃ ps,
        Params E (knownBody site.known) (knownLiteral site.known) site.definition site.scope w
          list.val list.val.length w' ps) := by
  have := each_partial (alloc.vec.Vec.deref list) (fun w c => ir.numbering.then_parameter w
    { definition := site.definition, scope := site.scope,
      known := { bodies := site.known.bodies, literals := site.known.literals } } c)
    (fun i v => w.terms.val <+: v.terms.val ∧ w.scopes.val <+: v.scopes.val ∧
      (E → v.scopes.val.length = v.«variables».val.length) ∧
      (Small v.terms → ∃ ps,
        Params E (knownBody site.known) (knownLiteral site.known) site.definition site.scope w
          list.val i v ps)) (fun _ => rfl)
    (fun i z v v' hz hi hv => by
      rw [deref_val] at hz
      obtain ⟨h1, h2, h3, h4⟩ := hi
      obtain ⟨k1, k2, k3, k4, k5⟩ := write_parameter_wrote hv h3
      refine ⟨h1.trans k1, h2.trans k2, k4, fun hs => ?_⟩
      obtain ⟨ps, hps⟩ := h4 (small_before k1 hs)
      obtain ⟨qs, y, e1, e2, e3, e4, e5, e6, e7, e8⟩ := k5 hs
      rw [hps.length] at e5 e6 e7
      have old : ∀ {x : Nat} {b : Parameter}, v.parameters.val[x]? = some b →
          v'.parameters.val[x]? = some b := fun hb =>
        at_prefix (by rw [e1]; exact List.prefix_append _ _) hb
      have new : v'.parameters.val[i]? = some y := by rw [e1]; simp [hps.length]
      refine ⟨ps ++ qs, ?_⟩
      exact {
        wrote := hps.wrote.trans e4
        keys := by
          rw [segs_append, List.map_append, hps.keys, e5]
          unfold parametersSpots
          rw [take_zip hz, List.flatMap_append]
          simp
        outlets := e2.trans hps.outlets
        length := by rw [e1]; simp [hps.length]
        scopes := hps.scopes.trans k2
        binders := hps.binders.trans k3
        count := by
          intro hss
          have := hps.count (k2.length_le.trans hss)
          rcases e3 with e3 | ⟨e3, hbig⟩
          · rw [e3]
            simp
            omega
          · rw [e3] at hss
            omega
        others := by
          intro σ e d hσ hb
          rcases e3 with e3 | ⟨e3, -⟩
          · rw [e3] at hb
            rcases snoc_cases rfl hb with ⟨_, hb⟩ | ⟨_, hb⟩
            · exact hps.others σ e d hσ hb
            · simp at hb
          · rw [e3] at hb
            exact hps.others σ e d hσ hb
        each := by
          intro x a b ha hb
          rw [e1] at hb
          rcases snoc_cases hps.length hb with ⟨_, hb⟩ | ⟨rfl, rfl⟩
          · exact (hps.each x a b ha hb).later k1 k2 k3 qs
          · rw [hz] at ha
            obtain rfl := Option.some.inj ha
            exact e6.right ps
        placed := by
          intro g hg
          rw [segs_append] at hg
          rcases List.mem_append.mp hg with hg | hg
          · rcases hps.placed g hg with ⟨x, c, b, hx, hb, hsc⟩ | h
            · exact .inl ⟨x, c, b, hx, old hb, hsc⟩
            · exact .inr h
          · rcases e7 g hg with ⟨c, hx, hsc⟩ | h
            · exact .inl ⟨i, c, y, hx, new, hsc⟩
            · exact .inr h
        pairs := by
          intro o o' ho
          rcases List.mem_append.mp ho with ho | ho
          · obtain ⟨x, b, hb, h⟩ := hps.pairs o o' ho
            exact ⟨x, b, old hb, h⟩
          · exact ⟨i, y, new, e8 o o' ho⟩ })
    (fun v hv => by
      obtain rfl := Option.some.inj hv
      refine ⟨List.prefix_refl _, List.prefix_refl _, hlen, fun _ => ⟨[], ?_⟩⟩
      exact {
        wrote := .same _
        keys := by simp [segs, parametersSpots]
        outlets := rfl
        length := by simp [hp]
        scopes := List.prefix_refl _
        binders := List.prefix_refl _
        count := by simp
        others := by
          intro σ e d hσ hb
          have := (List.getElem?_eq_some_iff.mp hb).1
          omega
        each := by intro x a b _ hb; simp [hp] at hb
        placed := by simp [segs]
        pairs := by simp }) h
  rwa [deref_val] at this

/-! ## Bodies -/

/-- What is written of the bodies of a definition. -/
structure Placing (literal : Nat → Nat → Option Usize) (f : Nat) (first : Usize) (count : Nat)
    (start : alloc.vec.Vec Node) (list : List ir.tree.Body) (i : Nat)
    (w : ir.numbering.WrittenBodies) (ps : List Piece) : Prop where
  wrote : Wrote start w.terms (fun b => w.bodies.val[b]?) literal ps
  keys : (segs ps).map Seg.key = bodySpots f (list.take i)
  length : w.bodies.val.length = i
  pairs : ∀ o o', Piece.pair o o' ∉ ps
  each : ∀ (b : Nat) pl body, w.bodies.val[b]? = some pl → list[b]? = some body →
    At ps (.body f b) pl.place ∧ pl.element.val = body.variables.val.length - 1 ∧
    ∃ u : Usize, u.val = count - 1 - b ∧ ir.numbering.capped first u = ok pl.scope
  order : ∀ g ∈ segs ps, ∃ (b : Nat) (pl : ir.numbering.Placed), g.spot = .body f b ∧
    w.bodies.val[b]? = some pl ∧ g.scope = pl.scope ∧
    ∀ (i : Nat) x b', g.terms[i]? = some x → bodyOf x.form = some b' → b' < b

theorem element_eq {body : ir.tree.Body} {r : Usize} (h : ir.numbering.element_of body = ok r) :
    r.val = body.variables.val.length - 1 := by
  unfold ir.numbering.element_of at h
  simp only [alloc.vec.Vec.is_empty, bind_ok] at h
  split at h
  · next hc =>
    have : body.variables.val.length = 0 := by simpa using hc
    obtain rfl := ok_inj h
    simp [this]
  · have := UScalar.sub_equiv (alloc.vec.Vec.len body.variables) 1#usize
    rw [h] at this
    have h1 := this.2.1
    simp at h1
    omega

theorem minus_eq {a b r : Usize} (h : a - b = ok r) : r.val = a.val - b.val := by
  have := UScalar.sub_equiv a b
  rw [h] at this
  have h1 := this.2.1
  omega

theorem write_bodies_wrote {terms : alloc.vec.Vec Node} {literals : Slice (alloc.vec.Vec Usize)}
    {first : Usize} {list : alloc.vec.Vec ir.tree.Body} {w : ir.numbering.WrittenBodies}
    (h : ir.numbering.write_bodies terms literals first (alloc.vec.Vec.deref list) = ok (some w))
    (hs : Small w.terms) (f : Nat) : ∃ ps,
      Placing (fun f k => literals.val[f]?.bind fun ls => ls.val[k]?) f first list.val.length terms
        list.val list.val.length w ps := by
  have := each_partial (alloc.vec.Vec.deref list) (fun w c => ir.numbering.then_body w literals first
      (Slice.len (alloc.vec.Vec.deref list)) c)
    (fun i v => Small v.terms → ∃ ps,
      Placing (fun f k => literals.val[f]?.bind fun ls => ls.val[k]?) f first list.val.length terms
        list.val i v ps) (fun _ => rfl)
    (fun i z v v' hz hi hv hs => by
      rw [deref_val] at hz
      simp only [ir.numbering.then_body, ir.numbering.write_body, bind_iff] at hv
      obtain ⟨i1, hi1, i2, hi2, sc, hsc, o, ho, hv⟩ := hv
      cases o with
      | none => simp at hv
      | some x =>
        simp only [bind_iff, Result.ok.injEq, Option.some.injEq] at hv
        obtain ⟨el, hel, pb, hpb, rfl⟩ := hv
        have hp := write_prefix ho
        simp only at hs
        obtain ⟨ps, hps⟩ := hi (small_before hp hs)
        obtain ⟨g, hgk, hgs, hgr, -, hgw⟩ := write_wrote ho hs (.body f i)
        have hpb := pushed_eq hpb
        have hgspot : g.spot = .body f i := congrArg Prod.fst hgk
        have old : ∀ {b : Nat} {pl : ir.numbering.Placed}, v.bodies.val[b]? = some pl →
            pb.val[b]? = some pl := fun hb =>
          at_prefix (by rw [hpb]; exact List.prefix_append _ _) hb
        have new : pb.val[i]? = some ⟨x.place, sc, el⟩ := by rw [hpb]; simp [hps.length]
        refine ⟨ps ++ [.tree g], ?_⟩
        exact {
          wrote := by
            refine (hps.wrote.known fun b pl hb => old hb).trans ?_
            refine Wrote.known (bodies := knownBody ⟨alloc.vec.Vec.deref v.bodies, literals⟩) hgw ?_
            intro b pl hb
            simp only [knownBody, deref_val] at hb
            exact old hb
          keys := by
            rw [segs_append, segs_tree, List.map_append, hps.keys]
            unfold bodySpots
            rw [take_zip hz]
            simp [hgk]
          length := by simp [hpb, hps.length]
          pairs := by
            intro o o' hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hps.pairs o o' hm
            · simp at hm
          each := by
            intro b pl body hb hbody
            simp only [hpb] at hb
            rcases snoc_cases hps.length hb with ⟨_, hb⟩ | ⟨rfl, rfl⟩
            · obtain ⟨h1, h2⟩ := hps.each b pl body hb hbody
              exact ⟨h1.left _, h2⟩
            · rw [hz] at hbody
              obtain rfl := Option.some.inj hbody
              refine ⟨⟨g, by rw [segs_append]; simp [segs_tree], hgspot, hgr⟩, element_eq hel, i2, ?_,
                hsc⟩
              rw [minus_eq hi2, minus_eq hi1]
              simp [hps.length]
          order := by
            intro g' hg'
            rw [segs_append, segs_tree] at hg'
            rcases List.mem_append.mp hg' with hg' | hg'
            · obtain ⟨b, pl, h1, h2, h3, h4⟩ := hps.order g' hg'
              exact ⟨b, pl, h1, old h2, h3, h4⟩
            · obtain rfl := List.mem_singleton.mp hg'
              refine ⟨i, _, hgspot, new, hgs, fun j y b' hy hb' => ?_⟩
              have ht := (hgw.chain.trees g' (by simp [segs_tree])).1
              obtain ⟨term, -, hput⟩ := ht.node j y hy
              obtain ⟨pl, hpl⟩ := put_body hput hb'
              simp only [knownBody, deref_val] at hpl
              rw [← hps.length]
              exact (List.getElem?_eq_some_iff.mp hpl).1 })
    (fun v hv => by
      obtain rfl := Option.some.inj hv
      intro _
      refine ⟨[], ?_⟩
      exact {
        wrote := .same _
        keys := by simp [segs, bodySpots]
        length := by simp
        pairs := by simp
        each := by intro b pl body hb; simp at hb
        order := by simp [segs] }) h
  rw [deref_val] at this
  exact this hs

/-! ## Scopes -/

theorem variables_from_eq {types : Slice Ty} {v : alloc.vec.Vec Variable}
    (h : ir.numbering.variables_from types = ok v) : v.val = types.val.map (⟨·⟩) := by
  unfold ir.numbering.variables_from ir.numbering.variables_from_loop at h
  refine loop_partial (body := fun (vs, i) => ir.numbering.variables_from_loop.body types vs i)
    (fun q => q.2.val ≤ types.val.length ∧ q.1.val = (types.val.take q.2.val).map (⟨·⟩))
    (fun z => z.val = types.val.map (⟨·⟩)) (fun q => types.val.length - q.2.val) ?_ ?_ _
    (alloc.vec.Vec.new Variable, 0#usize) v (Nat.le_refl _) ⟨by simp, by simp⟩ h
  · rintro ⟨x, e⟩ ⟨y, e'⟩ ⟨h1, h2⟩ hb
    simp only at h1 h2
    simp only [ir.numbering.variables_from_loop.body, ty_clone] at hb
    split at hb
    · simp only [bind_iff, Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hb
      obtain ⟨t, ht, t1, rfl, y', hy, i, hi, rfl, rfl⟩ := hb
      have ht := index_partial ht
      have hi := next_partial hi
      have hlt := (List.getElem?_eq_some_iff.mp ht).1
      refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
      simp only
      rw [pushed_eq hy, h2, hi, take_next ht]
      simp
    · simp at hb
  · rintro ⟨x, e⟩ z ⟨h1, h2⟩ hb
    simp only at h1 h2
    simp only [ir.numbering.variables_from_loop.body, ty_clone] at hb
    split at hb
    · simp [bind_iff] at hb
    · next hlt =>
      have e' : e.val = types.val.length := by
        have : ¬ e.val < types.val.length := by simpa using hlt
        omega
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
      rw [← hb, h2, e', List.take_length]

/-- What is written of the scopes of bodies, from the last one down to one. -/
structure BodyScopes (d : Usize) (operators : List Usize) (list : List ir.tree.Body)
    (start : ir.numbering.Scopes) (left : Nat) (s : ir.numbering.Scopes) : Prop where
  scopes : start.scopes.val <+: s.scopes.val
  binders : start.«variables».val <+: s.«variables».val
  length : start.scopes.val.length = start.«variables».val.length →
    s.scopes.val.length = s.«variables».val.length
  grows : list.length ≤ operators.length → Grows start.scopes s.scopes (list.length - left)
  all : list.length ≤ operators.length → s.scopes.val.length ≤ planning.sizes.SIZE.val →
    s.scopes.val.length = start.scopes.val.length + (list.length - left) ∧
    ∀ (b : Nat) body e, left ≤ b → list[b]? = some body → operators[b]? = some e →
      s.scopes.val[start.scopes.val.length + (list.length - 1 - b)]? = some (.Body e d) ∧
      (start.scopes.val.length = start.«variables».val.length →
        ∃ vs, s.«variables».val[start.scopes.val.length + (list.length - 1 - b)]? = some vs ∧
          vs.val = body.variables.val.map (⟨·⟩))

theorem with_bodies_eq {start s : ir.numbering.Scopes} {d : Usize} {operators : Slice Usize}
    {list : Slice ir.tree.Body}
    (h : ir.numbering.with_bodies start d operators list = ok s) :
    BodyScopes d operators.val list.val start 0 s := by
  unfold ir.numbering.with_bodies ir.numbering.with_bodies_loop at h
  refine loop_partial (body := fun (s, left) =>
      ir.numbering.with_bodies_loop.body d operators list s left)
    (fun q => q.2.val ≤ list.val.length ∧ BodyScopes d operators.val list.val start q.2.val q.1)
    (fun z => BodyScopes d operators.val list.val start 0 z) (fun q => q.2.val) ?_ ?_ _
    (start, Slice.len list) s (Nat.le_refl _) ⟨by simp, ?_⟩ h
  · rintro ⟨x, e⟩ ⟨y, e'⟩ ⟨h1, h2⟩ hb
    simp only at h1 h2
    simp only [ir.numbering.with_bodies_loop.body] at hb
    split at hb
    · next hpos =>
      simp only [bind_iff] at hb
      obtain ⟨l1, hl1, hb⟩ := hb
      have hl1 := minus_eq hl1
      have hpos : 0 < e.val := by simpa using hpos
      simp only [UScalar.ofNatCore_val_eq] at hl1
      split at hb
      · simp only [bind_iff, Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hb
        obtain ⟨op, hop, sc, hsc, body, hbody, vs, hvs, vars, hvars, rfl, rfl⟩ := hb
        have hop := index_partial hop
        have hbody := index_partial hbody
        have hvs := variables_from_eq hvs
        rw [deref_val] at hvs
        have p1 := added_prefix hsc
        have p2 := added_prefix hvars
        have hl := fun hE => added_length hsc hvars (h2.length hE)
        refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
        refine ⟨h2.scopes.trans p1, h2.binders.trans p2, hl, fun hle => ?_, fun hle hss => ?_⟩
        · have := (h2.grows hle).trans (added_grows hsc)
          have e1 : list.val.length - e.val + 1 = list.val.length - l1.val := by omega
          rw [e1] at this
          exact this
        · simp only at hss ⊢
          have e1 := added_small hsc hss
          have e2 := fun hE => added_small hvars (by rw [← hl hE]; exact hss)
          obtain ⟨hc, hall⟩ := h2.all hle (p1.length_le.trans hss)
          refine ⟨by rw [e1]; simp [hc]; omega, fun b body' op' hb hbody' hop' => ?_⟩
          rcases Nat.lt_or_ge b e.val with hlt | hge
          · obtain rfl : b = l1.val := by omega
            rw [hbody] at hbody'
            obtain rfl := Option.some.inj hbody'
            rw [hop] at hop'
            obtain rfl := Option.some.inj hop'
            have ei : start.scopes.val.length + (list.val.length - 1 - l1.val) =
                x.scopes.val.length := by omega
            rw [ei]
            refine ⟨by rw [e1]; simp, fun hE => ⟨vs, ?_, hvs⟩⟩
            rw [h2.length hE, e2 hE]
            simp
          · obtain ⟨k1, k4⟩ := hall b body' op' hge hbody' hop'
            refine ⟨at_prefix p1 k1, fun hE => ?_⟩
            obtain ⟨vs', k2, k3⟩ := k4 hE
            exact ⟨vs', at_prefix p2 k2, k3⟩
      · next hno =>
        have hno : ¬ l1.val < operators.val.length := by simpa using hno
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine ⟨⟨by simp only; omega, ?_⟩, by simp only; omega⟩
        exact ⟨h2.scopes, h2.binders, h2.length, fun hle => by omega, fun hle => by omega⟩
    · simp at hb
  · rintro ⟨x, e⟩ z ⟨h1, h2⟩ hb
    simp only at h1 h2
    simp only [ir.numbering.with_bodies_loop.body] at hb
    split at hb
    · simp only [bind_iff] at hb
      obtain ⟨l1, -, hb⟩ := hb
      split at hb <;> simp [bind_iff] at hb
    · next hpos =>
      have : e.val = 0 := by
        have : ¬ 0 < e.val := by simpa using hpos
        omega
      simp only [Result.ok.injEq, ControlFlow.done.injEq] at hb
      rw [← hb, ← this]
      exact h2
  · refine ⟨List.prefix_refl _, List.prefix_refl _, id, fun _ => ?_, fun _ _ => ⟨by simp, ?_⟩⟩
    · simp only [Slice.len_val, Nat.sub_self]
      exact .same _
    · intro b body e hb hbody
      have := (List.getElem?_eq_some_iff.mp hbody).1
      simp at hb
      omega

theorem with_scopes_eq {start s : ir.numbering.Scopes} {d : Usize}
    (h : ir.numbering.with_scopes start d = ok s) :
    start.scopes.val <+: s.scopes.val ∧ start.«variables».val <+: s.«variables».val ∧
    Grows start.scopes s.scopes 2 ∧
    (s.scopes.val.length ≤ planning.sizes.SIZE.val →
      s.scopes.val = start.scopes.val ++ [.Definition d, .Provider d]) ∧
    (start.scopes.val.length = start.«variables».val.length →
      s.scopes.val.length = s.«variables».val.length ∧
      (s.scopes.val.length ≤ planning.sizes.SIZE.val →
        ∃ a b : alloc.vec.Vec Variable, s.«variables».val = start.«variables».val ++ [a, b] ∧
          a.val = [] ∧ b.val = [])) := by
  simp only [ir.numbering.with_scopes, bind_iff, Result.ok.injEq] at h
  obtain ⟨s1, hs1, v1, hv1, s2, hs2, v2, hv2, rfl⟩ := h
  refine ⟨(added_prefix hs1).trans (added_prefix hs2), (added_prefix hv1).trans (added_prefix hv2),
    (added_grows hs1).trans (added_grows hs2), fun hs => ?_, fun hlen => ?_⟩
  · simp only at hs ⊢
    have e2 := added_small hs2 hs
    have e1 := added_small hs1 ((added_prefix hs2).length_le.trans hs)
    rw [e2, e1]
    simp
  · have hl1 := added_length hs1 hv1 hlen
    have hl2 := added_length hs2 hv2 hl1
    refine ⟨hl2, fun hs => ?_⟩
    simp only at hs hl2 ⊢
    have e4 := added_small hv2 (by rw [← hl2]; exact hs)
    have e3 := added_small hv1 ((added_prefix hv2).length_le.trans (by rw [← hl2]; exact hs))
    exact ⟨_, _, by rw [e4, e3, List.append_assoc]; rfl, by simp, by simp⟩

end Lemma.Proofs.ValidDefinitions
