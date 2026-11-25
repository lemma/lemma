import Proofs.ValidDefinitionsDefined

/-! Part 1b of `TreesValid`: one definition, written down. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

/-- The places say the same of a spot. -/
structure Places.Agree (N N' : Places) (s : Spot) : Prop where
  scope : N.scope s = N'.scope s
  term : N.term s = N'.term s
  found : N.found s = N'.found s
  first : N.first s = N'.first s
  last : N.last s = N'.last s
  element : N.element s = N'.element s

/-- What is written of definitions, as a stock. -/
def stockOf (w : ir.numbering.Numbering) : Stock :=
  ⟨w.terms.val, w.scopes.val, w.«variables».val, w.literals.val⟩

/-- The scales that a definition gives are listed. -/
def scalesAt (t : ir.tree.Program) (N : Places) (f : Usize) (z : ir.tree.Definition) :
    List ir.numbering.GivenScale :=
  z.scales.val.zipIdx.map fun x =>
    ⟨f, x.1.family, x.1.unit, N.root t (.scale f.val x.2)⟩

/-- What is written before a definition. -/
structure Ready (w : ir.numbering.Numbering) : Prop where
  terms : w.terms.val.length ≤ planning.sizes.SIZE.val
  scopes : w.scopes.val.length ≤ planning.sizes.SIZE.val
  binders : w.«variables».val.length = w.scopes.val.length
  scales : w.scales.val.length ≤ w.terms.val.length
  literals : w.literals.val.length = w.definitions.val.length

/-- What a definition adds. -/
structure Adds (t : ir.tree.Program) (w w' : ir.numbering.Numbering) (N : Places) (f : Usize)
    (z : ir.tree.Definition) : Prop where
  terms : w.terms.val <+: w'.terms.val
  scopes : w.scopes.val <+: w'.scopes.val
  binders : w.«variables».val <+: w'.«variables».val
  lengths : w'.«variables».val.length = w'.scopes.val.length
  scales : w'.scales.val = w.scales.val ++ scalesAt t N f z
  few : w'.scales.val.length ≤ w'.terms.val.length
  literals : ∃ ls, w'.literals.val = w.literals.val ++ [ls]
  definition : ∃ y, w'.definitions.val = w.definitions.val ++ [y] ∧
    DefinitionAt t (stockOf w') N f z y w.terms.val.length w'.terms.val.length w.scopes.val.length
      w'.scopes.val.length

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidDefinitions

open Specification Arranging ir.program Valid

/-! ## Places -/

/-- The tree of a spot. -/
def pick (gs : List Seg) (s : Spot) : Option Seg := gs.find? fun g => g.spot = s

theorem pick_mem {gs : List Seg} (hn : (gs.map (·.spot)).Nodup) {g : Seg} (hg : g ∈ gs) :
    pick gs g.spot = some g := by
  cases h : pick gs g.spot with
  | none =>
    have := List.find?_eq_none.mp h g hg
    simp at this
  | some g' =>
    have h1 := List.mem_of_find?_eq_some h
    have h2 : g'.spot = g.spot := by simpa using List.find?_some h
    rw [List.inj_on_of_nodup_map hn h1 hg h2]

theorem pick_none {gs : List Seg} {s : Spot} (h : ∀ g ∈ gs, g.spot ≠ s) : pick gs s = none :=
  List.find?_eq_none.mpr fun g hg => by simpa using h g hg

/-- The scope of a spot of a definition. -/
def scopeIn (y : Definition) (placed : List ir.numbering.Placed) : Spot → Usize
  | .body _ b => ((placed[b]?).map (·.scope)).getD 0#usize
  | .predicate _ x _ => ((y.parameters.val[x]?).map (·.scope)).getD 0#usize
  | .provider _ _ => y.provider_scope
  | _ => y.scope

def elementIn (placed : List ir.numbering.Placed) : Spot → Usize
  | .body _ b => ((placed[b]?).map (·.element)).getD 0#usize
  | _ => 0#usize

/-- The places, with those of a definition. -/
def placesOf (N : Places) (f : Nat) (y : Definition) (placed : List ir.numbering.Placed)
    (gs : List Seg) : Places where
  scope s := if s.definition = some f then scopeIn y placed s else N.scope s
  term s := ((pick gs s).map (·.place)).getD (N.term s)
  found s := ((pick gs s).map (·.found)).getD (N.found s)
  first s := ((pick gs s).map (·.first)).getD (N.first s)
  last s := ((pick gs s).map (·.last)).getD (N.last s)
  element s := if s.definition = some f then elementIn placed s else N.element s

/-- The trees of a definition that is written are at the places. -/
structure Placement (t : ir.tree.Program) (f : Nat) (y : Definition)
    (placed : List ir.numbering.Placed) (gs : List Seg) (N : Places) : Prop where
  spot : ∀ s ts, s.definition = some f → s.terms t = some ts → ∃ g ∈ gs, g.spot = s ∧ g.terms = ts
  terms : ∀ g ∈ gs, g.spot.definition = some f ∧ g.spot.terms t = some g.terms
  scope : ∀ s, s.definition = some f → N.scope s = scopeIn y placed s
  element : ∀ s, s.definition = some f → N.element s = elementIn placed s
  term : ∀ g ∈ gs, N.term g.spot = g.place
  found : ∀ g ∈ gs, N.found g.spot = g.found
  first : ∀ g ∈ gs, N.first g.spot = g.first
  last : ∀ g ∈ gs, N.last g.spot = g.last

theorem Placement.root {t : ir.tree.Program} {f : Nat} {y : Definition}
    {placed : List ir.numbering.Placed} {ps : List Piece} {N : Places}
    (h : Placement t f y placed (segs ps) N) {s : Spot} {e : Usize} (ha : At ps s e) :
    N.root t s = e ∧ N.rootOf t s = some e := by
  obtain ⟨g, hg, rfl, rfl⟩ := ha
  have h1 : N.root t g.spot = g.root := by
    unfold Places.root Seg.root
    rw [(h.terms g hg).2, h.term g hg]
    rfl
  refine ⟨h1, ?_⟩
  unfold Places.rootOf
  rw [(h.terms g hg).2, h1]
  rfl

theorem Placement.option {t : ir.tree.Program} {f : Nat} {y : Definition}
    {placed : List ir.numbering.Placed} {ps : List Piece} {N : Places}
    (h : Placement t f y placed (segs ps) N) {s : Spot} {o : Option (alloc.vec.Vec ir.tree.Term)}
    {e : Option Usize} (ha : OptionAt ps s o e) (hs : o = none → s.terms t = none) :
    e = N.rootOf t s := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨_, p, rfl, rfl, hp⟩
  · unfold Places.rootOf
    rw [hs rfl]
    rfl
  · exact (h.root hp).2.symm

theorem placement {w w' : ir.numbering.Numbering} {t : ir.tree.Program} {z : ir.tree.Definition}
    {f : Usize} {y : Definition} {placed : List ir.numbering.Placed} {ps : List Piece}
    (hz : t.definitions.val[f.val]? = some z) (h : Defined w w' z f y placed ps) (N : Places) :
    Placement t f.val y placed (segs ps) (placesOf N f.val y placed (segs ps)) := by
  have hn : ((segs ps).map (·.spot)).Nodup := by
    have := spotList_nodup f.val z
    rw [← h.keys, List.map_map] at this
    exact this
  exact {
    spot := by
      intro s ts hd ht
      have hm := (mem_spotList hz).mpr ⟨hd, ht⟩
      rw [← h.keys] at hm
      obtain ⟨g, hg, hk⟩ := List.mem_map.mp hm
      exact ⟨g, hg, congrArg Prod.fst hk, congrArg Prod.snd hk⟩
    terms := fun g hg => (mem_spotList hz).mp (mem_key h.keys hg)
    scope := fun s hs => ite_eq_left hs
    element := fun s hs => ite_eq_left hs
    term := fun g hg => by simp only [placesOf, pick_mem hn hg, Option.map_some, Option.getD_some]
    found := fun g hg => by simp only [placesOf, pick_mem hn hg, Option.map_some, Option.getD_some]
    first := fun g hg => by simp only [placesOf, pick_mem hn hg, Option.map_some, Option.getD_some]
    last := fun g hg => by simp only [placesOf, pick_mem hn hg, Option.map_some, Option.getD_some] }

theorem placesOf_agree {w w' : ir.numbering.Numbering} {t : ir.tree.Program} {z : ir.tree.Definition}
    {f : Usize} {y : Definition} {placed : List ir.numbering.Placed} {ps : List Piece}
    (hz : t.definitions.val[f.val]? = some z) (h : Defined w w' z f y placed ps) (N : Places)
    {s : Spot} (hs : s.definition ≠ some f.val) :
    Places.Agree (placesOf N f.val y placed (segs ps)) N s := by
  have hp : pick (segs ps) s = none := pick_none fun g hg he =>
    hs (he ▸ ((placement hz h N).terms g hg).1)
  exact {
    scope := ite_eq_right hs
    element := ite_eq_right hs
    term := by simp only [placesOf, hp, Option.map_none, Option.getD_none]
    found := by simp only [placesOf, hp, Option.map_none, Option.getD_none]
    first := by simp only [placesOf, hp, Option.map_none, Option.getD_none]
    last := by simp only [placesOf, hp, Option.map_none, Option.getD_none] }

theorem literal_agree {t : ir.tree.Program} {N N' : Places} {g k : Nat}
    (h : Places.Agree N N' (.literal g k)) : N.literal t g k = N'.literal t g k := by
  unfold Places.literal Places.rootOf Places.root
  rw [h.term]

theorem plain_scope {y : Definition} {placed : List ir.numbering.Placed} {s : Spot} (h : Plain s) :
    scopeIn y placed s = y.scope := by
  obtain ⟨h1, h2, h3⟩ := h
  cases s <;> first | rfl | (simp [Spot.isBody] at h1; done) | (simp [Spot.isProvider] at h2; done) |
    exact absurd rfl (h3 _ _ _)

/-- The scope of a tree is that of its spot. -/
theorem Defined.scopeOf {w w' : ir.numbering.Numbering} {z : ir.tree.Definition}
    {f : Usize} {y : Definition} {placed : List ir.numbering.Placed} {ps : List Piece}
    (h : Defined w w' z f y placed ps) {g : Seg} (hg : g ∈ segs ps) :
    scopeIn y placed g.spot = g.scope := by
  rcases h.segments g hg with ⟨b, pl, hs, hb, hsc, -⟩ | ⟨x, c, b, hs, hb, hsc⟩ | ⟨i, hs, hsc⟩ | ⟨hp, hsc⟩
  · rw [hs, hsc]; simp [scopeIn, hb]
  · rw [hs, hsc]; simp [scopeIn, hb]
  · rw [hs, hsc]; rfl
  · rw [plain_scope hp, hsc]

/-- The definition is written with the places. -/
theorem Defined.at {w w' : ir.numbering.Numbering} {t : ir.tree.Program} {z : ir.tree.Definition}
    {f : Usize} {y : Definition} {placed : List ir.numbering.Placed} {ps : List Piece} {N : Places}
    (hz : t.definitions.val[f.val]? = some z) (h : Defined w w' z f y placed ps)
    (hp : Placement t f.val y placed (segs ps) N) (hlit : w.literals.val.length = f.val)
    (hops : (definitionTerms z).filterMap (fun x => bodyOf x.form) = List.range z.bodies.val.length)
    (hn : CountUp nameOf (definitionTerms z))
    (hl : ∀ g k e, (w.literals.val[g]?.bind fun ls => ls.val[k]?) = some e →
      N.literal t g k = some e) :
    DefinitionAt t ⟨w'.terms.val, w'.scopes.val, w'.«variables».val, w'.literals.val⟩ N f z y
      w.terms.val.length w'.terms.val.length w.scopes.val.length w'.scopes.val.length := by
  have hscope : ∀ {g : Seg}, g ∈ segs ps → N.scope g.spot = g.scope := fun hg => by
    rw [hp.scope _ (hp.terms _ hg).1, h.scopeOf hg]
  have hbody : ∀ b, N.scope (.body f.val b) = ((placed[b]?).map (·.scope)).getD 0#usize :=
    fun b => hp.scope (.body f.val b) rfl
  have hplaced : ∀ {b : Nat} {body}, z.bodies.val[b]? = some body → ∃ pl, placed[b]? = some pl :=
    fun hb => ⟨_, List.getElem?_eq_getElem (by
      rw [h.placedLength]; exact (List.getElem?_eq_some_iff.mp hb).1)⟩
  have hbodies : ∀ b pl, placed[b]? = some pl → N.body t (some f.val) b = some pl := by
    intro b pl hb
    have hlt := (List.getElem?_eq_some_iff.mp hb).1
    rw [h.placedLength] at hlt
    obtain ⟨hat, -, -⟩ := h.bodiesAt b pl _ hb (List.getElem?_eq_getElem hlt)
    have hel : N.element (.body f.val b) = pl.element := by
      rw [hp.element (.body f.val b) rfl]
      simp [elementIn, hb]
    have hsc : N.scope (.body f.val b) = pl.scope := by
      rw [hbody]
      simp [hb]
    unfold Places.body
    simp only [Option.bind_eq_bind, Option.bind_some, (hp.root hat).2, hel, hsc]
  have hchain := h.wrote.chain
  have htree : ∀ {g : Seg}, g ∈ segs ps → TreeAt w'.terms.val g.scope (N.body t (some f.val))
      (N.literal t) g.terms g.first g.last g.place g.found := fun hg =>
    (hchain.trees _ hg).1.known hbodies hl
  have hopsl : ((segs ps).map Seg.key).flatMap (·.2) = definitionTerms z := by
    rw [h.keys, spotList_terms]
  have hnames := hn
  unfold CountUp at hnames
  simp only at hnames
  exact {
    scope := h.entry
    providerScope := h.providerEntry
    binders := h.noBinders
    providerBinders := h.noProviderBinders
    scopes := by
      intro s hd hb hpr
      rw [hp.scope s hd]
      cases s <;> simp only [Spot.isBody, Spot.isProvider, Spot.definition, Option.some.injEq,
        Bool.true_eq_false, reduceCtorEq, Bool.false_eq_true, ite_false, ite_true, scopeIn] at hb hd ⊢
      next f' x c =>
        subst hd
        exact absurd rfl (hpr x c)
    parameters := by
      refine ⟨h.parameters.1, fun x a b ha hb => ?_⟩
      obtain ⟨hk, -⟩ := h.parameters.2 x a b ha hb
      exact {
        label := hk.label
        declared := hk.declared
        own := hk.own
        given := hk.asked
        default := hp.option hk.default fun hd => by
          simp [Spot.terms, Spot.parameterAt, hz, ha, hd]
        owner := hp.option hk.owner fun hd => by
          simp [Spot.terms, Spot.parameterAt, hz, ha, hd]
        predicates := ⟨hk.predicates.1, fun c p q hp' hq =>
          ⟨(hk.predicates.2 c p q hp' hq).1, (hp.root (hk.predicates.2 c p q hp' hq).2).1.symm⟩⟩
        scope := hk.scope h.fits
        binders := hk.binders trivial h.fits
        predicateScopes := fun c => by
          rw [hp.scope (.predicate f.val x c) rfl]
          simp [scopeIn, hb] }
    outlets := ⟨h.outlets.1, fun c a b ha hb => by
      obtain ⟨h1, h2, h3⟩ := h.outlets.2 c a b ha hb
      exact ⟨h1, h2, (hp.root h3).1.symm⟩⟩
    providers := ⟨h.providers.1, fun c a b ha hb => by
      obtain ⟨h1, h2⟩ := h.providers.2 c a b ha hb
      exact ⟨h1, (hp.root h2).1.symm⟩⟩
    literals := by
      obtain ⟨ls, h1, h2, h3⟩ := h.literals
      refine ⟨ls, by simp only [h1]; rw [← hlit]; simp, ?_⟩
      refine List.ext_getElem (by simp [h2]) fun k hk hk' => ?_
      have hk2 : k < z.literals.val.length := by rw [← h2]; exact hk
      have := h3 k _ _ (List.getElem?_eq_getElem hk2) (List.getElem?_eq_getElem hk)
      rw [← (hp.root this).1]
      simp
    trees := by
      intro s ts hd ht
      obtain ⟨g, hg, rfl, rfl⟩ := hp.spot s ts hd ht
      obtain ⟨-, h1, h2⟩ := hchain.trees g hg
      rw [hd, hscope hg, hp.term g hg, hp.found g hg, hp.first g hg, hp.last g hg]
      exact ⟨htree hg, h1, h2⟩
    apart := by
      intro s s' ts ts' hd hd' ht ht' hne
      obtain ⟨g, hg, rfl, -⟩ := hp.spot s ts hd ht
      obtain ⟨g', hg', rfl, -⟩ := hp.spot s' ts' hd' ht'
      rw [hp.first g hg, hp.last g hg, hp.first g' hg', hp.last g' hg']
      have hpw := List.pairwise_iff_getElem.mp hchain.apart
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'
      rcases Nat.lt_trichotomy i j with hij | rfl | hij
      · exact .inl (hpw i j hi hj hij)
      · exact absurd rfl hne
      · exact .inr (hpw j i hj hi hij)
    all := by
      intro e h1 h2
      rcases hchain.all e h1 h2 with ⟨g, hg, h3, h4⟩ | ⟨o, o', ho, he⟩
      · refine .inl ⟨g.spot, g.terms, (hp.terms g hg).1, (hp.terms g hg).2, ?_, ?_⟩
        · rw [hp.first g hg]; exact h3
        · rw [hp.last g hg]; exact h4
      · obtain ⟨x, b, hb, rfl, rfl⟩ := h.pairs o o' ho
        exact .inr ⟨x, b, hb, he⟩
    bodies := by
      intro s ts i x b hd ht hx hb
      obtain ⟨g, hg, rfl, rfl⟩ := hp.spot s ts hd ht
      have hitem := items_at (key := bodyOf) (gs := segs ps) (by rw [hopsl]; exact hops) hg hx hb
      obtain ⟨term, -, hput⟩ := (hchain.trees g hg).1.node i x hx
      obtain ⟨pl, hpl⟩ := put_body hput hb
      have hlt := (List.getElem?_eq_some_iff.mp hpl).1
      rw [h.placedLength] at hlt
      have hbz : z.bodies.val[b]? = some z.bodies.val[b] := List.getElem?_eq_getElem hlt
      obtain ⟨e, he, hsc, -⟩ := h.operators b _ hbz
      rw [hitem] at he
      obtain rfl := Option.some.inj he
      obtain ⟨-, -, hplv⟩ := h.bodiesAt b pl _ hpl hbz
      have hNb : N.scope (.body f.val b) = pl.scope := by rw [hbody]; simp [hpl]
      rw [hNb, hplv, hp.term g hg]
      refine ⟨hsc, ?_⟩
      rw [hscope hg]
      rcases h.segments g hg with ⟨b', pl', hs', hb', hsc', hord⟩ | ⟨x', c, p, hs', hpx, hsc'⟩ |
        ⟨j, hs', hsc'⟩ | ⟨-, hsc'⟩
      · have hlt' := (List.getElem?_eq_some_iff.mp hb').1
        rw [h.placedLength] at hlt'
        obtain ⟨-, -, hplv'⟩ := h.bodiesAt b' pl' _ hb' (List.getElem?_eq_getElem hlt')
        have := hord i x b hx hb
        rw [hsc', hplv']
        omega
      · have hlt' := (List.getElem?_eq_some_iff.mp hpx).1
        rw [h.parameters.1] at hlt'
        have := (h.parameters.2 x' _ p (List.getElem?_eq_getElem hlt') hpx).2
        rw [hsc']
        omega
      · have := h.providerScope
        rw [hsc']
        omega
      · have := h.scope
        rw [hsc']
        omega
    bodyBinders := by
      intro b body hb
      obtain ⟨pl, hpl⟩ := hplaced hb
      obtain ⟨-, hel, hplv⟩ := h.bodiesAt b pl body hpl hb
      obtain ⟨e, -, -, vs, hvs, hv⟩ := h.operators b body hb
      have hNb : N.scope (.body f.val b) = pl.scope := by rw [hbody]; simp [hpl]
      have hNe : N.element (.body f.val b) = pl.element := by
        rw [hp.element (.body f.val b) rfl]
        simp [elementIn, hpl]
      refine ⟨vs, ?_, hv, by rw [hNe, hel]⟩
      rw [hNb, hplv]
      exact hvs
    bodyScopes := by
      intro σ e d h1 h2 hσ
      rcases Nat.lt_or_ge σ (w.scopes.val.length + 2 + z.parameters.val.length) with hlt | hge
      · exact absurd hσ (h.others σ e d h1 hlt)
      · have hc := h.count
        have hlt : z.bodies.val.length - 1 -
            (σ - (w.scopes.val.length + 2 + z.parameters.val.length)) < z.bodies.val.length := by
          omega
        have hbz := List.getElem?_eq_getElem hlt
        obtain ⟨pl, hpl⟩ := hplaced hbz
        obtain ⟨-, -, hplv⟩ := h.bodiesAt _ pl _ hpl hbz
        refine ⟨_, _, hbz, ?_⟩
        rw [hbody, hpl]
        simp only [Option.map_some, Option.getD_some, hplv]
        omega
    applications := by
      intro s ts i x a hd ht hx ha
      obtain ⟨g, hg, rfl, rfl⟩ := hp.spot s ts hd ht
      rw [h.applications, hp.term g hg]
      exact items_at (key := nameOf) (gs := segs ps) (by rw [hopsl]; exact hnames) hg hx
        (by rw [ha]; rfl)
    listed := by
      intro n e he
      rw [h.applications] at he
      obtain ⟨g, hg, i, x, hx, hk, rfl⟩ := items_of (key := nameOf) (gs := segs ps)
        (by rw [hopsl]; exact hnames) he
      cases hf : x.form with
      | Apply a =>
        rw [hf] at hk
        refine ⟨g.spot, g.terms, i, x, a, (hp.terms g hg).1, (hp.terms g hg).2, hx, hf, ?_, ?_⟩
        · simpa [nameOf] using hk
        · rw [hp.term g hg]
      | _ => rw [hf] at hk; simp [nameOf] at hk }

end Lemma.Proofs.ValidDefinitions

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program ValidDefinitions

/-- The terms of a spot are those of one part of its definition, in the order of `definitionTerms`: so
the applications of a definition are the applications of its spots in order, and its operators are
those of the spots. Needed for the lists of applications and operators below. A spot is of one list of
terms, by its kind and then its numbers. -/
theorem spot_terms {t : ir.tree.Program} {f : Nat} {z : ir.tree.Definition}
    (hz : t.definitions.val[f]? = some z) : ∃ spots : List Spot, spots.Nodup ∧
      (∀ s : Spot, s ∈ spots ↔ s.definition = some f ∧ ∃ ts, s.terms t = some ts) ∧
      definitionTerms z = spots.flatMap fun s => (s.terms t).getD [] := by
  refine ⟨(spotList f z).map (·.1), spotList_nodup f z, fun s => ?_, ?_⟩
  · constructor
    · intro hs
      obtain ⟨ts, hm⟩ := mem_fst hs
      obtain ⟨h1, h2⟩ := (mem_spotList hz).mp hm
      exact ⟨h1, ts, h2⟩
    · rintro ⟨h1, ts, h2⟩
      exact List.mem_map_of_mem (f := Prod.fst) ((mem_spotList hz).mpr ⟨h1, h2⟩)
  · rw [← spotList_terms f z, List.flatMap_map]
    refine List.flatMap_congr fun q hq => ?_
    rw [((mem_spotList (s := q.1) (ts := q.2) hz).mp hq).2]
    rfl

/-- A definition is written, with nothing left out. The bodies come first (`write_bodies`), by
`write_tree` each, with the bodies before them; then parameters, each with its own term, its request
value, its default, its owner and its predicates; then results, providers, scales and literal arguments.
The scopes are those of the definition, of its providers, of the predicates of its parameters, and
then those of the bodies, the last body first, as `capped` says, which caps nothing: so the scope of a
body that is written before is the one of its place. The operators and the applications of the nodes
from the first on are those of the spots, in order (`operators_from`, `applications_from`, `spot_terms`):
by `Used.operators` the `b`th operator has the body `b`, and by `CountUp` the `n`th application has the
name `n`. An operator of a body has a body before it (`Trees` of the body: `write_bodies` knows only
those), which has a later scope. -/
theorem write_definition_at {t : ir.tree.Program} {w w' : ir.numbering.Numbering}
    {z : ir.tree.Definition} (hz : t.definitions.val[w.definitions.val.length]? = some z)
    (h : ir.numbering.write_definition w z = ok (some w')) (hw : Ready w) (hw' : Small w'.terms)
    (hs : w'.scopes.val.length ≤ planning.sizes.SIZE.val) (hu : Used t)
    (hn : CountUp nameOf (definitionTerms z)) {N₀ : Places}
    (hl : ∀ g k e, (w.literals.val[g]?.bind fun ls => ls.val[k]?) = some e →
      g < w.definitions.val.length ∧ N₀.literal t g k = some e) :
    ∃ N f, f.val = w.definitions.val.length ∧
      (∀ s : Spot, s.definition ≠ some f.val → Places.Agree N N₀ s) ∧ Adds t w w' N f z := by
  have hops := hu.operators z (List.mem_of_getElem? hz)
  obtain ⟨f, y, placed, ps, hd⟩ :=
    (write_definition_defined h hw' hops).2 hs hw.binders hw.scales
  rw [← hd.number] at hz
  have hp := placement hz hd N₀
  have hag := fun {s : Spot} hs => placesOf_agree (s := s) hz hd N₀ hs
  refine ⟨_, f, hd.number, fun s hs => hag hs, ?_⟩
  exact {
    terms := hd.wrote.before
    scopes := hd.scopes
    binders := hd.binders
    lengths := hd.lengths.symm
    scales := by
      obtain ⟨es, he, hl, hes⟩ := hd.scales
      rw [he]
      congr 1
      unfold scalesAt
      refine List.ext_getElem (by simp [hl]) fun k hk hk' => ?_
      have hk2 : k < z.scales.val.length := by rw [← hl]; exact hk
      obtain ⟨e, h1, h2⟩ := hes k _ _ (List.getElem?_eq_getElem hk2) (List.getElem?_eq_getElem hk)
      rw [h1, ← (hp.root h2).1]
      simp
    few := hd.few
    literals := by
      obtain ⟨ls, h1, -⟩ := hd.literals
      exact ⟨ls, h1⟩
    definition := by
      refine ⟨y, hd.definition, hd.at hz hp (by rw [hw.literals, hd.number]) hops hn ?_⟩
      intro g k e he
      obtain ⟨h1, h2⟩ := hl g k e he
      rw [literal_agree (hag ?_)]
      · exact h2
      · intro hg
        have : g = f.val := by simpa [Spot.definition] using hg
        have := hd.number
        omega }

/-- What a definition adds to the numbers of terms and of scopes, when nothing is left out. When terms
are left out there are more than planning accepts. -/
theorem write_definition_counts {w w' : ir.numbering.Numbering} {z : ir.tree.Definition}
    (h : ir.numbering.write_definition w z = ok (some w'))
    (hr : w.terms.val.length ≤ ir.numbering.ROOM.val)
    (hs : w.scopes.val.length ≤ ir.numbering.ROOM.val) :
    w'.terms.val.length = min ir.numbering.ROOM.val (w.terms.val.length +
      (definitionTerms z).length + ((definitionTerms z).filterMap fun x => findBody x.form).length +
      2 * z.parameters.val.length) ∧
    (Small w'.terms → (definitionTerms z).filterMap (fun x => bodyOf x.form) =
        List.range z.bodies.val.length →
      w'.scopes.val.length = min ir.numbering.ROOM.val
        (w.scopes.val.length + 2 + z.parameters.val.length + z.bodies.val.length)) ∧
    w'.definitions.val.length = w.definitions.val.length + 1 := by
  obtain ⟨h1, h2⟩ := write_definition_grows h
  refine ⟨?_, fun hsm hops => ?_, h2⟩
  · rw [h1 hr]
    unfold cost
    congr 1
    omega
  · rw [(write_definition_defined h hsm hops).1 hs]
    congr 1
    omega

end Lemma.Proofs.Valid
