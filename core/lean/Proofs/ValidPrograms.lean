import Proofs.ValidRankingPlaces
import Proofs.ValidRowsApply
import Proofs.ValidRowsLists
import Proofs.ValidRowsPlain

/-! Part 3f of `TreesValid`: the premises of definitions, families, implicit parameters and the root, and
of the nodes that are of no term of a tree, but for the ranking. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-- Every node has its type, each form by its own theorem. -/
theorem node_typed {e : Usize} {node : Node} {Γ : Meaning.Scope} {T : Meaning.Term} {parts : List Hyp}
    {body : Option Hyp} {literals : List LiteralUse}
    (h : NodeAt p P S R e node Γ T parts body literals) : Typed p node := by
  cases ht : node.term with
  | Parameter x => exact absurd ht (h.notOwn x)
  | Given x => exact absurd ht (h.notGiven x)
  | Primitive op es => exact typed_primitive h ht
  | Sized op es sizing => exact typed_sized h ht
  | Quantity q => exact typed_quantity h ht
  | Magnitude m => exact typed_magnitude h ht
  | Each a => exact typed_each h ht
  | Project a label ds => exact typed_project h ht
  | Apply a => exact typed_apply h ht
  | _ => exact typed_plain h (by rw [ht]; trivial)

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidPrograms

open Specification Arranging ir.program Valid ValidNodes

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-! ## Types -/

theorem base_of (c : Nat) (T : Ty) : (writtenType c T).base = writtenBase c T.base := by
  unfold writtenType
  split <;> rfl

theorem measured_of {c : Nat} {T : Ty} : (writtenType c T).base.measured =
    (measureOf T).map (writtenMeasure c) := by
  rw [base_of]
  unfold measureOf
  cases T.base with
  | Range x => cases x <;> rfl
  | _ => rfl

theorem subtype_refl (T : Ty) : Subtype T T :=
  subtype_of (c := 0) (WrittenTypes.type_refl _)

theorem type_of_fits {p : Program} {e : Usize} {node : Node} {c : Nat} {T : Ty}
    (hn : p.terms.val[e.val]? = some node) (h : (writtenType c node.ty).Fits (writtenType c T)) :
    Specification.HasType p e T := ⟨node, hn, subtype_of h⟩

theorem kind_of_fits {p : Program} {e : Usize} {node : Node} {c : Nat} {k : ir.types.Kind}
    (hn : p.terms.val[e.val]? = some node)
    (h : (writtenType c node.ty).Fits (.item (WrittenTypes.kindBase k))) : HasKind p e k := by
  refine ⟨node, hn, ?_⟩
  cases hl : node.ty.list with
  | some n =>
    rw [WrittenTypes.list_type (by simp [hl])] at h
    cases h
  | none =>
    rw [WrittenTypes.item_type hl] at h
    cases h with
    | item h =>
      have hk : writtenBase c node.ty.base = WrittenTypes.kindBase k := by
        revert h
        generalize writtenBase c node.ty.base = E
        intro h
        cases k <;> cases h <;> rfl
      unfold kindOfType
      rw [ite_eq_left hl]
      revert hk
      cases node.ty.base <;> intro hk <;> cases k <;> first | rfl | cases hk

theorem scalar_exact {r : math.rationals.Rational} (hl : Lowest r) (hf : Meaning.Fits (rational r)) :
    Exact r := by
  refine (exact_iff r).mpr ⟨⟨(trimmed_iff _).mp hl.numerator, (trimmed_iff _).mp hl.denominator, ?_, ?_,
    ?_⟩, ?_⟩
  · rw [← natural_eq]
    exact Nat.pos_of_ne_zero hl.nonzero
  · rw [← natural_eq, ← natural_eq]
    exact hl.coprime
  · intro hn h0
    rw [← natural_eq] at h0
    rw [hl.sign h0] at hn
    simp at hn
  · rw [← rational_eq]
    exact fits_iff.mp (fits_iff_meaning.mpr hf)

/-! ## The terms of spots -/

theorem parameter_of {f x : Nat} {z : ir.tree.Definition} {a : ir.tree.Parameter}
    (hz : t.definitions.val[f]? = some z) (ha : z.parameters.val[x]? = some a) :
    Spot.parameterAt t f x = some a := by
  simp [Spot.parameterAt, hz, ha]

theorem default_terms {f x : Nat} {a : ir.tree.Parameter} (ha : Spot.parameterAt t f x = some a) :
    (Spot.default f x).terms t = a.default.map (·.val) := by
  simp only [Spot.terms, ha, Option.bind_eq_bind, Option.bind_some]
  cases a.default <;> rfl

theorem owner_terms {f x : Nat} {a : ir.tree.Parameter} (ha : Spot.parameterAt t f x = some a) :
    (Spot.owner f x).terms t = a.owner.map (·.val) := by
  simp only [Spot.terms, ha, Option.bind_eq_bind, Option.bind_some]
  cases a.owner <;> rfl

theorem predicate_terms {f x c : Nat} {a : ir.tree.Parameter} {y : ir.tree.Predicate}
    (ha : Spot.parameterAt t f x = some a) (hy : a.predicates.val[c]? = some y) :
    (Spot.predicate f x c).terms t = some y.condition.val := by
  simp [Spot.terms, ha, hy]

theorem result_terms {f r : Nat} {z : ir.tree.Definition} {o : ir.tree.Outlet}
    (hz : t.definitions.val[f]? = some z) (ho : z.outlets.val[r]? = some o) :
    (Spot.result f r).terms t = some o.body.val := by
  simp [Spot.terms, hz, ho]

theorem provider_terms {f i : Nat} {z : ir.tree.Definition} {b : ir.tree.Provider}
    (hz : t.definitions.val[f]? = some z) (hb : z.providers.val[i]? = some b) :
    (Spot.provider f i).terms t = some b.term.val := by
  simp [Spot.terms, hz, hb]

theorem scale_terms {f i : Nat} {z : ir.tree.Definition} {b : ir.tree.DefinedScale}
    (hz : t.definitions.val[f]? = some z) (hb : z.scales.val[i]? = some b) :
    (Spot.scale f i).terms t = some b.term.val := by
  simp [Spot.terms, hz, hb]

theorem root_terms {g : Nat} {i : ir.tree.Implicit} (hi : t.implicits.val[g]? = some i) :
    (Spot.root g).terms t = some i.root.val := by
  simp [Spot.terms, hi]

/-- The node of a spot that is no body and no literal argument: of what is asked of it. -/
theorem demand_node (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) (hb : s.isBody = false) (hl : s.isLiteral = false) :
    ∃ hyp node, Demand t P S R s hyp ∧ p.terms.val[(N.root t s).val]? = some node ∧
      node.scope = N.scope s ∧ (∀ x, node.term ≠ .Given x) ∧ (∀ x, node.term ≠ .Parameter x) ∧
      (writtenType (s.site t).count node.ty).Fits hyp.ty ∧
      WrittenTerm p (s.site t).count (N.root t s) hyp.term := by
  obtain ⟨hyp, hd, x, l, hx, hlast, has⟩ := h.tree.demand s ts hs hb hl
  obtain ⟨hx, hi⟩ := last_of h hs hx hlast
  obtain ⟨term, hn, hput⟩ := tree_at h hs hx
  rw [root_place hs]
  refine ⟨hyp, _, hd, hn, rfl, (put_tree hput).2, (put_tree hput).1, has.fits, ?_⟩
  rw [has.term]
  exact h.writtenTerm hs hi

theorem program_definition (h : Valid.Setting t p P S R A N) {f : Nat} {z : ir.tree.Definition}
    (hz : t.definitions.val[f]? = some z) : ∃ D, P.definitions[f]? = some D ∧
      TreeDefinition t.definitions.val f z D := by
  obtain ⟨hl, hall⟩ := h.program.definitions
  obtain ⟨D, hD⟩ := some_at hl hz
  exact ⟨D, hD, hall f z D hz hD⟩

/-- A definition of the tree, of the program and of the meaning. -/
structure Triple (t : ir.tree.Program) (p : Program) (P : Meaning.Program) (S : Meaning.Signature)
    (R : Meaning.Ranking) (N : Places) (F : Usize) (z : ir.tree.Definition) (y : Definition)
    (D : Meaning.Definition) : Prop where
  tree : t.definitions.val[F.val]? = some z
  program : p.definitions.val[F.val]? = some y
  meaning : P.definitions[F.val]? = some D
  placed : ∃ literals first last before after, DefinitionAt t
    ⟨p.terms.val, p.scopes.val, p.«variables».val, literals⟩ N F z y first last before after
  of : TreeDefinition t.definitions.val F.val z D
  written : WrittenDefinition p y D
  typed : Meaning.DefinitionTyped P S (some R) F.val D

theorem triple (h : Valid.Setting t p P S R A N) {F : Usize} {y : Definition}
    (hy : p.definitions.val[F.val]? = some y) : ∃ z D, Triple t p P S R N F z y D := by
  obtain ⟨z, hz, hat⟩ := definition_to h hy
  obtain ⟨D, hD, hT⟩ := program_definition h hz
  exact ⟨z, D, hz, hy, hD, hat, hT, forall_at h.written.definitions hy hD, h.typed.definitions _ D hD⟩

theorem Triple.count {F : Usize} {z : ir.tree.Definition} {y : Definition} {D : Meaning.Definition}
    (h : Triple t p P S R N F z y D) {s : Spot} (hs : s.definition = some F.val) :
    (s.site t).count = y.parameters.val.length := by
  obtain ⟨literals, first, last, before, after, hat⟩ := h.placed
  rw [site_of hs h.tree, hat.parameters.1]
  rfl

theorem Triple.scope {F : Usize} {z : ir.tree.Definition} {y : Definition} {D : Meaning.Definition}
    (h : Triple t p P S R N F z y D) {s : Spot} (hs : s.definition = some F.val)
    (hb : s.isBody = false) (hp : ∀ x c, s ≠ .predicate F.val x c) :
    N.scope s = if s.isProvider then y.provider_scope else y.scope := by
  obtain ⟨literals, first, last, before, after, hat⟩ := h.placed
  exact hat.scopes s hs hb hp

/-- The declared types of a definition are well formed. -/
theorem Triple.formed (h : Valid.Setting t p P S R A N) {F : Usize} {z : ir.tree.Definition}
    {y : Definition} {D : Meaning.Definition} (hy : Triple t p P S R N F z y D) {T : Ty}
    (hT : Meaning.WellFormed P (.of F.val) (writtenType y.parameters.val.length T))
    (ha : TypeArranged T) : WellFormedType p y.scope T := by
  refine formed_of h.written
    (scope_definition h hy.program (Γ := Meaning.Scope.of F.val) rfl rfl rfl).1 ?_ ha
  rw [count_definition hy.program rfl]
  exact hT

/-! ## Parameters -/

/-- A parameter of the tree, of the program and of the meaning. -/
structure Placed (t : ir.tree.Program) (p : Program) (P : Meaning.Program) (S : Meaning.Signature)
    (R : Meaning.Ranking) (N : Places) (F x : Usize) (y : Definition) (a : ir.tree.Parameter)
    (b : Parameter) (D : Meaning.Definition) (q : Meaning.Parameter) : Prop where
  tree : Spot.parameterAt t F.val x.val = some a
  program : y.parameters.val[x.val]? = some b
  meaning : D.parameters[x.val]? = some q
  placed : ∃ literals, ParameterAt t ⟨p.terms.val, p.scopes.val, p.«variables».val, literals⟩ N F x.val
    y.scope a b
  of : ∃ site, TreeParameter site a q
  typed : Meaning.ParameterTyped P S (some R) F.val x.val q (S.parameter F.val x.val)
  ty : S.parameter F.val x.val = writtenType y.parameters.val.length b.declared
  arranged : TypeArranged b.declared

theorem placed (h : Valid.Setting t p P S R A N) {F x : Usize} {z : ir.tree.Definition} {y : Definition}
    {D : Meaning.Definition} {b : Parameter} (hy : Triple t p P S R N F z y D)
    (hb : y.parameters.val[x.val]? = some b) : ∃ a q, Placed t p P S R N F x y a b D q := by
  obtain ⟨literals, first, last, before, after, hat⟩ := hy.placed
  obtain ⟨a, ha⟩ := some_at hat.parameters.1 hb
  obtain ⟨q, hq⟩ := some_at hy.of.parameters.length_eq ha
  exact ⟨a, q, parameter_of hy.tree ha, hb, hq, ⟨literals, hat.parameters.2 x.val a b ha hb⟩,
    ⟨_, forall_at hy.of.parameters ha hq⟩, hy.typed.parameters _ q hq,
    h.writtenSignature.parameter _ _ y b hy.program hb,
    (types_arranged h y (List.mem_of_getElem? hy.program)).1 b (List.mem_of_getElem? hb)⟩

variable {F x : Usize} {z : ir.tree.Definition} {y : Definition} {a : ir.tree.Parameter}
  {b : Parameter} {D : Meaning.Definition} {q : Meaning.Parameter}

theorem one_parameter {D' : Meaning.Definition} {q' : Meaning.Parameter}
    (hy : Triple t p P S R N F z y D) (hb : Placed t p P S R N F x y a b D q)
    (hD : P.definitions[F.val]? = some D') (hq : D'.parameters[x.val]? = some q') :
    D' = D ∧ q' = q := by
  rw [hy.meaning] at hD
  obtain rfl := Option.some.inj hD
  rw [hb.meaning] at hq
  exact ⟨rfl, (Option.some.inj hq).symm⟩

theorem one_usize {a b : Usize} (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h

theorem Placed.own (hb : Placed t p P S R N F x y a b D q) :
    p.terms.val[b.term.val]? = some ⟨y.scope, b.declared, .Parameter x⟩ ∧
      p.terms.val[b.given.val]? = some ⟨y.scope, b.declared, .Given x⟩ := by
  obtain ⟨literals, hat⟩ := hb.placed
  obtain ⟨k, hk, h1⟩ := hat.own
  obtain ⟨k', hk', h2⟩ := hat.given
  rw [one_usize hk] at h1
  rw [one_usize hk'] at h2
  rw [hat.declared]
  exact ⟨h1, h2⟩

/-- The default of a parameter. -/
theorem Placed.default (h : Valid.Setting t p P S R A N) (hy : Triple t p P S R N F z y D)
    (hb : Placed t p P S R N F x y a b D q) {e : Usize} (he : b.default = some e) :
    HasScope p e y.scope ∧ Specification.HasType p e b.declared ∧ q.default ≠ none := by
  obtain ⟨literals, hat⟩ := hb.placed
  rw [hat.default] at he
  obtain ⟨ts, hs, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨hyp, node, hd, hn, hsc, hg, -, hf, -⟩ := demand_node h hs rfl rfl
  rw [hy.scope (s := .default F.val x.val) rfl rfl fun _ _ h => by cases h] at hsc
  rw [hy.count rfl] at hf
  refine ⟨⟨node, hn, hsc, hg⟩, ?_, ?_⟩
  · cases hd with
    | default hD hq hdef _ =>
      simp only at hf
      rw [hb.ty] at hf
      exact type_of_fits hn hf
  · cases hd with
    | default hD hq hdef _ =>
      obtain ⟨-, rfl⟩ := one_parameter hy hb hD hq
      rw [hdef]
      simp

/-- The predicates of a parameter. -/
theorem Placed.predicate (h : Valid.Setting t p P S R A N)
    (hb : Placed t p P S R N F x y a b D q) {c : Predicate} (hc : c ∈ b.predicates.val) :
    HasScope p c.condition b.scope ∧ HasKind p c.condition .Boolean := by
  obtain ⟨literals, hat⟩ := hb.placed
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc
  obtain ⟨w, hw⟩ := some_at hat.predicates.1 hj
  rw [(hat.predicates.2 j w c hw hj).2]
  have hs := predicate_terms hb.tree hw
  obtain ⟨hyp, node, hd, hn, hsc, hg, -, hf, -⟩ := demand_node h hs rfl rfl
  rw [hat.predicateScopes] at hsc
  refine ⟨⟨node, hn, hsc, hg⟩, ?_⟩
  cases hd with
  | predicate => exact kind_of_fits (k := .Boolean) hn hf

/-- The family and the owner of a measure parameter, of the tree and of the meaning. -/
theorem Placed.measure (hb : Placed t p P S R N F x y a b D q) {m : MeasureType}
    (hm : measureOf b.declared = some m) {F' : Nat} {ω : Option Meaning.Term}
    (hq : q.measure = some (F', ω)) : a.owner.isSome = ω.isSome := by
  obtain ⟨literals, hat⟩ := hb.placed
  obtain ⟨site, hof⟩ := hb.of
  have hme := hof.measure
  rw [← hat.declared, hm, hq] at hme
  simp only at hme
  have := hme.2
  revert this
  cases a.owner <;> cases ω <;> simp

theorem Placed.owner (h : Valid.Setting t p P S R A N) (hy : Triple t p P S R N F z y D)
    (hb : Placed t p P S R N F x y a b D q) {m : MeasureType} (hm : measureOf b.declared = some m) :
    (∀ path, m.owned = .By path → ∃ e, b.owner = some e ∧ HasScope p e y.scope ∧
      OwnerSpells p e path) ∧ (¬ IsBy m.owned → b.owner = none) := by
  obtain ⟨literals, hat⟩ := hb.placed
  have hmeasured : (S.parameter F.val x.val).base.measured =
      some (writtenMeasure y.parameters.val.length m) := by
    rw [hb.ty, measured_of, hm]
    rfl
  refine ⟨fun path hpath => ?_, fun hno => ?_⟩
  · obtain ⟨ω, hω, -⟩ := hb.typed.fits.owned _ (writtenPath y.parameters.val.length path)
      (numbersOf path.definitions.val) hmeasured (by simp only [writtenMeasure, hpath, writtenOrigin])
    have hsome := hb.measure hm hω
    obtain ⟨o, ho⟩ : ∃ o, a.owner = some o := by
      cases hao : a.owner with
      | none => rw [hao] at hsome; cases hsome
      | some o => exact ⟨o, rfl⟩
    have hs : (Spot.owner F.val x.val).terms t = some o.val := by
      rw [owner_terms hb.tree, ho]
      rfl
    obtain ⟨hyp, node, hd, hn, hsc, hg, hown, hf, hw⟩ := demand_node h hs rfl rfl
    rw [hy.scope (s := .owner F.val x.val) rfl rfl fun _ _ h => by cases h] at hsc
    rw [hy.count rfl] at hf hw
    refine ⟨_, by rw [hat.owner, Places.rootOf, hs]; rfl, ⟨node, hn, hsc, hg⟩, ?_⟩
    cases hd with
    | owner hD hq hqm hmm hone hπ =>
      rw [hmeasured] at hmm
      obtain rfl := Option.some.inj hmm
      simp only [writtenMeasure, hpath, writtenOrigin, Meaning.Origin.one.injEq] at hone
      obtain ⟨rfl, rfl⟩ := hone
      refine ⟨⟨node, hn, ?_⟩, ?_⟩
      · have : (writtenType y.parameters.val.length node.ty).Fits
            (writtenType y.parameters.val.length ⟨none, .Instance path.definitions⟩) := hf
        have hsub := subtype_of this
        obtain ⟨hl, hbase⟩ := hsub
        refine ⟨?_, hbase⟩
        cases hnl : node.ty.list with
        | none => rfl
        | some n => rw [hnl] at hl; exact hl.elim
      · obtain ⟨ls, hls, hsp⟩ := spells_of hw (own_apart h)
          (fun n k hn' => by rw [hn] at hn'; obtain rfl := Option.some.inj hn'; exact hown k)
          (root := path.root) (labels := path.labels.val.map fun l : Usize => l.val) hπ
        have : ls = path.labels.val :=
          List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) hls
        rwa [this] at hsp
  · have hq := hb.typed.fits.unowned _ hmeasured (by
      intro π ds hone
      cases ho : m.owned with
      | By path => exact hno ⟨path, ho⟩
      | None => simp [writtenMeasure, ho, writtenOrigin] at hone
      | Several => simp [writtenMeasure, ho, writtenOrigin] at hone)
    have hsome := hb.measure hm hq
    rw [hat.owner, Places.rootOf, owner_terms hb.tree]
    cases hao : a.owner with
    | none => rfl
    | some o => rw [hao] at hsome; cases hsome

theorem Placed.scoped (h : Valid.Setting t p P S R A N) (hy : Triple t p P S R N F z y D)
    (hb : Placed t p P S R N F x y a b D q) : ParameterScoped p y F x b := by
  obtain ⟨literals, hat⟩ := hb.placed
  obtain ⟨h1, h2⟩ := hb.own
  refine ⟨⟨_, h1, rfl, rfl⟩, ⟨_, h2, rfl, rfl⟩, fun e he => (hb.default h hy he).1, ?_, ?_,
    fun c hc => (hb.predicate h hc).1, ?_⟩
  · obtain ⟨k, hk, hs⟩ := hat.scope
    rw [one_usize hk] at hs
    exact hs
  · obtain ⟨vs, hv, hvs⟩ := hat.binders
    rw [variables_eq hv hvs]
    rfl
  · rw [List.Nodup, List.pairwise_iff_getElem]
    simp only [List.length_map, List.getElem_map]
    intro i j hi hj hij he
    have terms : ∀ (k : Nat) (hk : k < b.predicates.val.length), ∃ ts : List ir.tree.Term,
        (Spot.predicate F.val x.val k).terms t = some ts ∧ 0 < ts.length ∧
        b.predicates.val[k].condition = N.term (.predicate F.val x.val k) (ts.length - 1) := by
      intro k hk
      obtain ⟨w, hw⟩ := some_at hat.predicates.1 (List.getElem?_eq_getElem hk)
      have hs := predicate_terms hb.tree hw
      refine ⟨_, hs, List.length_pos_iff.mpr (h.numbered.trees _ _ hs).nonempty, ?_⟩
      rw [(hat.predicates.2 k w _ hw (List.getElem?_eq_getElem hk)).2, Places.root, hs]
      rfl
    obtain ⟨ts, hs, hl, hi⟩ := terms i hi
    obtain ⟨ts', hs', hl', hj⟩ := terms j hj
    have := (ValidRanking.place_one h.numbered hs hs' (i := ts.length - 1)
      (j := ts'.length - 1) (by omega) (by omega) (by rw [← hi, ← hj, he])).1
    cases this
    omega

theorem Placed.typedAs (h : Valid.Setting t p P S R A N) (hy : Triple t p P S R N F z y D)
    (hb : Placed t p P S R N F x y a b D q) : Specification.ParameterTyped p y.scope b := by
  obtain ⟨literals, hat⟩ := hb.placed
  obtain ⟨h1, h2⟩ := hb.own
  have hty := hb.typed
  rw [hb.ty] at hty
  refine ⟨⟨hy.formed h hty.wellFormed hb.arranged, fun i hi => ?_⟩, ?_, fun m hm => hb.owner h hy hm,
    fun d' hd' => ?_, ?_, ⟨_, h1, subtype_refl _⟩, ⟨_, h2, subtype_refl _⟩,
    fun e he => (hb.default h hy he).2.1, fun c hc => (hb.predicate h hc).2⟩
  · exact hty.noIndex _ _ _ (by rw [base_of, hi]; rfl)
  · by_cases hrow : ∃ d, b.declared.base = .Row d
    · obtain ⟨d, hd⟩ := hrow
      obtain ⟨hr, hdef⟩ := hty.row d.val (by rw [base_of, hd]; rfl)
      refine .inr ⟨fun hl => ?_, ?_⟩
      · rw [WrittenTypes.item_type hl] at hr
        cases hr
      · cases he : b.default with
        | none => rfl
        | some e => exact absurd hdef (hb.default h hy he).2.2
    · exact .inl fun d hd => hrow ⟨d, hd⟩
  · have hr := WrittenTypes.rows_of (c := y.parameters.val.length) hd'
    have hlt : d'.val < P.definitions.length := by
      have hwf := hty.wellFormed
      unfold Meaning.WellFormed at hwf
      generalize writtenType y.parameters.val.length b.declared = T at hr hwf
      cases hr with
      | inst => exact hwf.2 _ (by simp)
      | row =>
        have hF : F.val = d'.val := Option.some.inj hwf
        rw [← hF]
        exact (List.getElem?_eq_some_iff.mp hy.meaning).1
    rw [WrittenTypes.definitions_length h.written] at hlt
    refine ⟨_, List.getElem?_eq_getElem hlt, ?_⟩
    refine provided_of h.written h.writtenSignature h.typed (List.getElem?_eq_getElem hlt)
      (.inr (.inl ⟨F.val, D, x.val, hy.meaning, (List.getElem?_eq_some_iff.mp hb.meaning).1, ?_⟩))
    rw [hb.ty]
    exact hr
  · obtain ⟨vs, hv, hvs⟩ := hat.binders
    refine ⟨_, variables_eq hv hvs, ?_⟩
    rw [hat.declared]
    exact subtype_refl _

end Lemma.Proofs.ValidPrograms

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program ValidNodes ValidPrograms

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-- The premises of a parameter (6.4), and of its place and that of its request value. Its declared type
is well formed by `ParameterTyped`. Its owner is the last term of the spot of its owner, which spells the
path of its origin, with definitions that fit (`Demand.owner`). -/
theorem Setting.parameter (h : Setting t p P S R A N) {d x : Usize} {y : Definition} {b : Parameter}
    (hd : p.definitions.val[d.val]? = some y) (hx : y.parameters.val[x.val]? = some b) :
    ParameterScoped p y d x b ∧ Specification.ParameterTyped p y.scope b := by
  obtain ⟨z, D, hy⟩ := triple h hd
  obtain ⟨a, q, hb⟩ := placed h hy hx
  exact ⟨hb.scoped h hy, hb.typedAs h hy⟩

end Lemma.Proofs.Valid

namespace Lemma.Proofs.ValidPrograms

open Specification Arranging ir.program Valid ValidNodes

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-! ## Applications -/

theorem put_applied {bodies : Nat → Option ir.numbering.Placed} {literal : Nat → Nat → Option Usize}
    {found : Usize} {a : ir.tree.Application} {ps : List Usize} {term : Term}
    (h : Put bodies literal found (.Apply a) ps term) : ∃ y, term = .Apply y ∧ y.name = a.name := by
  cases h with
  | apply _ h2 => exact ⟨_, rfl, h2⟩

theorem listed_apply (h : Valid.Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) {i : Nat} {x : ir.tree.Term} (hx : ts[i]? = some x)
    {a : ir.tree.Application} (ha : x.form = .Apply a) : ∃ node scope y,
      p.terms.val[(N.term s i).val]? = some node ∧ p.scopes.val[node.scope.val]? = some scope ∧
      (definitionOf scope).map (·.val) = s.definition ∧ node.term = .Apply y ∧ y.name = a.name := by
  obtain ⟨term, hn, hput⟩ := tree_at h hs hx
  rw [ha] at hput
  obtain ⟨y, rfl, hy⟩ := put_applied hput
  obtain ⟨scope, hsc, hd, -⟩ := (h.scopeAs hs).1.scope
  exact ⟨_, scope, y, hn, hsc, hd.symm.trans (h.tree.scope s ts hs).definition, rfl, hy⟩

/-! ## Definitions -/

variable {F : Usize} {z : ir.tree.Definition} {y : Definition} {D : Meaning.Definition}

theorem Triple.labels (hy : Triple t p P S R N F z y D) : ((fields y).map (·.1)).Nodup := by
  have hl := hy.typed.labels
  have h1 : y.parameters.val.map (·.label.val) = D.parameters.map (·.label) := by
    have hp := hy.written.parameters
    clear hl
    generalize y.parameters.val.length = c at hp
    generalize y.parameters.val = xs at hp ⊢
    generalize D.parameters = qs at hp ⊢
    induction hp with
    | nil => rfl
    | cons hh _ ih => simp [hh.label, ih]
  have h2 : y.outlets.val.map (·.label.val) = D.results.map (·.label) := by
    have hp := hy.written.results
    clear hl h1
    generalize y.parameters.val.length = c at hp
    generalize y.outlets.val = xs at hp ⊢
    generalize D.results = qs at hp ⊢
    induction hp with
    | nil => rfl
    | cons hh _ ih => simp [hh.1, ih]
  refine List.Nodup.of_map (fun u : Usize => u.val) ?_
  rw [← h1, ← h2] at hl
  simpa [fields, List.map_map, Function.comp_def] using hl

theorem Triple.result (h : Valid.Setting t p P S R A N) (hy : Triple t p P S R N F z y D) {o : Outlet}
    (ho : o ∈ y.outlets.val) : HasScope p o.body y.scope ∧ WellFormedType p y.scope o.declared ∧
      Specification.HasType p o.body o.declared := by
  obtain ⟨literals, first, last, before, after, hat⟩ := hy.placed
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp ho
  obtain ⟨w, hw⟩ := some_at hat.outlets.1 hr
  obtain ⟨q, hq⟩ := some_at hy.of.results.length_eq hw
  have hty := h.writtenSignature.result _ _ y o hy.program hr
  have hwf := (hy.typed.results r q hq).1
  rw [hty] at hwf
  have hs := result_terms hy.tree hw
  obtain ⟨hyp, node, hd, hn, hsc, hg, -, hf, -⟩ := demand_node h hs rfl rfl
  rw [hy.scope (s := .result F.val r) rfl rfl fun _ _ h => by cases h] at hsc
  rw [hy.count rfl] at hf
  rw [(hat.outlets.2 r w o hw hr).2.2]
  refine ⟨⟨node, hn, hsc, hg⟩, hy.formed h hwf
    ((types_arranged h y (List.mem_of_getElem? hy.program)).2 o ho), ?_⟩
  cases hd with
  | result =>
    simp only at hf
    rw [hty] at hf
    exact type_of_fits hn hf

/-- A term that fits the type of an implicit parameter has it: the type has no path. -/
theorem implicit_fits (h : Valid.Setting t p P S R A N) {g c : Nat} {i : Implicit}
    (hg : p.implicits.val[g]? = some i) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) (hf : (writtenType c node.ty).Fits (S.implicit g)) :
    Specification.HasType p e i.declared := by
  have hty := h.writtenSignature.implicit g i hg
  obtain ⟨T, hT⟩ := some_at h.written.implicits.length_eq hg
  have hfree := (h.typed.implicits g T hT).1.2
  rw [hty] at hf hfree
  rw [← free_written (c := 0) (c' := c) hfree] at hf
  exact type_of_fits hn hf

theorem Triple.provider (h : Valid.Setting t p P S R A N) (hy : Triple t p P S R N F z y D)
    {b : Provider} (hb : b ∈ y.providers.val) : HasScope p b.term y.provider_scope ∧
      ∃ i, p.implicits.val[b.implicit.val]? = some i ∧ i.fixed = false ∧
        Specification.HasType p b.term i.declared := by
  obtain ⟨literals, first, last, before, after, hat⟩ := hy.placed
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨w, hw⟩ := some_at hat.providers.1 hj
  obtain ⟨⟨g, e⟩, hq⟩ := some_at hy.written.providers.length_eq hj
  have hg : b.implicit.val = g := (forall_at hy.written.providers hj hq).1
  have hty := hy.typed.providers (g, e) (List.mem_of_getElem? hq)
  simp only at hty
  have hlt := hty.1
  rw [WrittenTypes.implicits_length h.written, ← hg] at hlt
  have hs := provider_terms hy.tree hw
  obtain ⟨hyp, node, hd, hn, hsc, hgiv, -, hf, -⟩ := demand_node h hs rfl rfl
  rw [hy.scope (s := .provider F.val j) rfl rfl fun _ _ h => by cases h] at hsc
  rw [(hat.providers.2 j w b hw hj).2]
  refine ⟨⟨node, hn, hsc, hgiv⟩, _, List.getElem?_eq_getElem hlt, ?_, ?_⟩
  · have := h.writtenSignature.fixed b.implicit.val _ (List.getElem?_eq_getElem hlt)
    have hnf := hty.2.1
    rw [← hg, this] at hnf
    simpa using hnf
  · cases hd with
    | provider hD hp =>
      rw [hy.meaning] at hD
      obtain rfl := Option.some.inj hD
      rw [hq] at hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp)
      rw [← hg] at hf
      exact implicit_fits h (List.getElem?_eq_getElem hlt) hn hf

theorem Triple.ascending (h : Valid.Setting t p P S R A N) (hy : Triple t p P S R N F z y D) :
    y.providers.val.Pairwise fun a b => a.implicit.val < b.implicit.val := by
  obtain ⟨literals, first, last, before, after, hat⟩ := hy.placed
  have ha := h.arranged.providers z (List.mem_of_getElem? hy.tree)
  have he : z.providers.val.map (·.implicit) = y.providers.val.map (·.implicit) := by
    refine List.ext_getElem? fun i => ?_
    cases hi : y.providers.val[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hi
      simp only [List.getElem?_map, hi]
      rw [List.getElem?_eq_none_iff.mpr (by rw [← hat.providers.1]; exact this)]
      rfl
    | some b =>
      obtain ⟨w, hw⟩ := some_at hat.providers.1 hi
      simp [hi, hw, (hat.providers.2 i w b hw hi).1]
  rw [he] at ha
  have hp := List.pairwise_map.mp ha
  exact hp

/-! ## Elements -/

theorem written_find {c : Nat} {e : Usize} {T : Meaning.Term} {node : Node} {a : Each} {y : Usize}
    (h : WrittenTerm p c e T) (hn : p.terms.val[e.val]? = some node) (ht : node.term = .Each a)
    (ha : a.operator = .Find y) : ∃ l b, T = .each .find l b := by
  have hf := WrittenTypes.form_at h hn
  rw [ht] at hf
  cases hf with
  | each hop =>
    rw [ha] at hop
    cases hop
    exact ⟨_, _, rfl⟩
  | total hop =>
    rw [ha] at hop
    cases hop
  | loose hop =>
    rw [ha] at hop
    cases hop

/-! ## Families -/

theorem scales_sorted (t : ir.tree.Program) :
    (scaleSpots t).Pairwise fun a b => a.1 ≤ b.1 := by
  unfold scaleSpots
  rw [List.pairwise_flatMap]
  constructor
  · intro x _
    rw [List.pairwise_map]
    exact List.pairwise_of_forall fun _ _ => le_rfl
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    simp only [List.getElem_zipIdx]
    omega

theorem scale_spot {a : Nat × Nat × ir.tree.DefinedScale} (h : a ∈ scaleSpots t) :
    ∃ z, t.definitions.val[a.1]? = some z ∧ z.scales.val[a.2.1]? = some a.2.2 := by
  obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  rw [List.mem_zipIdx_iff_getElem?] at hx hw
  exact ⟨_, hx, hw⟩

/-- The scale of a unit, of the tree, of the program and of the meaning. -/
theorem unit_known (h : Valid.Setting t p P S R A N) {F : Nat} {y : Family}
    (hF : p.families.val[F]? = some y) {unit : ir.program.Unit} (hu : unit ∈ y.units.val) :
    ∃ (u : Nat) (f : ir.tree.Family) (a : ir.tree.Scale) (s : Meaning.Scale),
      f ∈ t.families.val ∧ a ∈ f.units.val ∧ ScaleAt t N F u a unit.scale ∧
      WrittenScale p unit.scale s ∧ P.unit F u = some s ∧ Meaning.ScaleTyped P S (some R) F u s := by
  obtain ⟨hl, hall⟩ := h.numbered.families
  obtain ⟨f, hf⟩ := some_at hl hF
  obtain ⟨-, hul, hus⟩ := hall F f y hf hF
  obtain ⟨u, hu⟩ := List.mem_iff_getElem?.mp hu
  obtain ⟨a, ha⟩ := some_at hul hu
  obtain ⟨scales, hs⟩ := some_at h.written.families.length_eq hF
  have hsc := forall_at h.written.families hF hs
  obtain ⟨s, hsu⟩ := some_at hsc.length_eq hu
  have hunit : P.unit F u = some s := by
    simp [Meaning.Program.unit, hs, hsu]
  exact ⟨u, f, a, s, List.mem_of_getElem? hf, List.mem_of_getElem? ha, hus u a unit ha hu,
    forall_at hsc hu hsu, hunit, h.typed.units F u s hunit⟩

/-- A scale that definitions give. -/
theorem declarer_known (h : Valid.Setting t p P S R A N) {F u : Nat} {a : ir.tree.Scale}
    {ds : alloc.vec.Vec Declarer} (hs : ScaleAt t N F u a (.Dynamic ds)) {x : Declarer}
    (hx : x ∈ ds.val) : (∃ y, p.definitions.val[x.definition.val]? = some y ∧
      HasScope p x.term y.scope) ∧ HasKind p x.term .Number := by
  cases hs with
  | dynamic hm =>
    have hmem : (x.definition.val, x.term) ∈ ds.val.map fun x => (x.definition.val, x.term) :=
      List.mem_map_of_mem hx
    rw [hm] at hmem
    obtain ⟨⟨f, j, sc⟩, ha, he⟩ := List.mem_map.mp hmem
    obtain ⟨hdef, hterm⟩ := Prod.mk.inj he
    simp only at hdef hterm
    obtain ⟨z, hz, hj⟩ := scale_spot (List.mem_of_mem_filter ha)
    simp only at hz hj
    obtain ⟨F', y, rfl, hy, -⟩ := definition_from h hz
    obtain ⟨z', D, hT⟩ := triple h hy
    obtain ⟨hyp, node, hd, hn, hsc, hg, -, hf, -⟩ := demand_node h (scale_terms hz hj) rfl rfl
    rw [hT.scope (s := .scale F'.val j) rfl rfl fun _ _ h => by cases h] at hsc
    rw [← hdef, ← hterm]
    refine ⟨⟨y, hy, node, hn, hsc, hg⟩, ?_⟩
    cases hd with
    | scale => exact kind_of_fits (k := .Number) hn hf

theorem declarers_ascending {F u : Nat} {a : ir.tree.Scale}
    {ds : alloc.vec.Vec Declarer} (hs : ScaleAt t N F u a (.Dynamic ds))
    (hn : (ds.val.map (·.definition.val)).Nodup) :
    ds.val.Pairwise fun a b => a.definition.val < b.definition.val := by
  cases hs with
  | dynamic hm =>
    have he : ds.val.map (·.definition.val) = ((scaleSpots t).filter fun a =>
        a.2.2.family.val = F ∧ a.2.2.unit.val = u).map (·.1) := by
      have := congrArg (List.map Prod.fst) hm
      simpa [List.map_map, Function.comp_def] using this
    have hle : (ds.val.map (·.definition.val)).Pairwise (· ≤ ·) := by
      rw [he]
      exact List.pairwise_map.mpr ((scales_sorted t).filter _)
    have hlt : (ds.val.map (·.definition.val)).Pairwise (· < ·) :=
      (hle.and hn).imp fun h => lt_of_le_of_ne h.1 h.2
    exact List.pairwise_map.mp hlt

theorem scale_names {ds : List Declarer} {xs : List (Nat × Meaning.Term)}
    (h : List.Forall₂ (fun d x => d.definition.val = x.1 ∧ ∃ definition,
      p.definitions.val[d.definition.val]? = some definition ∧
      WrittenTerm p definition.parameters.val.length d.term x.2) ds xs) :
    ds.map (·.definition.val) = xs.map (·.1) := by
  induction h with
  | nil => rfl
  | cons hh _ ih => simp [hh.1, ih]

end Lemma.Proofs.ValidPrograms

namespace Lemma.Proofs.Valid

open Specification Arranging ir.program ValidNodes ValidPrograms

variable {t : ir.tree.Program} {p : Program} {P : Meaning.Program} {S : Meaning.Signature}
  {R : Meaning.Ranking} {A : Spot → SpotInfo} {N : Places}

/-- The premises of a definition (5.1, 6.1, 6.4). The labels are distinct by `DefinitionTyped.labels`,
providers ascend as they are arranged, and are not of fixed implicit parameters. The result terms and the
provider terms are the last terms of their spots, with types that fit (`Demand`). -/
theorem Setting.definition (h : Setting t p P S R A N) {d : Usize} {y : Definition}
    (hd : p.definitions.val[d.val]? = some y) :
    DefinitionScoped p d y ∧ Specification.DefinitionTyped p y := by
  obtain ⟨z, D, hy⟩ := triple h hd
  obtain ⟨literals, first, last, before, after, hat⟩ := hy.placed
  refine ⟨⟨hat.scope, hat.providerScope, ?_, ?_, hy.labels, fun x b hx => (h.parameter hd hx).1,
    fun o ho => (hy.result h ho).1, ⟨fun b hb => ?_, hy.ascending h⟩, fun i e he => ?_⟩,
    fun b hb => ?_, fun o ho => (hy.result h ho).2, fun b hb => ?_⟩
  · obtain ⟨vs, hv, hvs⟩ := hat.binders
    exact variables_eq hv hvs
  · obtain ⟨vs, hv, hvs⟩ := hat.providerBinders
    exact variables_eq hv hvs
  · obtain ⟨h1, i, h2, h3, -⟩ := hy.provider h hb
    exact ⟨h1, i, h2, h3⟩
  · obtain ⟨s, ts, j, x, a, hs, hts, hx, ha, hname, rfl⟩ := hat.listed i e he
    obtain ⟨node, scope, y', hn, hsc, hdef, hterm, hy'⟩ := listed_apply h hts hx ha
    refine ⟨node, scope, y', hn, hsc, ?_, hterm, by rw [hy', hname]⟩
    rw [hs] at hdef
    obtain ⟨d', hd', hval⟩ := Option.map_eq_some_iff.mp hdef
    rw [hd', one_usize hval]
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
    obtain ⟨x, rfl⟩ := usize_of _ (List.getElem?_eq_some_iff.mp hj).1
    exact (h.parameter hd hj).2
  · obtain ⟨-, i, h2, -, h3⟩ := hy.provider h hb
    exact ⟨i, h2, h3⟩

/-- The premises of an implicit parameter. -/
theorem Setting.implicit (h : Setting t p P S R A N) {g : Nat} {i : Implicit}
    (hg : p.implicits.val[g]? = some i) : HasScope p i.root 0#usize ∧ Specification.Free i.declared ∧
      WellFormedType p 0#usize i.declared ∧ Specification.HasType p i.root i.declared := by
  obtain ⟨hl, hall⟩ := h.numbered.implicits
  obtain ⟨w, hw⟩ := some_at hl hg
  obtain ⟨hdec, -, hroot⟩ := hall g w i hw hg
  obtain ⟨T, hT⟩ := some_at h.written.implicits.length_eq hg
  obtain ⟨hfree, hwf, -⟩ := h.typed.implicits g T hT
  have hty := h.writtenSignature.implicit g i hg
  rw [hty] at hfree hwf
  obtain ⟨hyp, node, hd, hn, hsc, hgiv, -, hf, -⟩ := demand_node h (root_terms hw) rfl rfl
  rw [h.numbered.rootScopes] at hsc
  rw [hroot]
  refine ⟨⟨node, hn, hsc, hgiv⟩, free_of hfree, ?_, ?_⟩
  · refine formed_of h.written (scope_root h (Γ := Meaning.Scope.root) rfl rfl rfl) ?_ ?_
    · rw [count_root rfl]
      exact hwf
    · rw [hdec]
      exact h.arranged.types _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? hw)))
  · cases hd with
    | root => exact implicit_fits h hg hn hf

/-- The premises of a family. The scales of a unit are those of definitions in order, each definition
once (`ScaleTyped`), so the definitions ascend. A literal scale is in lowest terms, as it is arranged, and
within the limit. -/
theorem Setting.family (h : Setting t p P S R A N) {F : Nat} {y : Family}
    (hF : p.families.val[F]? = some y) : FamilyScoped p y ∧ FamilyTyped p y := by
  refine ⟨fun unit hu ds hds => ?_, fun unit hu => ?_⟩
  · obtain ⟨u, f, a, s, -, -, hat, hw, -, hty⟩ := unit_known h hF hu
    rw [hds] at hat hw
    cases hw with
    | dynamic hall =>
      obtain ⟨hne, hnd, -⟩ := hty
      rw [← scale_names hall] at hnd
      refine ⟨fun he => ?_, fun x hx => (declarer_known h hat hx).1, declarers_ascending hat hnd⟩
      rw [he] at hall
      exact hne (List.forall₂_nil_left_iff.mp hall)
  · obtain ⟨u, f, a, s, hf, ha, hat, hw, -, hty⟩ := unit_known h hF hu
    generalize unit.scale = scale at hat hw ⊢
    cases scale with
    | Literal r =>
      cases hat with
      | literal =>
        cases hw with
        | literal => exact ⟨scalar_exact (h.arranged.families f hf _ ha) hty.2, hty.1⟩
    | Dynamic ds => exact fun x hx => (declarer_known h hat hx).2

/-- The premises of the program. The root definition leaves no instance parameter open
(`provided_of`). -/
theorem Setting.root (h : Setting t p P S R A N) : RootScoped p ∧ RootTyped p := by
  have hlt : p.root.val < p.definitions.val.length := by
    rw [h.written.root, ← WrittenTypes.definitions_length h.written]
    exact h.typed.root
  obtain ⟨htop, vs, hv, hvs⟩ := h.numbered.top
  refine ⟨⟨htop, h.numbered.binders, variables_eq hv hvs, hlt, fun i e he => ?_, fun s e d hs => ?_⟩,
    _, List.getElem?_eq_getElem hlt, ?_⟩
  · obtain ⟨s, ts, j, x, a, hs, hts, hx, ha, hname, rfl⟩ := h.numbered.listed i e he
    obtain ⟨node, scope, y', hn, hsc, hdef, hterm, hy'⟩ := listed_apply h hts hx ha
    refine ⟨node, scope, y', hn, hsc, ?_, hterm, by rw [hy', hname]⟩
    rw [hs] at hdef
    exact Option.map_eq_none_iff.mp hdef
  · obtain ⟨s', ts, i, x, b, hd, hts, hx, hb, hσ, rfl⟩ := h.numbered.bodies s.val e d hs
    obtain ⟨term, hn, hput⟩ := tree_at h hts hx
    obtain ⟨a, rfl, -⟩ := put_body hput hb
    obtain ⟨b', pl, hb', hpl, -, hsc, -⟩ := put_each hput
    rw [hb] at hb'
    obtain rfl := Option.some.inj hb'
    obtain ⟨f, us, hf, -, rfl⟩ := body_place hpl
    rw [hd] at hf
    obtain rfl := Option.some.inj hf
    exact ⟨_, a, hn, rfl, by rw [hsc]; exact (one_usize hσ).symm⟩
  · exact provided_of h.written h.writtenSignature h.typed (List.getElem?_eq_getElem hlt)
      (.inr (.inr h.written.root))

/-- The premises of the place of a parameter and of that of its request value. -/
theorem Setting.own (h : Setting t p P S R A N) {d x : Usize} {y : Definition} {b : Parameter}
    (hd : p.definitions.val[d.val]? = some y) (hx : y.parameters.val[x.val]? = some b) {e : Usize}
    {node : Node} (hn : p.terms.val[e.val]? = some node) (hs : node.scope = y.scope)
    (hty : node.ty = b.declared)
    (he : e = b.term ∧ node.term = .Parameter x ∨ e = b.given ∧ node.term = .Given x) :
    Scoped p e node ∧ WellFormedType p node.scope node.ty ∧ Typed p node := by
  obtain ⟨z, D, hy⟩ := triple h hd
  obtain ⟨literals, first, last, before, after, hat⟩ := hy.placed
  have hpar : scopeParameter p (.Definition d) x = some b := by
    simp [scopeParameter, hd, hx]
  rw [hs, hty]
  refine ⟨⟨.Definition d, by rw [hs]; exact hat.scope, ?_, ?_⟩, (h.parameter hd hx).2.1.1, ?_⟩
  · rcases he with ⟨-, ht⟩ | ⟨-, ht⟩ <;> simp [ht, parts]
  · rcases he with ⟨he, ht⟩ | ⟨he, ht⟩ <;> rw [ht] <;> exact ⟨b, hpar, he.symm⟩
  · obtain ⟨a, q, hb⟩ := placed h hy hx
    unfold Typed
    rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have hown := hb.own.1
      rw [hn] at hown
      obtain rfl := Option.some.inj hown
      exact ⟨_, b, hat.scope, hpar, subtype_refl _⟩
    · have hown := hb.own.2
      rw [hn] at hown
      obtain rfl := Option.some.inj hown
      exact ⟨_, b, hat.scope, hpar, subtype_refl _⟩

/-- The premises of the element of a `find`: the variable has the type of the elements of its list,
which is what the rule gives the operator. Its type is well formed in the scope of the operator, and so in
that of its body. -/
theorem Setting.element (h : Setting t p P S R A N) {s : Spot} {ts : List ir.tree.Term} {i : Nat}
    {x : ir.tree.Term} {info : Info} {a : Each} {e : Usize} {node each : Node}
    (hn : p.terms.val[e.val]? = some node) (hs : s.terms t = some ts) (hx : ts[i]? = some x)
    (hi : (A s).infos[i]? = some info) (hea : p.terms.val[(N.term s i).val]? = some each)
    (ht : each.term = .Each a) (hf : a.operator = .Find e) (hsc : node.scope = a.scope)
    (hty : node.ty = x.ty) {k : Usize} (hk : node.term = .Binder k)
    (hl : k.val = (variablesOf p (N.scope s)).length) :
    Scoped p e node ∧ WellFormedType p node.scope node.ty ∧ Typed p node := by
  obtain ⟨each', hea', hscope, htype, ha⟩ := h.node hs hx hi
  rw [hea] at hea'
  obtain rfl := Option.some.inj hea'
  obtain ⟨hyp, hbody, -, hsb, -, -⟩ := ha.body a ht
  obtain ⟨n, hn', -, hnty, -⟩ := ha.element a e ht hf
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  obtain ⟨l, b, hT⟩ := written_find ha.term hea ht hf
  have hr := ha.rule
  rw [hbody, hT] at hr
  generalize hτ : writtenType _ each.ty = τ at hr
  generalize info.parts = ps at hr
  generalize info.literals = ls at hr
  have hformed := ha.formed
  rw [hτ] at hformed
  have hout := congrArg List.length ha.scope.binders
  rw [hscope, List.length_map, ← hl] at hout
  cases hr with
  | @find _ _ E _ _ =>
    have hv := congrArg (·[k.val]?) hsb.binders
    have hlast : (((A s).scope.at info.level).bind E).binders[k.val]? = some (.item E) := by
      simp [Meaning.Scope.bind, ← hout]
    simp only [hlast, List.getElem?_map] at hv
    obtain ⟨v, hv, hdec⟩ := Option.map_eq_some_iff.mp hv.symm
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨scope, hs', -⟩ := hsb.scope
      refine ⟨scope, by rw [hsc]; exact hs', by simp [hk, parts], ?_⟩
      rw [hk]
      rw [hsc]
      exact (List.getElem?_eq_some_iff.mp hv).1
    · rw [hsc, hty, ← htype]
      refine formed_of h.written hsb ?_ ha.arranged
      have : writtenType (WrittenTypes.countOf p (((A s).scope.at info.level).bind E)) each.ty =
        .item E := hτ
      rw [this]
      exact WrittenTypes.type_more (Γ := (A s).scope.at info.level)
        (Γ' := ((A s).scope.at info.level).bind E) rfl (by simp [Meaning.Scope.bind]) hformed
    · unfold Typed
      rw [hk]
      refine ⟨v, by rw [hsc]; exact hv, ?_⟩
      rw [hnty]
      refine subtype_of (c := WrittenTypes.countOf p ((A s).scope.at info.level)) ?_
      rw [hτ]
      have : writtenType (WrittenTypes.countOf p ((A s).scope.at info.level)) v.declared = .item E := hdec
      rw [this]
      exact WrittenTypes.type_refl _

/-- Every node holds its premises, but for the ranking. -/
theorem Setting.nodes (h : Setting t p P S R A N) {e : Usize} {node : Node}
    (hn : p.terms.val[e.val]? = some node) :
    Scoped p e node ∧ WellFormedType p node.scope node.ty ∧ Typed p node := by
  rcases h.cases hn with ⟨s, ts, i, x, info, hs, hx, hi, rfl⟩ | ⟨f, x, y, b, hf, hx, hsc, hty, he⟩ |
    ⟨s, ts, i, x, info, a, hs, hx, hi, each, hea, ht, hf, hsc, hty, k, hk, hl⟩
  · obtain ⟨node', hn', -, -, ha⟩ := h.node hs hx hi
    rw [hn] at hn'
    obtain rfl := Option.some.inj hn'
    exact ⟨node_scoped ha, node_formed ha, node_typed ha⟩
  · exact h.own hf hx hn hsc hty he
  · exact h.element hn hs hx hi hea ht hf hsc hty hk hl

end Lemma.Proofs.Valid
