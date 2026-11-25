import Proofs.ValidDefinitionsCounts

/-! One definition, written down as pieces (part 1b of `TreesValid`). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace Lemma.Proofs.ValidDefinitions

open Specification Arranging ir.program Valid
open TreesAccepted (bind_iff ok_inj loop_partial index_partial next_partial each_partial)

theorem len_eq {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by
  simp

/-! ## Spots -/

theorem map_zip_terms {α : Type} (g : α → List ir.tree.Term) (s : Nat → Spot) (l : List α) (n : Nat) :
    ((l.zipIdx n).map fun q => (s q.2, g q.1)).flatMap (·.2) = l.flatMap g := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => rw [List.zipIdx_cons, List.map_cons, List.flatMap_cons, ih, List.flatMap_cons]

theorem option_terms (s : Spot) (o : Option (alloc.vec.Vec ir.tree.Term)) :
    (o.toList.map fun e => (s, e.val)).flatMap (·.2) = o.toList.flatMap (·.val) := by
  cases o <;> rfl

theorem parameter_terms (f x : Nat) (z : ir.tree.Parameter) :
    (parameterSpots f x z).flatMap (·.2) = parameterTerms z := by
  unfold parameterSpots parameterTerms
  rw [List.flatMap_append, List.flatMap_append, option_terms, option_terms, List.flatMap_append,
    map_zip_terms (fun a : ir.tree.Predicate => a.condition.val) (fun c => .predicate f x c),
    List.append_assoc]

theorem parameters_terms (f : Nat) (zs : List ir.tree.Parameter) (n : Nat) :
    ((zs.zipIdx n).flatMap fun q => parameterSpots f q.2 q.1).flatMap (·.2) =
      zs.flatMap parameterTerms := by
  induction zs generalizing n with
  | nil => rfl
  | cons z zs ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_append, ih, parameter_terms,
      List.flatMap_cons]

/-- The terms of a definition are those of its spots. -/
theorem spotList_terms (f : Nat) (z : ir.tree.Definition) :
    (spotList f z).flatMap (·.2) = definitionTerms z := by
  unfold spotList definitionTerms bodySpots parametersSpots
  simp only [List.flatMap_append, parameters_terms]
  rw [map_zip_terms (fun a : ir.tree.Body => a.terms.val) (fun i => .body f i),
    map_zip_terms (fun a : ir.tree.Outlet => a.body.val) (fun i => .result f i),
    map_zip_terms (fun a : ir.tree.Provider => a.term.val) (fun i => .provider f i),
    map_zip_terms (fun a : ir.tree.DefinedScale => a.term.val) (fun i => .scale f i),
    map_zip_terms (fun a : ir.tree.Literal => a.terms.val) (fun i => .literal f i)]
  simp only [List.append_assoc]

theorem mem_map_zip {α : Type} {g : α → List ir.tree.Term} {s : Nat → Spot} {l : List α}
    {q : Spot × List ir.tree.Term} :
    q ∈ (l.zipIdx.map fun q => (s q.2, g q.1)) ↔ ∃ i a, l[i]? = some a ∧ q = (s i, g a) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a, i⟩, h, rfl⟩
    exact ⟨i, a, List.mem_zipIdx_iff_getElem?.mp h, rfl⟩
  · rintro ⟨i, a, h, rfl⟩
    exact ⟨(a, i), List.mem_zipIdx_iff_getElem?.mpr h, rfl⟩

theorem mem_parameter {f x : Nat} {z : ir.tree.Parameter} {q : Spot × List ir.tree.Term} :
    q ∈ parameterSpots f x z ↔ (∃ e, z.default = some e ∧ q = (.default f x, e.val)) ∨
      (∃ e, z.owner = some e ∧ q = (.owner f x, e.val)) ∨
      ∃ c y, z.predicates.val[c]? = some y ∧ q = (.predicate f x c, y.condition.val) := by
  unfold parameterSpots
  rw [List.mem_append, List.mem_append, mem_map_zip (g := fun a : ir.tree.Predicate =>
    a.condition.val) (s := fun c => .predicate f x c)]
  simp only [List.mem_map, Option.mem_toList, eq_comm]

theorem mem_parameters {f : Nat} {zs : List ir.tree.Parameter} {q : Spot × List ir.tree.Term} :
    q ∈ parametersSpots f zs ↔ ∃ x z, zs[x]? = some z ∧ q ∈ parameterSpots f x z := by
  unfold parametersSpots
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨z, x⟩, h, hq⟩
    exact ⟨x, z, List.mem_zipIdx_iff_getElem?.mp h, hq⟩
  · rintro ⟨x, z, h, hq⟩
    exact ⟨(z, x), List.mem_zipIdx_iff_getElem?.mpr h, hq⟩

/-- The spots of a definition, with their terms. -/
theorem mem_spotList {t : ir.tree.Program} {f : Nat} {z : ir.tree.Definition}
    (hz : t.definitions.val[f]? = some z) {s : Spot} {ts : List ir.tree.Term} :
    (s, ts) ∈ spotList f z ↔ s.definition = some f ∧ s.terms t = some ts := by
  unfold spotList bodySpots
  simp only [List.mem_append, mem_parameters, mem_parameter]
  rw [mem_map_zip (g := fun a : ir.tree.Body => a.terms.val) (s := fun i => .body f i),
    mem_map_zip (g := fun a : ir.tree.Outlet => a.body.val) (s := fun i => .result f i),
    mem_map_zip (g := fun a : ir.tree.Provider => a.term.val) (s := fun i => .provider f i),
    mem_map_zip (g := fun a : ir.tree.DefinedScale => a.term.val) (s := fun i => .scale f i),
    mem_map_zip (g := fun a : ir.tree.Literal => a.terms.val) (s := fun i => .literal f i)]
  constructor
  · rintro (⟨i, a, h, hq⟩ | ⟨x, p, hp, ⟨e, he, hq⟩ | ⟨e, he, hq⟩ | ⟨c, y, hy, hq⟩⟩ | ⟨i, a, h, hq⟩ |
      ⟨i, a, h, hq⟩ | ⟨i, a, h, hq⟩ | ⟨i, a, h, hq⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq <;>
      refine ⟨rfl, ?_⟩ <;> simp_all [Spot.terms, Spot.parameterAt]
  · rintro ⟨hd, ht⟩
    cases s with
    | root g => simp [Spot.definition] at hd
    | body f' b =>
      obtain rfl : f' = f := by simpa [Spot.definition] using hd
      simp only [Spot.terms, hz, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.some.injEq] at ht
      obtain ⟨a, ha, rfl⟩ := ht
      exact .inl ⟨b, a, ha, rfl⟩
    | default f' x =>
      obtain rfl : f' = f := by simpa [Spot.definition] using hd
      simp only [Spot.terms, Spot.parameterAt, hz, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.some.injEq] at ht
      obtain ⟨p, hp, e, he, rfl⟩ := ht
      exact .inr (.inl ⟨x, p, hp, .inl ⟨e, he, rfl⟩⟩)
    | owner f' x =>
      obtain rfl : f' = f := by simpa [Spot.definition] using hd
      simp only [Spot.terms, Spot.parameterAt, hz, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.some.injEq] at ht
      obtain ⟨p, hp, e, he, rfl⟩ := ht
      exact .inr (.inl ⟨x, p, hp, .inr (.inl ⟨e, he, rfl⟩)⟩)
    | predicate f' x c =>
      obtain rfl : f' = f := by simpa [Spot.definition] using hd
      simp only [Spot.terms, Spot.parameterAt, hz, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff, Option.some.injEq] at ht
      obtain ⟨p, hp, e, he, rfl⟩ := ht
      exact .inr (.inl ⟨x, p, hp, .inr (.inr ⟨c, e, he, rfl⟩)⟩)
    | result f' r =>
      obtain rfl : f' = f := by simpa [Spot.definition] using hd
      simp only [Spot.terms, hz, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.some.injEq] at ht
      obtain ⟨a, ha, rfl⟩ := ht
      exact .inr (.inr (.inl ⟨r, a, ha, rfl⟩))
    | provider f' r =>
      obtain rfl : f' = f := by simpa [Spot.definition] using hd
      simp only [Spot.terms, hz, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.some.injEq] at ht
      obtain ⟨a, ha, rfl⟩ := ht
      exact .inr (.inr (.inr (.inl ⟨r, a, ha, rfl⟩)))
    | scale f' r =>
      obtain rfl : f' = f := by simpa [Spot.definition] using hd
      simp only [Spot.terms, hz, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.some.injEq] at ht
      obtain ⟨a, ha, rfl⟩ := ht
      exact .inr (.inr (.inr (.inr (.inl ⟨r, a, ha, rfl⟩))))
    | literal f' r =>
      obtain rfl : f' = f := by simpa [Spot.definition] using hd
      simp only [Spot.terms, hz, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.some.injEq] at ht
      obtain ⟨a, ha, rfl⟩ := ht
      exact .inr (.inr (.inr (.inr (.inr ⟨r, a, ha, rfl⟩))))

/-! ### Every spot once -/

/-- The list that a spot is in, and its place in it. -/
def rank : Spot → Nat × Nat × Nat × Nat
  | .body _ b => (0, b, 0, 0)
  | .default _ x => (1, x, 0, 0)
  | .owner _ x => (1, x, 1, 0)
  | .predicate _ x c => (1, x, 2, c)
  | .result _ r => (2, r, 0, 0)
  | .provider _ i => (3, i, 0, 0)
  | .scale _ i => (4, i, 0, 0)
  | .literal _ k => (5, k, 0, 0)
  | .root g => (6, g, 0, 0)

theorem map_zip_nodup {α : Type} (g : α → List ir.tree.Term) (s : Nat → Spot) (l : List α)
    (hs : ∀ i j, s i = s j → i = j) : ((l.zipIdx.map fun q => (s q.2, g q.1)).map (·.1)).Nodup := by
  have : (l.zipIdx.map fun q => (s q.2, g q.1)).map (·.1) = (l.zipIdx.map (·.2)).map s := by
    rw [List.map_map, List.map_map]
    rfl
  rw [this, List.zipIdx_map_snd]
  exact List.Nodup.map (fun i j h => hs i j h) (List.nodup_range' ..)

theorem mem_fst {l : List (Spot × List ir.tree.Term)} {s : Spot} (h : s ∈ l.map (·.1)) :
    ∃ ts, (s, ts) ∈ l := by
  obtain ⟨⟨s', ts⟩, hm, rfl⟩ := List.mem_map.mp h
  exact ⟨ts, hm⟩

theorem parameter_nodup (f x : Nat) (z : ir.tree.Parameter) :
    ((parameterSpots f x z).map (·.1)).Nodup := by
  unfold parameterSpots
  rw [List.map_append, List.map_append]
  refine List.nodup_append.mpr ⟨?_, List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · cases z.default <;> simp
  · cases z.owner <;> simp
  · exact map_zip_nodup (fun a : ir.tree.Predicate => a.condition.val) (.predicate f x ·) _ (fun i j h => (Spot.predicate.inj h).2.2)
  · intro a ha b hb
    cases ho : z.owner <;> rw [ho] at ha <;> simp at ha
    simp at hb
    obtain ⟨_, _, _, rfl⟩ := hb
    subst ha
    simp
  · intro a ha b hb
    cases ho : z.default <;> rw [ho] at ha <;> simp at ha
    subst ha
    rcases List.mem_append.mp hb with hb | hb <;> simp at hb
    · obtain ⟨_, _, rfl⟩ := hb
      simp
    · obtain ⟨_, _, _, rfl⟩ := hb
      simp

theorem parameters_nodup (f : Nat) (zs : List ir.tree.Parameter) (n : Nat) :
    (((zs.zipIdx n).flatMap fun q => parameterSpots f q.2 q.1).map (·.1)).Nodup := by
  induction zs generalizing n with
  | nil => simp
  | cons z zs ih =>
    rw [List.zipIdx_cons, List.flatMap_cons, List.map_append]
    refine List.nodup_append.mpr ⟨parameter_nodup f n z, ih (n + 1), ?_⟩
    have hr : ∀ {x : Nat} {z : ir.tree.Parameter} {s : Spot},
        s ∈ (parameterSpots f x z).map (·.1) → (rank s).2.1 = x := by
      intro x z s h
      obtain ⟨ts, h⟩ := mem_fst h
      rcases mem_parameter.mp h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;>
        obtain ⟨rfl, -⟩ := Prod.mk.inj h <;> rfl
    rintro a ha b hb rfl
    have h1 := hr ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    obtain ⟨⟨z', x⟩, hx, hq⟩ := List.mem_flatMap.mp hq
    have h2 := hr (List.mem_map_of_mem hq)
    have := (List.mem_zipIdx hx).1
    simp only at h2
    omega

/-- Lists of spots of other kinds are apart. -/
theorem ranks_nodup {l m : List (Spot × List ir.tree.Term)} {n : Nat}
    (hl : (l.map (·.1)).Nodup) (hm : (m.map (·.1)).Nodup) (h1 : ∀ q ∈ l, (rank q.1).1 = n)
    (h2 : ∀ q ∈ m, n < (rank q.1).1) : ((l ++ m).map (·.1)).Nodup := by
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨hl, hm, ?_⟩
  rintro a ha b hb rfl
  obtain ⟨q, hq, e⟩ := List.mem_map.mp ha
  obtain ⟨q', hq', e'⟩ := List.mem_map.mp hb
  have k1 := h1 q hq
  have k2 := h2 q' hq'
  rw [e] at k1
  rw [e'] at k2
  omega

theorem spotList_nodup (f : Nat) (z : ir.tree.Definition) : ((spotList f z).map (·.1)).Nodup := by
  have kb : ∀ q ∈ bodySpots f z.bodies.val, (rank q.1).1 = 0 := by
    intro q hq
    obtain ⟨_, _, _, rfl⟩ := (mem_map_zip (g := fun a : ir.tree.Body => a.terms.val)
      (s := fun i => .body f i)).mp hq
    rfl
  have kp : ∀ q ∈ parametersSpots f z.parameters.val, (rank q.1).1 = 1 := by
    intro q hq
    obtain ⟨_, _, _, h⟩ := mem_parameters.mp hq
    rcases mem_parameter.mp h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have ko : ∀ q ∈ (z.outlets.val.zipIdx.map fun q => (Spot.result f q.2, q.1.body.val)),
      (rank q.1).1 = 2 := by
    intro q hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    rfl
  have kv : ∀ q ∈ (z.providers.val.zipIdx.map fun q => (Spot.provider f q.2, q.1.term.val)),
      (rank q.1).1 = 3 := by
    intro q hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    rfl
  have ks : ∀ q ∈ (z.scales.val.zipIdx.map fun q => (Spot.scale f q.2, q.1.term.val)),
      (rank q.1).1 = 4 := by
    intro q hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    rfl
  have kl : ∀ q ∈ (z.literals.val.zipIdx.map fun q => (Spot.literal f q.2, q.1.terms.val)),
      (rank q.1).1 = 5 := by
    intro q hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    rfl
  unfold spotList
  refine ranks_nodup (n := 0) (map_zip_nodup (fun a : ir.tree.Body => a.terms.val) (.body f ·) _
    fun i j h => (Spot.body.inj h).2) ?_ kb ?_
  · refine ranks_nodup (n := 1) (parameters_nodup f _ 0) ?_ kp ?_
    · refine ranks_nodup (n := 2) (map_zip_nodup (fun a : ir.tree.Outlet => a.body.val) (.result f ·) _
        fun i j h => (Spot.result.inj h).2) ?_ ko ?_
      · refine ranks_nodup (n := 3) (map_zip_nodup (fun a : ir.tree.Provider => a.term.val)
          (.provider f ·) _ fun i j h => (Spot.provider.inj h).2) ?_ kv ?_
        · refine ranks_nodup (n := 4) (map_zip_nodup (fun a : ir.tree.DefinedScale => a.term.val)
            (.scale f ·) _ fun i j h => (Spot.scale.inj h).2) ?_ ks ?_
          · exact map_zip_nodup (fun a : ir.tree.Literal => a.terms.val) (.literal f ·) _
              fun i j h => (Spot.literal.inj h).2
          · intro q hq; rw [kl q hq]; omega
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · rw [ks q hq]; omega
          · rw [kl q hq]; omega
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · rw [kv q hq]; omega
        · rcases List.mem_append.mp hq with hq | hq
          · rw [ks q hq]; omega
          · rw [kl q hq]; omega
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · rw [ko q hq]; omega
      · rcases List.mem_append.mp hq with hq | hq
        · rw [kv q hq]; omega
        · rcases List.mem_append.mp hq with hq | hq
          · rw [ks q hq]; omega
          · rw [kl q hq]; omega
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · rw [kp q hq]; omega
    · rcases List.mem_append.mp hq with hq | hq
      · rw [ko q hq]; omega
      · rcases List.mem_append.mp hq with hq | hq
        · rw [kv q hq]; omega
        · rcases List.mem_append.mp hq with hq | hq
          · rw [ks q hq]; omega
          · rw [kl q hq]; omega

/-! ## A definition -/

/-- A definition is written as pieces. -/
structure Defined (w w' : ir.numbering.Numbering) (z : ir.tree.Definition) (f : Usize)
    (y : Definition) (placed : List ir.numbering.Placed) (ps : List Piece) : Prop where
  number : f.val = w.definitions.val.length
  definition : w'.definitions.val = w.definitions.val ++ [y]
  wrote : Wrote w.terms w'.terms (fun b => placed[b]?)
    (fun f k => w.literals.val[f]?.bind fun ls => ls.val[k]?) ps
  keys : (segs ps).map Seg.key = spotList f.val z
  scopes : w.scopes.val <+: w'.scopes.val
  binders : w.«variables».val <+: w'.«variables».val
  fits : w'.scopes.val.length ≤ planning.sizes.SIZE.val
  lengths : w'.scopes.val.length = w'.«variables».val.length
  count : w'.scopes.val.length =
    w.scopes.val.length + 2 + z.parameters.val.length + z.bodies.val.length
  scope : y.scope.val = w.scopes.val.length
  providerScope : y.provider_scope.val = w.scopes.val.length + 1
  entry : w'.scopes.val[y.scope.val]? = some (.Definition f)
  providerEntry : w'.scopes.val[y.provider_scope.val]? = some (.Provider f)
  noBinders : ∃ vs, w'.«variables».val[y.scope.val]? = some vs ∧ vs.val = []
  noProviderBinders : ∃ vs, w'.«variables».val[y.provider_scope.val]? = some vs ∧ vs.val = []
  parameters : y.parameters.val.length = z.parameters.val.length ∧
    ∀ (x : Nat) a b, z.parameters.val[x]? = some a → y.parameters.val[x]? = some b →
      ParamOk True w'.terms.val w'.scopes.val w'.«variables».val ps f x y.scope a b ∧
      b.scope.val < w.scopes.val.length + 2 + z.parameters.val.length
  outlets : y.outlets.val.length = z.outlets.val.length ∧
    ∀ (c : Nat) a b, z.outlets.val[c]? = some a → y.outlets.val[c]? = some b →
      b.label = a.label ∧ b.declared = a.declared ∧ At ps (.result f.val c) b.body
  providers : y.providers.val.length = z.providers.val.length ∧
    ∀ (c : Nat) a b, z.providers.val[c]? = some a → y.providers.val[c]? = some b →
      b.implicit = a.implicit ∧ At ps (.provider f.val c) b.term
  literals : ∃ ls, w'.literals.val = w.literals.val ++ [ls] ∧
    ls.val.length = z.literals.val.length ∧ ∀ (c : Nat) a b, z.literals.val[c]? = some a →
      ls.val[c]? = some b → At ps (.literal f.val c) b
  few : w'.scales.val.length ≤ w'.terms.val.length
  scales : ∃ es, w'.scales.val = w.scales.val ++ es ∧ es.length = z.scales.val.length ∧
    ∀ (c : Nat) a b, z.scales.val[c]? = some a → es[c]? = some b →
      ∃ e, b = ⟨f, a.family, a.unit, e⟩ ∧ At ps (.scale f.val c) e
  pairs : ∀ o o', Piece.pair o o' ∈ ps → ∃ (x : Nat) (b : Parameter),
    y.parameters.val[x]? = some b ∧ b.term = o ∧ b.given = o'
  placedLength : placed.length = z.bodies.val.length
  bodiesAt : ∀ (b : Nat) pl body, placed[b]? = some pl → z.bodies.val[b]? = some body →
    At ps (.body f.val b) pl.place ∧ pl.element.val = body.variables.val.length - 1 ∧
    pl.scope.val = w.scopes.val.length + 2 + z.parameters.val.length + (z.bodies.val.length - 1 - b)
  segments : ∀ g ∈ segs ps,
    (∃ (b : Nat) (pl : ir.numbering.Placed), g.spot = .body f.val b ∧ placed[b]? = some pl ∧
      g.scope = pl.scope ∧
      ∀ (i : Nat) x b', g.terms[i]? = some x → bodyOf x.form = some b' → b' < b) ∨
    (∃ (x c : Nat) (b : Parameter), g.spot = .predicate f.val x c ∧
      y.parameters.val[x]? = some b ∧ g.scope = b.scope) ∨
    (∃ i, g.spot = .provider f.val i ∧ g.scope = y.provider_scope) ∨
    (Plain g.spot ∧ g.scope = y.scope)
  operators : ∀ (b : Nat) body, z.bodies.val[b]? = some body → ∃ e,
    (((segs ps).flatMap (items bodyOf)).map (·.1))[b]? = some e ∧
    w'.scopes.val[w.scopes.val.length + 2 + z.parameters.val.length +
      (z.bodies.val.length - 1 - b)]? = some (.Body e f) ∧
    ∃ vs, w'.«variables».val[w.scopes.val.length + 2 + z.parameters.val.length +
      (z.bodies.val.length - 1 - b)]? = some vs ∧ vs.val = body.variables.val.map (⟨·⟩)
  others : ∀ (σ : Nat) e d, w.scopes.val.length ≤ σ →
    σ < w.scopes.val.length + 2 + z.parameters.val.length → w'.scopes.val[σ]? ≠ some (.Body e d)
  applications : y.applications.val = ((segs ps).flatMap (items nameOf)).map (·.1)

theorem mem_key {gs : List Seg} {l : List (Spot × List ir.tree.Term)} (h : gs.map Seg.key = l)
    {g : Seg} (hg : g ∈ gs) : (g.spot, g.terms) ∈ l := by
  rw [← h]
  exact List.mem_map_of_mem hg

theorem write_definition_defined {w w' : ir.numbering.Numbering} {z : ir.tree.Definition}
    (h : ir.numbering.write_definition w z = ok (some w'))
    (hs : Small w'.terms)
    (hops : (definitionTerms z).filterMap (fun x => bodyOf x.form) =
      List.range z.bodies.val.length) :
    Grows w.scopes w'.scopes (2 + z.parameters.val.length + z.bodies.val.length) ∧
    (w'.scopes.val.length ≤ planning.sizes.SIZE.val →
      w.«variables».val.length = w.scopes.val.length →
      w.scales.val.length ≤ w.terms.val.length → ∃ f y placed ps, Defined w w' z f y placed ps) := by
  simp only [ir.numbering.write_definition, bind_iff] at h
  obtain ⟨c1, hc1, c2, hc2, o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some wb =>
  obtain ⟨o, hr, h⟩ := bind_iff.mp h
  cases o with
  | none => simp [ir.numbering.with_literals] at h
  | some fin =>
  simp only [ir.numbering.with_literals, bind_iff, Result.ok.injEq, Option.some.injEq] at h
  obtain ⟨lits, hlits, rfl⟩ := h
  have hlits := pushed_eq hlits
  simp only at hs
  simp only [ir.numbering.write_rest, bind_iff] at hr
  obtain ⟨sc, hsc, wpo, hwp, owo, hwo, hr⟩ := hr
  cases owo with
  | none => simp at hr
  | some wo =>
  cases wpo with
  | none =>
    obtain ⟨v, hv, -⟩ := TreesAccepted.write_outlets_adds hwo
    simp at hv
  | some wp =>
  simp only [ir.numbering.write_bindings, bind_iff] at hr
  obtain ⟨ps1, hps1, ov, hov, hr⟩ := hr
  cases ov with
  | none => simp at hr
  | some wv =>
  simp only [ir.numbering.finish_definition, bind_iff] at hr
  obtain ⟨og, hog, hr⟩ := hr
  cases og with
  | none => simp at hr
  | some wg =>
  simp only [ir.numbering.finish_literals, bind_iff] at hr
  obtain ⟨ol, hol, hr⟩ := hr
  cases ol with
  | none => simp at hr
  | some wl =>
  simp only [ir.numbering.with_definition, bind_iff, Result.ok.injEq, Option.some.injEq] at hr
  obtain ⟨ops, hopsv, sb, hsb, ps2, hps2, apps, happs, defs, hdefs, rfl⟩ := hr
  simp only at hs ⊢
  have hdefs := pushed_eq hdefs
  -- What is written grows.
  have pb : w.terms.val <+: wb.terms.val := (TreesAccepted.write_bodies_adds ho).1
  obtain ⟨sp1, sp2, sgrows, sall, sall'⟩ := with_scopes_eq hsc
  simp only at sp1 sp2 sgrows sall sall'
  obtain ⟨pp, pps, plen, hparams⟩ := write_parameters_wrote
    (E := w.scopes.val.length = w.«variables».val.length) hwp (fun hE => (sall' hE).1) (by simp)
  simp only at pp
  obtain ⟨v, hv, pado⟩ := TreesAccepted.write_outlets_adds hwo
  obtain rfl := Option.some.inj hv
  have po : wp.terms.val <+: wo.terms.val := pado.1
  have pv : wo.terms.val <+: wv.terms.val := (TreesAccepted.write_providers_adds hov).1
  have pg : wv.terms.val <+: wg.terms.val := (TreesAccepted.write_scales_adds hog).1
  have pl : wg.terms.val <+: wl.terms.val := (TreesAccepted.write_literals_adds hol).1
  have hsg : Small wg.terms := small_before pl hs
  have hsv : Small wv.terms := small_before pg hsg
  have hso : Small wo.terms := small_before pv hsv
  have hsp : Small wp.terms := small_before po hso
  have hsb' : Small wb.terms := small_before pp hsp
  -- Scopes.
  obtain ⟨o1, o2, o3, hos⟩ := write_outlets_wrote hwo hso w.definitions.val.length
  have hsbe := with_bodies_eq hsb
  obtain ⟨pp', hpp⟩ := hparams hsp
  simp only at hpp
  obtain ⟨gso, ko, co, wwo, lo, ao⟩ := hos (by rw [hpp.outlets]; simp)
  obtain ⟨gsv, kv, cv, wwv, lv, av⟩ := write_providers_wrote hov hsv w.definitions.val.length
  obtain ⟨gsg, kg, cg, wwg, hscales⟩ := write_scales_wrote hog hsg w.definitions.val.length
  obtain ⟨gsl, kl, cl, wwl, ll, al⟩ := write_literals_wrote hol hs w.definitions.val.length
  obtain ⟨pbs, hpb⟩ := write_bodies_wrote ho hsb' w.definitions.val.length
  have hkb : ∀ s : Slice (alloc.vec.Vec Usize),
      knownBody ⟨alloc.vec.Vec.deref wb.bodies, s⟩ = fun b => wb.bodies.val[b]? := by
    intro s
    funext b
    simp [knownBody]
  have hkl : ∀ s, knownLiteral ⟨s, alloc.vec.Vec.deref w.literals⟩ =
      fun f k => w.literals.val[f]?.bind fun ls => ls.val[k]? := by
    intro s
    funext f k
    simp [knownLiteral]
  have hpb' := hpb.wrote
  rw [deref_val] at hpb'
  have hpw := hpp.wrote
  simp only [hkb, hkl] at wwo wwv wwg wwl hpw
  have hwrote := hpb'.trans (hpw.trans (wwo.trans (wwv.trans (wwg.trans wwl))))
  generalize hall : pbs ++ (pp' ++ (gso.map .tree ++ (gsv.map .tree ++ (gsg.map .tree ++
    gsl.map Piece.tree)))) = ps at hwrote
  have hsegs : segs ps = segs pbs ++ (segs pp' ++ (gso ++ (gsv ++ (gsg ++ gsl)))) := by
    rw [← hall]
    simp only [segs_append, segs_trees]
  have hkeys : (segs ps).map Seg.key = spotList w.definitions.val.length z := by
    rw [hsegs]
    simp only [List.map_append, hpb.keys, hpp.keys, ko, kv, kg, kl, List.take_length]
    simp only [spotList, len_eq]
  have atb : ∀ {s e}, At pbs s e → At ps s e := fun h => by rw [← hall]; exact h.left _
  have atp : ∀ {s e}, At pp' s e → At ps s e := fun h => by
    rw [← hall]; exact (h.left _).right _
  have ato : ∀ {s e}, At (gso.map .tree) s e → At ps s e := fun h => by
    rw [← hall]; exact ((h.left _).right _).right _
  have atv : ∀ {s e}, At (gsv.map .tree) s e → At ps s e := fun h => by
    rw [← hall]; exact (((h.left _).right _).right _).right _
  have atg : ∀ {s e}, At (gsg.map .tree) s e → At ps s e := fun h => by
    rw [← hall]; exact ((((h.left _).right _).right _).right _).right _
  have atl : ∀ {s e}, At (gsl.map .tree) s e → At ps s e := fun h => by
    rw [← hall]; exact ((((h.right _).right _).right _).right _).right _
  have hfirst : (alloc.vec.Vec.len w.terms).val ≤ (alloc.vec.Vec.deref wl.terms).val.length := by
    rw [deref_val]
    simpa using hwrote.before.length_le
  -- Operators.
  have hopsl := operators_partial hfirst hopsv
  have happsl := applications_partial hfirst happs
  rw [deref_val] at hopsl happsl
  simp only [len_eq] at hopsl happsl
  rw [hwrote.chain.tested each_tests] at hopsl
  rw [hwrote.chain.tested apply_tests] at happsl
  have hopsl : ops.val = ((segs ps).flatMap (items bodyOf)).map (·.1) :=
    usize_map (by rw [hopsl, List.map_map]; rfl)
  have happsl : apps.val = ((segs ps).flatMap (items nameOf)).map (·.1) :=
    usize_map (by rw [happsl, List.map_map]; rfl)
  have hnum := items_numbers bodyOf (segs ps)
  rw [hkeys, spotList_terms, hops] at hnum
  have hopn : ops.val.length = z.bodies.val.length := by
    have := congrArg List.length hnum
    simpa [hopsl] using this
  refine ⟨?_, fun hss hlen hfew => ?_⟩
  · have hg := hsbe.grows (by simp [hopn])
    simp only [o1, deref_val, Nat.sub_zero] at hg
    have hp := (write_parameters_grows hwp).2
    have := (sgrows.trans hp).trans hg
    simpa using this
  have hssp : wp.scopes.val.length ≤ planning.sizes.SIZE.val := by
    have := hsbe.scopes.length_le
    simp only [o1] at this
    omega
  obtain ⟨few, es, hes, lg, ag⟩ := hscales
    (hfew.trans (pb.trans (pp.trans (po.trans pv))).length_le)
  obtain ⟨vs1, vs2, sv, sv1, sv2⟩ := (sall' hlen.symm).2 (pps.length_le.trans hssp)
  have se := sall (pps.length_le.trans hssp)
  obtain ⟨hcount, hbodies⟩ := hsbe.all (by simp [hopn]) hss
  simp only [o1, deref_val] at hcount hbodies
  have hwpc := hpp.count hssp
  have hscl : sc.scopes.val.length = w.scopes.val.length + 2 := by rw [se]; simp
  simp only [hscl] at hwpc
  have hcount' : sb.scopes.val.length =
      w.scopes.val.length + 2 + z.parameters.val.length + z.bodies.val.length := by omega
  have hss' : w.scopes.val.length + 2 + z.parameters.val.length + z.bodies.val.length ≤
      1048576 := by
    rw [hcount'] at hss
    simpa [planning.sizes.SIZE] using hss
  have hroom : ir.numbering.ROOM.val = 1048577 := by simp [ir.numbering.ROOM]
  have hc1 := capped_eq hc1
  simp only [len_eq, hroom, UScalar.ofNatCore_val_eq] at hc1
  rw [ite_eq_left (by omega)] at hc1
  have hc2 := capped_eq hc2
  simp only [len_eq, hroom] at hc2
  rw [ite_eq_left (by omega)] at hc2
  have hps1 := next_partial hps1
  have hps2 := next_partial hps2
  simp only [len_eq] at hps1 hps2
  have hsub : ps1 = ps2 := by scalar_tac
  have psc : w.scopes.val <+: sb.scopes.val := by
    refine (sp1.trans pps).trans ?_
    have := hsbe.scopes
    simp only [o1] at this
    exact this
  have pwb : wp.scopes.val <+: sb.scopes.val := by
    have := hsbe.scopes
    simp only [o1] at this
    exact this
  have pwv : wp.«variables».val <+: sb.«variables».val := by
    have := hsbe.binders
    simp only [o2] at this
    exact this
  have pvv : sc.«variables».val <+: sb.«variables».val := hpp.binders.trans pwv
  refine ⟨alloc.vec.Vec.len w.definitions, ⟨alloc.vec.Vec.len w.scopes, ps2, wo.parameters,
    wo.outlets, wv.providers, apps⟩, wb.bodies.val, ps, ?_⟩
  exact {
    number := by simp
    definition := hdefs
    wrote := hwrote
    keys := by rw [hkeys]; simp
    scopes := psc
    binders := sp2.trans pvv
    fits := hss
    lengths := hsbe.length (by simp only [o1, o2]; exact plen hlen.symm)
    count := hcount'
    scope := by simp
    providerScope := by simp [hps2]
    entry := by
      refine at_prefix (pps.trans pwb) ?_
      rw [se]
      simp
    providerEntry := by
      refine at_prefix (pps.trans pwb) ?_
      rw [se]
      simp [hps2]
    noBinders := by
      refine ⟨vs1, at_prefix pvv ?_, sv1⟩
      rw [sv]
      simp [hlen]
    noProviderBinders := by
      refine ⟨vs2, at_prefix pvv ?_, sv2⟩
      rw [sv]
      simp [hps2, hlen]
    parameters := by
      refine ⟨by simp only [o3, hpp.length], fun x a b ha hb => ?_⟩
      simp only [o3] at hb
      have hp := hpp.each x a b ha hb
      refine ⟨?_, ?_⟩
      · have h1 := (hp.later (po.trans (pv.trans (pg.trans pl))) pwb pwv
          (gso.map .tree ++ (gsv.map .tree ++ (gsg.map .tree ++ gsl.map Piece.tree)))).right pbs
        rw [hall] at h1
        exact { h1 with binders := fun _ => h1.binders hlen.symm }
      · obtain ⟨k, -, hk⟩ := hp.scope hssp
        have := (List.getElem?_eq_some_iff.mp hk).1
        omega
    outlets := ⟨lo, fun c a b ha hb =>
      ⟨(ao c a b ha hb).1, (ao c a b ha hb).2.1, by simpa using ato (ao c a b ha hb).2.2⟩⟩
    providers := ⟨lv, fun c a b ha hb =>
      ⟨(av c a b ha hb).1, by simpa using atv (av c a b ha hb).2⟩⟩
    literals := ⟨wl.places, hlits, ll, fun c a b ha hb => by simpa using atl (al c a b ha hb)⟩
    few := few.trans pl.length_le
    scales := ⟨es, hes, lg, fun c a b ha hb => by
      obtain ⟨e, he, hat⟩ := ag c a b ha hb
      exact ⟨e, he, by simpa using atg hat⟩⟩
    pairs := by
      intro o o' ho
      rw [← hall] at ho
      rcases List.mem_append.mp ho with ho | ho
      · exact absurd ho (hpb.pairs o o')
      · rcases List.mem_append.mp ho with ho | ho
        · simp only [o3]
          exact hpp.pairs o o' ho
        · simp at ho
    placedLength := hpb.length
    bodiesAt := by
      intro b pl body hb hbody
      obtain ⟨h1, h2, u, hu, hc⟩ := hpb.each b pl body hb hbody
      have hlt := (List.getElem?_eq_some_iff.mp hbody).1
      refine ⟨by simpa using atb h1, h2, ?_⟩
      have hc := capped_eq hc
      rw [ite_eq_left (by omega)] at hc
      omega
    segments := by
      intro g hg
      rw [hsegs] at hg
      simp only [len_eq]
      rcases List.mem_append.mp hg with hg | hg
      · exact .inl (hpb.order g hg)
      rcases List.mem_append.mp hg with hg | hg
      · rcases hpp.placed g hg with ⟨x, c, b, h1, h2, h3⟩ | h
        · exact .inr (.inl ⟨x, c, b, by simpa using h1, by simp only [o3]; exact h2, h3⟩)
        · exact .inr (.inr (.inr h))
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨_, _, hq⟩ := List.mem_map.mp (mem_key ko hg)
        refine .inr (.inr (.inr ⟨?_, co g hg⟩))
        have hq := congrArg Prod.fst hq
        simp only at hq
        rw [← hq]
        exact ⟨rfl, rfl, (fun _ _ _ => by simp)⟩
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨q, _, hq⟩ := List.mem_map.mp (mem_key kv hg)
        exact .inr (.inr (.inl ⟨q.2, (congrArg Prod.fst hq).symm, (cv g hg).trans hsub⟩))
      rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨_, _, hq⟩ := List.mem_map.mp (mem_key kg hg)
        refine .inr (.inr (.inr ⟨?_, cg g hg⟩))
        have hq := congrArg Prod.fst hq
        simp only at hq
        rw [← hq]
        exact ⟨rfl, rfl, (fun _ _ _ => by simp)⟩
      · obtain ⟨_, _, hq⟩ := List.mem_map.mp (mem_key kl hg)
        refine .inr (.inr (.inr ⟨?_, cl g hg⟩))
        have hq := congrArg Prod.fst hq
        simp only at hq
        rw [← hq]
        exact ⟨rfl, rfl, (fun _ _ _ => by simp)⟩
    operators := by
      intro b body hbody
      have hlt := (List.getElem?_eq_some_iff.mp hbody).1
      have hb : ops.val[b]? = some (ops.val[b]'(by omega)) := List.getElem?_eq_getElem _
      refine ⟨_, by rw [← hopsl]; exact hb, ?_⟩
      have := hbodies b body _ (Nat.zero_le _) hbody hb
      rw [hwpc, o2] at this
      exact ⟨this.1, this.2 (by rw [← hwpc]; exact plen hlen.symm)⟩
    others := by
      intro σ e d h1 h2 hb
      have hσ : σ < wp.scopes.val.length := by omega
      have hb' : wp.scopes.val[σ]? = some (.Body e d) := by
        have := at_prefix pwb (List.getElem?_eq_getElem hσ)
        rw [hb] at this
        rw [List.getElem?_eq_getElem hσ, ← this]
      rcases Nat.lt_or_ge σ sc.scopes.val.length with hlt | hge
      · have h3 := at_prefix pps (List.getElem?_eq_getElem hlt)
        rw [hb'] at h3
        have h4 : sc.scopes.val[σ]? = some (.Body e d) := by
          rw [List.getElem?_eq_getElem hlt, ← h3]
        rw [se, List.getElem?_append_right h1] at h4
        have : σ - w.scopes.val.length = 0 ∨ σ - w.scopes.val.length = 1 := by omega
        rcases this with h5 | h5 <;> rw [h5] at h4 <;> simp at h4
      · exact hpp.others σ e d hge hb'
    applications := happsl }

/-- How many terms a definition adds. -/
theorem write_definition_grows {w w' : ir.numbering.Numbering} {z : ir.tree.Definition}
    (h : ir.numbering.write_definition w z = ok (some w')) :
    Grows w.terms w'.terms (cost (definitionTerms z) + 2 * z.parameters.val.length) ∧
    w'.definitions.val.length = w.definitions.val.length + 1 := by
  simp only [ir.numbering.write_definition, bind_iff] at h
  obtain ⟨c1, -, c2, -, o, ho, h⟩ := h
  cases o with
  | none => simp at h
  | some wb =>
  obtain ⟨o, hr, h⟩ := bind_iff.mp h
  cases o with
  | none => simp [ir.numbering.with_literals] at h
  | some fin =>
  simp only [ir.numbering.with_literals, bind_iff, Result.ok.injEq, Option.some.injEq] at h
  obtain ⟨_, -, rfl⟩ := h
  simp only [ir.numbering.write_rest, bind_iff] at hr
  obtain ⟨sc, hsc, wpo, hwp, owo, hwo, hr⟩ := hr
  cases owo with
  | none => simp at hr
  | some wo =>
  cases wpo with
  | none =>
    obtain ⟨v, hv, -⟩ := TreesAccepted.write_outlets_adds hwo
    simp at hv
  | some wp =>
  simp only [ir.numbering.write_bindings, bind_iff] at hr
  obtain ⟨ps1, -, ov, hov, hr⟩ := hr
  cases ov with
  | none => simp at hr
  | some wv =>
  simp only [ir.numbering.finish_definition, bind_iff] at hr
  obtain ⟨og, hog, hr⟩ := hr
  cases og with
  | none => simp at hr
  | some wg =>
  simp only [ir.numbering.finish_literals, bind_iff] at hr
  obtain ⟨ol, hol, hr⟩ := hr
  cases ol with
  | none => simp at hr
  | some wl =>
  simp only [ir.numbering.with_definition, bind_iff, Result.ok.injEq, Option.some.injEq] at hr
  obtain ⟨ops, -, sb, -, ps2, -, apps, -, defs, hdefs, rfl⟩ := hr
  have hdefs := pushed_eq hdefs
  simp only
  refine ⟨?_, by rw [hdefs]; simp⟩
  have := ((((write_bodies_grows ho).trans (write_parameters_grows hwp).1).trans
    (write_outlets_grows hwo)).trans (write_providers_grows hov)).trans
    ((write_scales_grows hog).trans (write_literals_grows hol))
  have e : cost (definitionTerms z) + 2 * z.parameters.val.length =
      cost (z.bodies.val.flatMap (·.terms.val)) +
        (cost (z.parameters.val.flatMap parameterTerms) + 2 * z.parameters.val.length) +
        cost (z.outlets.val.flatMap (·.body.val)) + cost (z.providers.val.flatMap (·.term.val)) +
        (cost (z.scales.val.flatMap (·.term.val)) +
          cost (z.literals.val.flatMap (·.terms.val))) := by
    unfold definitionTerms
    simp only [cost_append]
    omega
  rw [e]
  exact this

end Lemma.Proofs.ValidDefinitions
