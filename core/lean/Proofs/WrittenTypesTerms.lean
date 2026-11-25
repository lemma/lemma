import Proofs.WrittenRequests
import Specification.Written

/-! An accepted program is accepted with the types it is written with, and an accepted request has
their shapes (`CORE.md` 4, 6 and 7.2). Here are the types, the scopes and the rules of the terms. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification

namespace WrittenTypes

variable {p : Program} {P : Meaning.Program} {S : Meaning.Signature}

/-! ## Subsumption -/

theorem mem_numbers {ns : List Usize} {u : Usize} : u.val ∈ numbersOf ns ↔ u ∈ ns := by
  simp only [numbersOf, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨v, hv, h⟩
    rwa [← UScalar.eq_of_val_eq h]
  · exact fun h => ⟨u, h, rfl⟩

theorem mem_numbers' {ns : List Usize} {n : Nat} : n ∈ numbersOf ns ↔ ∃ u ∈ ns, u.val = n := by
  simp [numbersOf]

theorem numbers_subset {ds es : List Usize} (h : ∀ d ∈ ds, d ∈ es) : numbersOf ds ⊆ numbersOf es := by
  intro n hn
  obtain ⟨u, hu, rfl⟩ := mem_numbers'.mp hn
  exact mem_numbers.mpr (h u hu)

theorem numbers_nonempty {ns : List Usize} (h : ns ≠ []) : (numbersOf ns).Nonempty := by
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨u.val, mem_numbers.mpr hu⟩

theorem origin_refl (o : Meaning.Origin) : o.Fits o := by
  cases o with
  | none => exact .none
  | one => exact .one fun _ h => h
  | several => exact .several

theorem origin_trans {a b c : Meaning.Origin} (h : a.Fits b) (h' : b.Fits c) : a.Fits c := by
  cases h' with
  | none => exact h
  | several => exact .several
  | one hs =>
    cases h with
    | one hs' => exact .one fun _ hx => hs (hs' hx)

theorem measure_refl (m : Meaning.MeasureType) : m.Fits m := ⟨rfl, fun _ h => h, origin_refl _⟩

theorem measure_trans {a b c : Meaning.MeasureType} (h : a.Fits b) (h' : b.Fits c) : a.Fits c :=
  ⟨h.family.trans h'.family, fun _ hx => h.units (h'.units hx), origin_trans h.origin h'.origin⟩

theorem base_trans {a b c : Meaning.Base} (h : a.Fits b) (h' : b.Fits c) : a.Fits c := by
  cases h' with
  | same => exact h
  | measure hm =>
    cases h with
    | same => exact .measure hm
    | measure hm' => exact .measure (measure_trans hm' hm)
  | range hm =>
    cases h with
    | same => exact .range hm
    | range hm' => exact .range (measure_trans hm' hm)
  | inst hs =>
    cases h with
    | same => exact .inst hs
    | inst hs' => exact .inst fun _ hx => hs (hs' hx)
    | row hd => exact .row (hs hd)
  | row hd =>
    cases h with
    | same => exact .row hd
  | index hs hn =>
    cases h with
    | same => exact .index hs hn
    | index hs' hn' => exact .index (fun _ hx => hs (hs' hx)) (hn'.trans hn)

theorem type_refl (T : Meaning.Ty) : T.Fits T := by
  cases T with
  | item => exact .item .same
  | list => exact .list .same le_rfl

theorem type_trans {a b c : Meaning.Ty} (h : a.Fits b) (h' : b.Fits c) : a.Fits c := by
  cases h with
  | item h =>
    cases h' with
    | item h' => exact .item (base_trans h h')
  | list h hn =>
    cases h' with
    | list h' hn' => exact .list (base_trans h h') (hn.trans hn')

theorem origin_fits {c : Nat} {a b : Owned} (h : OwnedFits a b) :
    (writtenOrigin c a).Fits (writtenOrigin c b) := by
  cases h with
  | none => exact .none
  | several => exact .several
  | by' hp =>
    obtain ⟨h1, h2, h3⟩ := hp
    simp only [writtenOrigin, writtenPath, h1, h2]
    exact .one (numbers_subset h3)

theorem measure_fits {c : Nat} {a b : MeasureType} (h : MeasureFits a b) :
    (writtenMeasure c a).Fits (writtenMeasure c b) :=
  ⟨congrArg (·.val) h.1.1, numbers_subset h.1.2, origin_fits h.2⟩

theorem base_fits {c : Nat} {a b : Base} (h : BaseFits a b) :
    (writtenBase c a).Fits (writtenBase c b) := by
  cases h with
  | boolean => exact .same
  | number => exact .same
  | ratio => exact .same
  | instance' hs => exact .inst (numbers_subset hs)
  | row => exact .same
  | rowInstance hd => exact .row (mem_numbers.mpr hd)
  | measure hm => exact .measure (measure_fits hm)
  | text => exact .same
  | date => exact .same
  | time => exact .same
  | range he =>
    cases he with
    | measure hm => exact .range (measure_fits hm)
    | _ => exact .same
  | index hi =>
    obtain ⟨hl, hs, hk⟩ := hi
    simp only [writtenBase, hk]
    exact .index (numbers_subset hs) hl

theorem type_fits {c : Nat} {a b : Ty} (h : Subtype a b) :
    (writtenType c a).Fits (writtenType c b) := by
  obtain ⟨hl, hb⟩ := h
  unfold writtenType
  cases ha : a.list <;> cases hb' : b.list <;> rw [ha, hb'] at hl <;>
    simp only [ListFits] at hl
  · exact .item (base_fits hb)
  · exact .list (base_fits hb) hl

/-- The type of the booleans and the scalars of a kind. -/
def kindBase : ir.types.Kind → Meaning.Base
  | .Boolean => .boolean
  | .Number => .scalar .number
  | .Ratio => .scalar .ratio
  | .Text => .scalar .text
  | .Date => .scalar .date
  | .Time => .scalar .time

theorem base_kind {c : Nat} {E : Base} {k : ir.types.Kind} (h : baseKind E = some k) :
    writtenBase c E = kindBase k := by
  cases E <;> simp only [baseKind, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem kind_type {c : Nat} {T : Ty} {k : ir.types.Kind} (h : kindOfType T = some k) :
    writtenType c T = .item (kindBase k) := by
  unfold kindOfType at h
  split at h
  · next hl => simp only [writtenType, hl, base_kind h]
  · simp at h

theorem item_type {c : Nat} {T : Ty} (h : T.list = none) :
    writtenType c T = .item (writtenBase c T.base) := by
  simp only [writtenType, h]

theorem list_type {c : Nat} {T : Ty} (h : T.list ≠ none) :
    writtenType c T = .list (writtenBase c T.base) (lengthOf T) := by
  unfold writtenType lengthOf
  cases hl : T.list with
  | none => exact absurd hl h
  | some n => rfl

theorem end_base (c : Nat) (x : EndType) :
    writtenBase c (endBase x) = (writtenEnd c x).base := by
  cases x <;> rfl

theorem measure_type {c : Nat} {T : Ty} {m : MeasureType} (h : IsMeasure T m) :
    writtenType c T = .item (.measure (writtenMeasure c m)) := by
  rw [item_type h.1, h.2]
  rfl

theorem range_type {c : Nat} {T : Ty} {x : EndType} (h : IsRange T x) :
    writtenType c T = .item (.range (writtenEnd c x)) := by
  rw [item_type h.1, h.2]
  rfl

theorem index_type {c : Nat} {T : Ty} {x : IndexType} (h : IsIndex T x) :
    writtenType c T = .item (.index (numbersOf x.definitions.val) (x.key.val.map writtenPart)
      x.length.val) := by
  rw [item_type h.1, h.2]
  rfl

/-! ## Units and owners -/

theorem literal_unit (hP : WrittenProgram p P) {F u : Usize} (h : IsLiteralUnit p F u) :
    Meaning.IsLiteralUnit P F.val u.val := by
  obtain ⟨unit, q, hu, hs⟩ := h
  rcases unit_means hP F u with ⟨h1, -⟩ | ⟨unit', s, h1, h2, h3⟩
  · rw [hu] at h1
    simp at h1
  · rw [hu] at h1
    obtain rfl := Option.some.inj h1
    rw [hs] at h3
    cases h3 with
    | literal => exact ⟨_, h2⟩

theorem unit_some (hP : WrittenProgram p P) {F u : Usize} (h : unitOf p F u ≠ none) :
    P.unit F.val u.val ≠ none := by
  rcases unit_means hP F u with ⟨h1, -⟩ | ⟨unit', s, h1, h2, h3⟩
  · exact absurd h1 h
  · simp [h2]

/-- The scale of a unit that is dynamic is written by one that is. -/
theorem dynamic_unit (hP : WrittenProgram p P) {F u : Usize} {xs : List (Nat × Meaning.Term)}
    (h : P.unit F.val u.val = some (.dynamic xs)) : ∃ unit ds, unitOf p F u = some unit ∧
      unit.scale = .Dynamic ds := by
  rcases unit_means hP F u with ⟨-, h2⟩ | ⟨unit, s, h1, h2, h3⟩
  · rw [h] at h2
    simp at h2
  · rw [h] at h2
    obtain rfl := Option.some.inj h2
    generalize hs : unit.scale = scale at h3
    cases h3 with
    | dynamic => exact ⟨unit, _, h1, hs⟩

theorem declares_unit (hP : WrittenProgram p P) {F u d : Usize} {unit : ir.program.Unit}
    {ds : alloc.vec.Vec Declarer} (hu : unitOf p F u = some unit) (hs : unit.scale = .Dynamic ds)
    (hd : declarerOf ds.val d ≠ none) : Meaning.IsDeclarer P F.val u.val d.val := by
  rcases unit_means hP F u with ⟨h1, -⟩ | ⟨unit', s, h1, h2, h3⟩
  · rw [hu] at h1
    simp at h1
  · rw [hu] at h1
    obtain rfl := Option.some.inj h1
    rw [hs] at h3
    cases h3 with
    | @dynamic _ xs hall =>
      refine ⟨xs, h2, ?_⟩
      unfold declarerOf at hd
      cases hf : ds.val.find? (fun x => x.definition = d) with
      | none => simp [hf] at hd
      | some x =>
        have hx := List.find?_some hf
        simp only [decide_eq_true_eq] at hx
        obtain ⟨i, hi, hix⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
        obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hall
        have hi' : i < xs.length := by omega
        refine ⟨xs[i], List.getElem_mem _, ?_⟩
        have := (hget i hi hi').1
        simp only [List.get_eq_getElem, hix, hx] at this
        exact this.symm

theorem declares (hP : WrittenProgram p P) {F d : Usize} {units : List Usize}
    (ho : IsOwner p F d) (hu : ∀ u ∈ units, IsDeclared p F u d) :
    Meaning.Declares P F.val (numbersOf units) d.val := by
  obtain ⟨u, unit, ds, h1, h2, h3⟩ := ho
  refine ⟨⟨u.val, declares_unit hP h1 h2 h3⟩, fun n hn => ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_numbers'.mp hn
  obtain ⟨unit', h4, h5⟩ := hu v hv
  cases hs : unit'.scale with
  | Literal q => exact .inl (literal_unit hP ⟨unit', q, h4, hs⟩)
  | Dynamic ds' => exact .inr (declares_unit hP h4 hs (h5 ds' hs))

/-! ## The ranking -/

/-- The level of a term, with room between those of terms. -/
noncomputable def low (p : Program) (e : Usize) : Meaning.Level :=
  ⟨(levelAt p e).rank.val, 2 * (levelAt p e).layer.val⟩

/-- A level that is just above that of a term. -/
noncomputable def high (p : Program) (e : Usize) : Meaning.Level :=
  ⟨(levelAt p e).rank.val, 2 * (levelAt p e).layer.val + 1⟩

/-- The ranking of a program, as it is written. -/
noncomputable def ranks (p : Program) : Meaning.Ranking where
  parameter f x := match (p.definitions.val[f]?).bind fun d => d.parameters.val[x]? with
    | some q => low p q.term
    | none => ⟨0, 0⟩
  result f r := match (p.definitions.val[f]?).bind fun d => d.outlets.val[r]? with
    | some o => high p o.body
    | none => ⟨0, 0⟩
  implicit g := match (rankingOf p).implicits.val[g]? with
    | some i => i.rank.val
    | none => 0
  unit F u := match ((rankingOf p).units.val[F]?).bind fun rs => rs.val[u]? with
    | some r => r.val
    | none => 0

theorem ranks_parameter {f x : Nat} {definition : Definition} {q : Parameter}
    (hd : p.definitions.val[f]? = some definition) (hx : definition.parameters.val[x]? = some q) :
    (ranks p).parameter f x = low p q.term := by
  simp only [ranks, hd, Option.bind_some, hx]

theorem ranks_result {f r : Nat} {definition : Definition} {o : Outlet}
    (hd : p.definitions.val[f]? = some definition) (hx : definition.outlets.val[r]? = some o) :
    (ranks p).result f r = high p o.body := by
  simp only [ranks, hd, Option.bind_some, hx]

theorem ranks_implicit {g : Nat} {i : planning.ranking.ImplicitRank}
    (hg : (rankingOf p).implicits.val[g]? = some i) : (ranks p).implicit g = i.rank.val := by
  simp only [ranks, hg]

theorem ranks_unit {F u r : Usize} (h : unitRank (rankingOf p) F u = some r) :
    (ranks p).unit F.val u.val = r.val := by
  unfold unitRank at h
  simp only [Option.bind_eq_bind] at h
  simp only [ranks, h]

theorem below_trans {a b c : Meaning.Level} (h : a.Below b) (h' : b.Below c) : a.Below c := by
  unfold Meaning.Level.Below at *
  omega

theorem below_rank {a b : Meaning.Level} (h : a.Below b) : a.rank ≤ b.rank := by
  unfold Meaning.Level.Below at h
  omega

theorem below_high (e : Usize) : (low p e).Below (high p e) := by
  simp [low, high, Meaning.Level.Below]

theorem high_below {a e : Usize} (h : IsBelow (rankingOf p) a (levelOf (levelAt p e))) :
    (high p a).Below (low p e) := by
  obtain ⟨x, hx, hb⟩ := h
  rw [← levelAt_eq hx] at hb
  unfold Specification.Level.Below levelOf at hb
  unfold Meaning.Level.Below high low
  simp only at hb ⊢
  omega

theorem low_below {a e : Usize} (h : IsBelow (rankingOf p) a (levelOf (levelAt p e))) :
    (low p a).Below (low p e) := below_trans (below_high a) (high_below h)

theorem rank_below {e r : Usize} (h : HasRankBelow (rankingOf p) e r) :
    (levelAt p e).rank.val < r.val := by
  obtain ⟨l, hl, hr⟩ := h
  rwa [levelAt_eq hl]

/-! ## Scopes -/

/-- The number of the parameters of the definition of a scope. -/
def countOf (p : Program) (Γ : Meaning.Scope) : Nat :=
  match Γ.definition.bind fun d => p.definitions.val[d]? with
  | some d => d.parameters.val.length
  | none => 0

/-- What is said of what reads in a scope: the ranking, where provider terms are, and what the
variables are bound to. -/
structure ReaderIs (p : Program) (s : Usize) (scope : Scope) (Γ : Meaning.Scope)
    (r : Meaning.Reader) : Prop where
  ranking : r.ranking = ranks p
  provider : ∀ d, scope = .Provider d → r.provider = true
  count : r.bound.length = Γ.binders.length
  bound : ∀ (k b : Nat), r.bound[k]? = some b →
    (∃ w, (variableLevels (rankingOf p) s)[k]? = some w ∧ b ≤ w.rank.val) ∨
      ((∃ t d, scope = .Body t d) ∧ b ≤ r.level.rank)

/-- A scope of the program is written for a scope. -/
structure ScopeIs (p : Program) (P : Meaning.Program) (s : Usize) (Γ : Meaning.Scope)
    (r : Meaning.Reader) : Prop where
  scope : ∃ scope, p.scopes.val[s.val]? = some scope ∧
    Γ.definition = (definitionOf scope).map (·.val) ∧
    ((∀ t d, scope ≠ .Body t d) → Γ.body = false) ∧ ReaderIs p s scope Γ r
  inside : ∀ d, Γ.definition = some d → d < p.definitions.val.length
  reader : Γ.reader = some r
  count : Γ.binders.length = (variablesOf p s).length
  fits : ∀ (k : Nat) T v, Γ.binders[k]? = some T → (variablesOf p s)[k]? = some v →
    T.Fits (writtenType (countOf p Γ) v.declared)
  binders : ∀ (k : Nat) T, Γ.binders[k]? = some T → Meaning.WellFormed P Γ T

variable {s : Usize} {Γ : Meaning.Scope} {r : Meaning.Reader}

theorem ScopeIs.definition (h : ScopeIs p P s Γ r) {scope : Scope}
    (hs : p.scopes.val[s.val]? = some scope) :
    Γ.definition = (definitionOf scope).map (·.val) := by
  obtain ⟨scope', h1, h2, -⟩ := h.scope
  rw [hs] at h1
  obtain rfl := Option.some.inj h1
  exact h2

theorem ScopeIs.reads (h : ScopeIs p P s Γ r) {scope : Scope}
    (hs : p.scopes.val[s.val]? = some scope) : ReaderIs p s scope Γ r := by
  obtain ⟨scope', h1, -, -, h2⟩ := h.scope
  rw [hs] at h1
  obtain rfl := Option.some.inj h1
  exact h2

theorem ScopeIs.ranking (h : ScopeIs p P s Γ r) : r.ranking = ranks p := by
  obtain ⟨scope', -, -, -, h2⟩ := h.scope
  exact h2.ranking

theorem ScopeIs.in_definition (h : ScopeIs p P s Γ r) {scope : Scope}
    (hs : p.scopes.val[s.val]? = some scope) {d : Usize} (hd : definitionOf scope = some d) :
    ∃ definition, p.definitions.val[d.val]? = some definition ∧ Γ.definition = some d.val ∧
      countOf p Γ = definition.parameters.val.length := by
  have h1 := h.definition hs
  rw [hd] at h1
  have h2 := List.getElem?_eq_getElem (h.inside _ h1)
  exact ⟨_, h2, h1, by simp only [countOf, h1, Option.map_some, Option.bind_some, h2]⟩

theorem ScopeIs.definitionIn (h : ScopeIs p P s Γ r) :
    (definitionIn p s).map (·.val) = Γ.definition := by
  obtain ⟨scope, hs, hd, -⟩ := h.scope
  unfold Specification.definitionIn
  simp only [hs, Option.bind_eq_bind, Option.bind_some]
  cases hd' : definitionOf scope with
  | none => simp [hd, hd']
  | some d =>
    obtain ⟨definition, h1, h2, -⟩ := h.in_definition hs hd'
    have := (List.getElem?_eq_some_iff.mp h1).1
    simp [this, h2]

theorem definitions_length (hP : WrittenProgram p P) :
    P.definitions.length = p.definitions.val.length := hP.definitions.length_eq.symm

theorem families_length (hP : WrittenProgram p P) :
    P.families.length = p.families.val.length := hP.families.length_eq.symm

theorem implicits_length (hP : WrittenProgram p P) :
    P.implicits.length = p.implicits.val.length := hP.implicits.length_eq.symm

/-! ## Well-formed types -/

theorem root_in (hP : WrittenProgram p P) (h : ScopeIs p P s Γ r) {root : Root}
    (hr : RootIn p s root) : Meaning.RootIn P Γ (writtenRoot (countOf p Γ) root) := by
  cases root with
  | Own =>
    simp only [RootIn] at hr
    simp only [writtenRoot, Meaning.RootIn]
    rw [← h.definitionIn]
    simpa using hr
  | Field l =>
    simp only [RootIn, fieldsIn] at hr
    cases hd : Specification.definitionIn p s with
    | none => simp [hd] at hr
    | some d =>
      have hd' := h.definitionIn
      rw [hd] at hd'
      have hlt := h.inside d.val hd'.symm
      have hg := List.getElem?_eq_getElem hlt
      simp only [hd, hg] at hr
      obtain ⟨D, hD, hw⟩ := written_definition hP hg
      have hc : countOf p Γ = (p.definitions.val[d.val]).parameters.val.length := by
        simp only [countOf, ← hd', Option.map_some, Option.bind_some, hg]
      rw [hc]
      simp only [fields, List.length_append, List.length_map] at hr
      have h1 := hw.parameters.length_eq
      have h2 := hw.results.length_eq
      simp only [writtenRoot]
      by_cases hl : l.val < (p.definitions.val[d.val]).parameters.val.length
      · rw [ite_eq_left hl]
        exact ⟨d.val, D, hd'.symm, hD, by omega⟩
      · rw [ite_eq_right hl]
        exact ⟨d.val, D, hd'.symm, hD, by omega⟩
  | Variable k =>
    simp only [RootIn] at hr
    simp only [writtenRoot, Meaning.RootIn]
    rw [h.count]
    exact hr

theorem definitions_in (hP : WrittenProgram p P) {ds : List Usize} (hn : ds ≠ [])
    (h : ∀ d ∈ ds, d.val < p.definitions.val.length) : Meaning.DefinitionsIn P (numbersOf ds) := by
  refine ⟨numbers_nonempty hn, fun n hm => ?_⟩
  obtain ⟨d, hd, rfl⟩ := mem_numbers'.mp hm
  rw [definitions_length hP]
  exact h d hd

theorem measure_in (hP : WrittenProgram p P) (h : ScopeIs p P s Γ r) {m : MeasureType}
    (hm : MeasureIn p s m) : Meaning.MeasureIn P Γ (writtenMeasure (countOf p Γ) m) := by
  obtain ⟨h1, h2, h3⟩ := hm
  refine ⟨numbers_nonempty h1, fun n hn => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := mem_numbers'.mp hn
    exact unit_some hP (h2 u hu)
  · unfold OwnedIn at h3
    simp only [writtenMeasure]
    cases ho : m.owned with
    | By π =>
      rw [ho] at h3
      obtain ⟨hr, hn, hd⟩ := h3
      refine ⟨root_in hP h hr, numbers_nonempty hn, fun n hn => ?_⟩
      obtain ⟨d, hd', rfl⟩ := mem_numbers'.mp hn
      obtain ⟨-, h4, h5⟩ := hd d hd'
      exact declares hP h4 h5
    | None =>
      rw [ho] at h3
      obtain ⟨u, hu, hl⟩ := h3
      exact ⟨u.val, mem_numbers.mpr hu, literal_unit hP hl⟩
    | Several =>
      rw [ho] at h3
      obtain ⟨u, hu, hl⟩ := h3
      exact ⟨u.val, mem_numbers.mpr hu, literal_unit hP hl⟩

theorem key_in (hP : WrittenProgram p P) {key : List KeyPart} (h : KeyIn p key) :
    Meaning.KeyIn P (key.map writtenPart) := by
  constructor
  · intro part hp F hF
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem hq
    have hq' : key[i]? = some q := by rw [List.getElem?_eq_getElem hi, hiq]
    obtain ⟨h1, -⟩ := h i q hq'
    rw [families_length hP]
    simp only [writtenPart] at hF
    cases hk : q.kind <;> rw [hk] at hF <;>
      simp only [writtenKey, reduceCtorEq, Meaning.KeyKind.family.injEq] at hF
    · rw [← hF]
      exact h1 _ hk
  · intro i part hi hr
    rw [List.getElem?_map] at hi
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hi
    rw [List.length_map]
    exact (h i q hq).2 hr

/-- A type but for its lists is well formed. -/
theorem base_in (hP : WrittenProgram p P) (h : ScopeIs p P s Γ r) {T : Ty}
    (hT : WellFormedType p s T) : Meaning.BaseIn P Γ (writtenBase (countOf p Γ) T.base) := by
  unfold WellFormedType at hT
  generalize T.base = E at hT
  cases E with
  | Instance ds => exact definitions_in hP hT.1 hT.2.1
  | Row d =>
    simp only at hT
    have := h.definitionIn
    rw [hT] at this
    exact this.symm
  | Measure m => exact measure_in hP h hT
  | Range x =>
    cases x with
    | Measure m => exact measure_in hP h hT
    | _ => simp [writtenBase, writtenEnd, Meaning.BaseIn, Meaning.Kind.Ordered]
  | Index x => exact ⟨definitions_in hP hT.1.1 hT.1.2.1, key_in hP hT.2⟩
  | _ => trivial

theorem type_base (c : Nat) (T : Ty) : (writtenType c T).base = writtenBase c T.base := by
  unfold writtenType
  split <;> rfl

theorem well_formed (hP : WrittenProgram p P) (h : ScopeIs p P s Γ r) {T : Ty}
    (hT : WellFormedType p s T) : Meaning.WellFormed P Γ (writtenType (countOf p Γ) T) := by
  unfold Meaning.WellFormed
  rw [type_base]
  exact base_in hP h hT

/-- What is well formed is so in a scope of the same definition with more variables. -/
theorem base_more {Γ Γ' : Meaning.Scope} (hd : Γ'.definition = Γ.definition)
    (hl : Γ.binders.length ≤ Γ'.binders.length) {E : Meaning.Base} (h : Meaning.BaseIn P Γ E) :
    Meaning.BaseIn P Γ' E := by
  have hr : ∀ root, Meaning.RootIn P Γ root → Meaning.RootIn P Γ' root := by
    intro root h
    cases root with
    | binder k => exact lt_of_lt_of_le h hl
    | _ => simpa only [Meaning.RootIn, hd] using h
  have hm : ∀ m, Meaning.MeasureIn P Γ m → Meaning.MeasureIn P Γ' m := by
    intro m h
    refine ⟨h.some, h.units, ?_⟩
    have ho := h.origin
    cases hm : m.origin with
    | one π ds =>
      rw [hm] at ho
      exact ⟨hr _ ho.1, ho.2⟩
    | none => rw [hm] at ho; exact ho
    | several => rw [hm] at ho; exact ho
  cases E with
  | measure m => exact hm m h
  | range x =>
    cases x with
    | scalar => exact h
    | measure m => exact hm m h
  | row d => exact hd.trans h
  | _ => exact h

theorem type_more {Γ Γ' : Meaning.Scope} (hd : Γ'.definition = Γ.definition)
    (hl : Γ.binders.length ≤ Γ'.binders.length) {T : Meaning.Ty} (h : Meaning.WellFormed P Γ T) :
    Meaning.WellFormed P Γ' T := base_more hd hl h

/-- A measure type with fewer units, of the same origin, is well formed. -/
theorem measure_less {F : Nat} {U V : Finset Nat} {o : Meaning.Origin}
    (h : Meaning.MeasureIn P Γ ⟨F, U, o⟩) (hs : V ⊆ U) (hn : V.Nonempty)
    (hl : (∃ π ds, o = .one π ds) ∨ ∃ u ∈ V, Meaning.IsLiteralUnit P F u) :
    Meaning.MeasureIn P Γ ⟨F, V, o⟩ := by
  refine ⟨hn, fun u hu => h.units u (hs hu), ?_⟩
  have ho := h.origin
  cases o with
  | one π ds => exact ⟨ho.1, ho.2.1, fun d hd => ⟨(ho.2.2 d hd).1, fun u hu => (ho.2.2 d hd).2 u (hs hu)⟩⟩
  | none => exact hl.resolve_left (by simp)
  | several => exact hl.resolve_left (by simp)

/-- A type that has no row and no path is well formed in every scope. -/
theorem free_in {Γ Γ' : Meaning.Scope} {T : Meaning.Ty} (hf : Meaning.Free T)
    (h : Meaning.WellFormed P Γ T) : Meaning.WellFormed P Γ' T := by
  obtain ⟨hr, hp⟩ := hf
  unfold Meaning.WellFormed at *
  unfold Meaning.Rowless at hr
  unfold Meaning.Pathless at hp
  generalize T.base = E at *
  have hm : ∀ m, E.measured = some m → Meaning.MeasureIn P Γ m → Meaning.MeasureIn P Γ' m := by
    intro m he h
    refine ⟨h.some, h.units, ?_⟩
    have ho := h.origin
    cases hm : m.origin with
    | one π ds => exact absurd hm (hp m π ds he)
    | none => rw [hm] at ho; exact ho
    | several => rw [hm] at ho; exact ho
  cases E with
  | measure m => exact hm m rfl h
  | range x =>
    cases x with
    | scalar => exact h
    | measure m => exact hm m rfl h
  | row d => exact absurd rfl (hr d)
  | _ => exact h

theorem measured_type (c : Nat) (T : Ty) :
    (writtenType c T).base.measured = (measureOf T).map (writtenMeasure c) := by
  rw [type_base]
  unfold measureOf
  generalize T.base = E
  cases E with
  | Range x => cases x <;> rfl
  | _ => rfl

theorem rowless_type {c : Nat} {T : Ty} (h : Rowless T) : Meaning.Rowless (writtenType c T) := by
  intro d hd
  rw [type_base] at hd
  unfold Specification.Rowless at h
  generalize T.base = E at *
  cases E <;> simp only [writtenBase, reduceCtorEq] at hd
  exact h _ rfl

theorem pathless_type {c : Nat} {T : Ty} (h : ∀ m, measureOf T = some m → ¬ IsBy m.owned) :
    Meaning.Pathless (writtenType c T) := by
  intro m π ds hm ho
  rw [measured_type] at hm
  obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hm
  refine h m' hm' ?_
  simp only [writtenMeasure] at ho
  cases hw : m'.owned <;> rw [hw] at ho <;> simp only [writtenOrigin, reduceCtorEq] at ho
  exact ⟨_, rfl⟩

theorem free_type {c : Nat} {T : Ty} (h : Specification.Free T) :
    Meaning.Free (writtenType c T) := ⟨rowless_type h.1, pathless_type h.2⟩

/-- A type that has no path is written the same in every definition. -/
theorem pathless_count {c c' : Nat} {T : Ty} (h : ∀ m, measureOf T = some m → ¬ IsBy m.owned) :
    writtenType c T = writtenType c' T := by
  have hm : ∀ m, measureOf T = some m → writtenMeasure c m = writtenMeasure c' m := by
    intro m hm
    have := h m hm
    unfold writtenMeasure
    cases ho : m.owned with
    | By π => exact absurd ⟨π, ho⟩ this
    | _ => rfl
  have hb : writtenBase c T.base = writtenBase c' T.base := by
    unfold measureOf at hm
    generalize T.base = E at *
    cases E with
    | Measure m => simp only [writtenBase, hm m rfl]
    | Range x =>
      cases x with
      | Measure m => simp only [writtenBase, writtenEnd, hm m rfl]
      | _ => rfl
    | _ => rfl
  unfold writtenType
  rw [hb]

/-! ## What terms are written as, by their forms -/

/-- What a form of terms is written as. -/
inductive Form (p : Program) (count : Nat) : Term → Meaning.Term → Prop
  | boolean {b} : Form p count (.Boolean b) (.boolean b)
  | number {q} : Form p count (.Number q) (.number (rational q))
  | ratio {q} : Form p count (.Ratio q) (.ratio (rational q))
  | text {t} : Form p count (.Text t) (.text (pointsOf t.val))
  | date {d} : Form p count (.Date d) (.date (dateOf d.date) d.placed)
  | time {t} : Form p count (.Time t) (.time (timeOf t.time) t.placed)
  | instant : Form p count .Instant .instant
  | own {x} : Form p count (.Parameter x) (.parameter x.val)
  | parameter {l} : l.val < count → Form p count (.Read l) (.parameter l.val)
  | result {l : Usize} {r : Nat} : l.val = count + r → Form p count (.Read l) (.result r)
  | binder {k} : Form p count (.Binder k) (.binder k.val)
  | primitive {o op es ts} : o = writtenOperator op →
      List.Forall₂ (WrittenTerm p count) es.val ts → Form p count (.Primitive o es) (.primitive op ts)
  | junction {β es ts} : List.Forall₂ (WrittenTerm p count) es.val ts →
      Form p count (.Junction β es) (.junction β ts)
  | choose {d bs t ts} : WrittenTerm p count d t →
      List.Forall₂ (fun (b : Branch) (x : Meaning.Term × Meaning.Term) =>
        WrittenTerm p count b.condition x.1 ∧ WrittenTerm p count b.body x.2) bs.val ts →
      Form p count (.Choose d bs) (.choose t ts)
  | veto {k kind m} : k = writtenVeto kind → Form p count (.Veto k m) (.veto kind m.val)
  | isVeto {a t} : WrittenTerm p count a t → Form p count (.Probe a) (.isVeto t)
  | self : Form p count .Own .self
  | project {a label ds t} : WrittenTerm p count a t →
      Form p count (.Project a label ds) (.project t label.val)
  | list {es ts} : List.Forall₂ (WrittenTerm p count) es.val ts → Form p count (.List es) (.list ts)
  | each {a op t b} : WrittenList a.operator op → WrittenTerm p count a.list t →
      WrittenTerm p count a.body b → Form p count (.Each a) (.each op t b)
  | end' {last a t} : WrittenTerm p count a t → Form p count (.End last a) (.end last t)
  | quantity {q ω} : List.Forall₂ (WrittenTerm p count) q.owner.toList ω.toList →
      Form p count (.Quantity q) (.quantity (rational q.number) q.family.val q.unit.val ω)
  | magnitude {m t} : WrittenTerm p count m.measure t →
      Form p count (.Magnitude m) (.magnitude t m.family.val m.unit.val)
  | keep {o op es ts j} : o = writtenOperator op → List.Forall₂ (WrittenTerm p count) es.val ts →
      Form p count (.Sized o es (.Keep j)) (.keep op ts j.val)
  | fresh {o op es ts F owner ω} : o = writtenOperator op →
      List.Forall₂ (WrittenTerm p count) es.val ts →
      List.Forall₂ (WrittenTerm p count) owner.toList ω.toList →
      Form p count (.Sized o es (.Fresh F owner)) (.fresh op ts F.val ω)
  | loose {a F t b} : a.operator = .Sum (.Loose F) → WrittenTerm p count a.list t →
      WrittenTerm p count a.body b → Form p count (.Each a) (.total F.val none t b)
  | total {a F o ω t b} : a.operator = .Sum (.Owned F o) → WrittenTerm p count o ω →
      WrittenTerm p count a.list t → WrittenTerm p count a.body b →
      Form p count (.Each a) (.total F.val (some ω) t b)
  | implicit {g} : Form p count (.Implicit g) (.implicit g.val)
  | apply {a args providers} :
      List.Forall₂ (fun b (x : Nat × Bool × Meaning.Term) =>
        b.literal = x.2.1 ∧ b.parameter.val = x.1 ∧
        (x.2.1 = false → WrittenTerm p count b.term x.2.2) ∧
        (x.2.1 = true → ∀ definition : Definition,
          p.definitions.val[a.definition.val]? = some definition →
          WrittenTerm p definition.parameters.val.length b.term x.2.2)) a.arguments.val args →
      List.Forall₂ (fun b x => b.implicit.val = x.1 ∧ WrittenTerm p count b.term x.2)
        a.providers.val providers →
      Form p count (.Apply a) (.apply a.definition.val a.name.val args providers)

theorem forall_of {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (hl : xs.length = ys.length)
    (h : ∀ (i : Nat) (a : A) (b : B), xs[i]? = some a → ys[i]? = some b → R a b) :
    List.Forall₂ R xs ys :=
  List.forall₂_iff_get.mpr ⟨hl, fun i hi hi' =>
    h i _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hi')⟩

theorem form_of {count : Nat} {e : Usize} {t : Meaning.Term} (h : WrittenTerm p count e t) :
    ∃ node, p.terms.val[e.val]? = some node ∧ Form p count node.term t := by
  cases h with
  | boolean hn ht => exact ⟨_, hn, ht ▸ .boolean⟩
  | number hn ht => exact ⟨_, hn, ht ▸ .number⟩
  | ratio hn ht => exact ⟨_, hn, ht ▸ .ratio⟩
  | text hn ht => exact ⟨_, hn, ht ▸ .text⟩
  | date hn ht => exact ⟨_, hn, ht ▸ .date⟩
  | time hn ht => exact ⟨_, hn, ht ▸ .time⟩
  | instant hn ht => exact ⟨_, hn, ht ▸ .instant⟩
  | own hn ht => exact ⟨_, hn, ht ▸ .own⟩
  | parameter hn ht hl => exact ⟨_, hn, ht ▸ .parameter hl⟩
  | result hn ht hl => exact ⟨_, hn, ht ▸ .result hl⟩
  | binder hn ht => exact ⟨_, hn, ht ▸ .binder⟩
  | primitive hn ht hl ha => exact ⟨_, hn, ht ▸ .primitive rfl (forall_of hl ha)⟩
  | junction hn ht hl ha => exact ⟨_, hn, ht ▸ .junction (forall_of hl ha)⟩
  | choose hn ht hd hl hc hb => exact ⟨_, hn, ht ▸ .choose hd
      (forall_of hl fun i a b h1 h2 => ⟨hc i a b h1 h2, hb i a b h1 h2⟩)⟩
  | veto hn ht => exact ⟨_, hn, ht ▸ .veto rfl⟩
  | isVeto hn ht ha => exact ⟨_, hn, ht ▸ .isVeto ha⟩
  | self hn ht => exact ⟨_, hn, ht ▸ .self⟩
  | project hn ht ha => exact ⟨_, hn, ht ▸ .project ha⟩
  | list hn ht hl ha => exact ⟨_, hn, ht ▸ .list (forall_of hl ha)⟩
  | each hn ht ho hl hb => exact ⟨_, hn, ht ▸ .each ho hl hb⟩
  | end' hn ht ha => exact ⟨_, hn, ht ▸ .end' ha⟩
  | quantity hn ht ho =>
    exact ⟨_, hn, ht ▸ .quantity (by rw [ho]; exact .nil)⟩
  | owned hn ht ho ha =>
    exact ⟨_, hn, ht ▸ .quantity (by rw [ho]; exact .cons ha .nil)⟩
  | magnitude hn ht ha => exact ⟨_, hn, ht ▸ .magnitude ha⟩
  | keep hn ht hl ha => exact ⟨_, hn, ht ▸ .keep rfl (forall_of hl ha)⟩
  | fresh hn ht hl ha => exact ⟨_, hn, ht ▸ .fresh rfl (forall_of hl ha) .nil⟩
  | freshOwned hn ht hl ho ha => exact ⟨_, hn, ht ▸ .fresh rfl (forall_of hl ha) (.cons ho .nil)⟩
  | total hn ht ho hl hb => exact ⟨_, hn, ht ▸ .loose ho hl hb⟩
  | totalOwned hn ht ho hw hl hb => exact ⟨_, hn, ht ▸ .total ho hw hl hb⟩
  | implicit hn ht => exact ⟨_, hn, ht ▸ .implicit⟩
  | apply hn ht hl h1 h2 h3 hl' h4 h5 =>
    exact ⟨_, hn, ht ▸ .apply
      (forall_of hl fun i a b ha hb => ⟨(h1 i a b ha hb).1, (h1 i a b ha hb).2, h2 i a b ha hb,
        h3 i a b ha hb⟩)
      (forall_of hl' fun i a b ha hb => ⟨h4 i a b ha hb, h5 i a b ha hb⟩)⟩

theorem form_at {count : Nat} {e : Usize} {t : Meaning.Term} {node : Node}
    (h : WrittenTerm p count e t) (hn : p.terms.val[e.val]? = some node) :
    Form p count node.term t := by
  obtain ⟨node', hn', hf⟩ := form_of h
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  exact hf

/-- The path that a term spells is the one that is written for it. -/
theorem spelled {count : Nat} {e : Usize} {root : Root} {labels : List Usize}
    (h : Spells p e root labels) : ∀ {t : Meaning.Term}, WrittenTerm p count e t →
    t.path = some ⟨writtenRoot count root, labels.map (·.val)⟩ := by
  induction h with
  | own hn ht =>
    intro t hw
    have hf := form_at hw hn
    rw [ht] at hf
    cases hf
    rfl
  | @field e node l hn ht =>
    intro t hw
    have hf := form_at hw hn
    rw [ht] at hf
    cases hf with
    | parameter hl => simp only [Meaning.Term.path, writtenRoot, ite_eq_left hl, List.map_nil]
    | result hl =>
      simp only [Meaning.Term.path, writtenRoot, ite_eq_right (show ¬ l.val < count by omega),
        List.map_nil, show l.val - count = _ from by rw [hl, Nat.add_sub_cancel_left]]
  | «variable» hn ht =>
    intro t hw
    have hf := form_at hw hn
    rw [ht] at hf
    cases hf
    rfl
  | project hn ht _ ih =>
    intro t hw
    have hf := form_at hw hn
    rw [ht] at hf
    cases hf with
    | project ha => simp only [Meaning.Term.path, ih ha, Option.map_some, List.map_append,
        List.map_cons, List.map_nil]

/-! ## Operands -/

theorem has_fits {t : Meaning.Term} {T T' : Meaning.Ty} (h : Meaning.HasType P S Γ t T)
    (hf : T.Fits T') (hw : Meaning.WellFormed P Γ T') : Meaning.HasType P S Γ t T' := by
  cases h with
  | fits hr h1 h2 h3 => exact .fits hr h1 (type_trans h2 hf) hw

theorem has_formed {t : Meaning.Term} {T : Meaning.Ty} (h : Meaning.HasType P S Γ t T) :
    Meaning.WellFormed P Γ T := by
  cases h with
  | fits _ _ _ h => exact h

theorem has_rule {t : Meaning.Term} {T : Meaning.Ty} (h : Meaning.RuleType P S Γ t T)
    (hw : Meaning.WellFormed P Γ T) : Meaning.HasType P S Γ t T := .fits h hw (type_refl T) hw

/-- The term is written for a term that has its type. -/
def OperandIs (p : Program) (P : Meaning.Program) (S : Meaning.Signature) (Γ : Meaning.Scope)
    (a : Usize) (t : Meaning.Term) : Prop :=
  WrittenTerm p (countOf p Γ) a t ∧ ∃ node, p.terms.val[a.val]? = some node ∧
    Meaning.HasType P S Γ t (writtenType (countOf p Γ) node.ty)

section Operands

variable {a : Usize} {t : Meaning.Term}

theorem operand_type (ho : OperandIs p P S Γ a t) {T : Ty} (h : Specification.HasType p a T)
    (hw : Meaning.WellFormed P Γ (writtenType (countOf p Γ) T)) :
    Meaning.HasType P S Γ t (writtenType (countOf p Γ) T) := by
  obtain ⟨-, node, hn, ht⟩ := ho
  obtain ⟨node', hn', hs⟩ := h
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  exact has_fits ht (type_fits hs) hw

theorem operand_node (ho : OperandIs p P S Γ a t) {node : Node}
    (hn : p.terms.val[a.val]? = some node) :
    Meaning.HasType P S Γ t (writtenType (countOf p Γ) node.ty) := by
  obtain ⟨-, node', hn', ht⟩ := ho
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  exact ht

theorem operand_kind (ho : OperandIs p P S Γ a t) {k : ir.types.Kind} (h : HasKind p a k) :
    Meaning.HasType P S Γ t (.item (kindBase k)) := by
  obtain ⟨node, hn, hk⟩ := h
  have := operand_node ho hn
  rwa [kind_type hk] at this

theorem operand_measure (ho : OperandIs p P S Γ a t) {Q : MeasureType → Prop}
    (h : Specification.HasMeasure p a Q) : ∃ m, Q m ∧
      Meaning.HasType P S Γ t (.item (.measure (writtenMeasure (countOf p Γ) m))) := by
  obtain ⟨node, m, hn, hm, hq⟩ := h
  have := operand_node ho hn
  rw [measure_type hm] at this
  exact ⟨m, hq, this⟩

theorem operand_range (ho : OperandIs p P S Γ a t) {Q : EndType → Prop}
    (h : HasRange p a Q) : ∃ x, Q x ∧
      Meaning.HasType P S Γ t (.item (.range (writtenEnd (countOf p Γ) x))) := by
  obtain ⟨node, x, hn, hx, hq⟩ := h
  have := operand_node ho hn
  rw [range_type hx] at this
  exact ⟨x, hq, this⟩

end Operands

theorem measure_at {t : Meaning.Term} {F : Nat} {U V : Finset Nat} {o : Meaning.Origin}
    (h : Meaning.HasType P S Γ t (.item (.measure ⟨F, U, o⟩))) (hs : V ⊆ U) (hn : V.Nonempty)
    (hl : (∃ π ds, o = .one π ds) ∨ ∃ u ∈ V, Meaning.IsLiteralUnit P F u) :
    Meaning.HasType P S Γ t (.item (.measure ⟨F, V, o⟩)) :=
  has_fits h (.item (.measure ⟨rfl, hs, origin_refl o⟩)) (measure_less (has_formed h) hs hn hl)

theorem range_at {t : Meaning.Term} {F : Nat} {U V : Finset Nat} {o : Meaning.Origin}
    (h : Meaning.HasType P S Γ t (.item (.range (.measure ⟨F, U, o⟩)))) (hs : V ⊆ U)
    (hn : V.Nonempty) (hl : (∃ π ds, o = .one π ds) ∨ ∃ u ∈ V, Meaning.IsLiteralUnit P F u) :
    Meaning.HasType P S Γ t (.item (.range (.measure ⟨F, V, o⟩))) :=
  has_fits h (.item (.range ⟨rfl, hs, origin_refl o⟩))
    (measure_less (show Meaning.MeasureIn P Γ ⟨F, U, o⟩ from has_formed h) hs hn hl)

theorem by_one {c : Nat} {o : Owned} (h : IsBy o) : ∃ π ds, writtenOrigin c o = .one π ds := by
  obtain ⟨π, rfl⟩ := h
  exact ⟨_, _, rfl⟩

/-- Two measure types that meet have a unit at which both are well formed. -/
theorem meets (hP : WrittenProgram p P) {m n : MeasureType} (h : Meet p m n) (c : Nat) :
    m.family.val = n.family.val ∧ ∃ u, {u} ⊆ numbersOf m.units.val ∧ {u} ⊆ numbersOf n.units.val ∧
      ((∃ π ds, writtenOrigin c m.owned = .one π ds) ∨
        ∃ v ∈ ({u} : Finset Nat), Meaning.IsLiteralUnit P m.family.val v) ∧
      ((∃ π ds, writtenOrigin c n.owned = .one π ds) ∨
        ∃ v ∈ ({u} : Finset Nat), Meaning.IsLiteralUnit P m.family.val v) := by
  obtain ⟨hf, -, u, h1, h2, h3⟩ := h
  refine ⟨congrArg (·.val) hf, u.val, by simpa using mem_numbers.mpr h1,
    by simpa using mem_numbers.mpr h2, ?_⟩
  rcases h3 with ⟨ha, hb⟩ | hl
  · exact ⟨.inl (by_one ha), .inl (by_one hb)⟩
  · have := literal_unit hP hl
    exact ⟨.inr ⟨_, by simp, this⟩, .inr ⟨_, by simp, this⟩⟩

/-- Measures of types that meet are of one family and one unit set. -/
theorem meet_typed (hP : WrittenProgram p P) {m n : MeasureType} (h : Meet p m n)
    {t t' : Meaning.Term} (ht : Meaning.HasType P S Γ t (.item (.measure (writtenMeasure (countOf p Γ) m))))
    (ht' : Meaning.HasType P S Γ t' (.item (.measure (writtenMeasure (countOf p Γ) n)))) :
    ∃ F U o₁ o₂, Meaning.HasType P S Γ t (.item (.measure ⟨F, U, o₁⟩)) ∧
      Meaning.HasType P S Γ t' (.item (.measure ⟨F, U, o₂⟩)) := by
  obtain ⟨hf, u, h1, h2, h3, h4⟩ := meets hP h (countOf p Γ)
  have := measure_at ht' h2 (by simp) (by rw [← hf]; exact h4)
  rw [← hf] at this
  exact ⟨_, _, _, _, measure_at ht h1 (by simp) h3, this⟩

/-- Measures of a family that has the units of another type have its units, where that has an origin
that is no path. -/
theorem units_typed {m n : MeasureType} (h : UnitsFit m n) {t : Meaning.Term}
    (ht : Meaning.HasType P S Γ t (.item (.measure (writtenMeasure (countOf p Γ) m))))
    (hn : Meaning.MeasureIn P Γ (writtenMeasure (countOf p Γ) n)) (ho : ¬ IsBy n.owned) :
    Meaning.HasType P S Γ t (.item (.measure ⟨n.family.val, numbersOf n.units.val,
      writtenOrigin (countOf p Γ) m.owned⟩)) := by
  have hl : ∃ u ∈ numbersOf n.units.val, Meaning.IsLiteralUnit P n.family.val u := by
    have := hn.origin
    simp only [writtenMeasure] at this
    cases hw : n.owned with
    | By π => exact absurd ⟨π, hw⟩ ho
    | None => rw [hw] at this; exact this
    | Several => rw [hw] at this; exact this
  rw [← h.1] at hl ⊢
  exact measure_at ht (numbers_subset h.2) hn.some (.inr hl)

theorem kinds_typed {es : List Usize} {ts : List Meaning.Term} {ks : List ir.types.Kind}
    (ho : List.Forall₂ (OperandIs p P S Γ) es ts) (hk : List.Forall₂ (HasKind p) es ks) :
    Meaning.HasTypes P S Γ ts (ks.map kindBase) := by
  induction ho generalizing ks with
  | nil =>
    cases hk
    exact .nil
  | cons h _ ih =>
    cases hk with
    | cons hk hks => exact .cons (operand_kind h hk) (ih hks)

/-! ## Primitives -/

theorem row_table {op : Meaning.Operator} {ks : List ir.types.Kind} {k : ir.types.Kind}
    (h : Row (writtenOperator op) ks k) :
    Meaning.Table op (ks.map kindBase) (kindBase k) ∧ ¬ Meaning.Shifting op := by
  generalize ho : writtenOperator op = o at h
  cases h with
  | additive hm hn =>
    subst ho
    cases op <;> simp [writtenOperator] at hm <;>
      rcases hn with rfl | rfl <;>
      exact ⟨.additive (by simp) (by simp [Meaning.Kind.Numeric]), by simp [Meaning.Shifting]⟩
  | product hn =>
    cases op <;> simp only [writtenOperator, reduceCtorEq] at ho
    rcases hn with rfl | rfl <;>
      exact ⟨.product (by simp [Meaning.Kind.Numeric]), by simp [Meaning.Shifting]⟩
  | productRight =>
    cases op <;> simp only [writtenOperator, reduceCtorEq] at ho
    exact ⟨.productLeft, by simp [Meaning.Shifting]⟩
  | productRatio =>
    cases op <;> simp only [writtenOperator, reduceCtorEq] at ho
    exact ⟨.productRatio, by simp [Meaning.Shifting]⟩
  | quotient hn hl =>
    cases op <;> simp only [writtenOperator, reduceCtorEq] at ho
    rcases hn with rfl | rfl <;> rcases hl with rfl | rfl <;>
      exact ⟨.quotient (by simp [Meaning.Kind.Numeric]) (by simp [Meaning.Kind.Numeric]),
        by simp [Meaning.Shifting]⟩
  | absolute hn =>
    cases op <;> simp only [writtenOperator, reduceCtorEq] at ho
    rcases hn with rfl | rfl <;>
      exact ⟨.absolute (by simp [Meaning.Kind.Numeric]), by simp [Meaning.Shifting]⟩
  | rounding hm hn =>
    subst ho
    cases op <;> simp [writtenOperator] at hm <;>
      rcases hn with rfl | rfl <;>
      exact ⟨.rounding (by simp) (by simp [Meaning.Kind.Numeric]), by simp [Meaning.Shifting]⟩
  | stepping hm hn =>
    subst ho
    cases op <;> simp [writtenOperator] at hm <;>
      rcases hn with rfl | rfl <;>
      exact ⟨.stepping (by simp) (by simp [Meaning.Kind.Numeric]), by simp [Meaning.Shifting]⟩
  | @ordering _ k hm hn =>
    subst ho
    cases op <;> simp [writtenOperator] at hm <;> cases k <;> simp [Ordered] at hn <;>
      exact ⟨.ordering (by simp) (by simp [Meaning.Kind.Ordered]), by simp [Meaning.Shifting]⟩
  | @is k =>
    cases op <;> simp only [writtenOperator, reduceCtorEq] at ho
    refine ⟨?_, by simp [Meaning.Shifting]⟩
    cases k
    · exact .isBoolean
    all_goals exact .isScalar
  | not =>
    cases op <;> simp only [writtenOperator, reduceCtorEq] at ho
    exact ⟨.not, by simp [Meaning.Shifting]⟩
  | toNumber =>
    cases op <;> simp only [writtenOperator, reduceCtorEq] at ho
    exact ⟨.toNumber, by simp [Meaning.Shifting]⟩
  | toRatio =>
    cases op <;> simp only [writtenOperator, reduceCtorEq] at ho
    exact ⟨.toRatio, by simp [Meaning.Shifting]⟩
  | function hm =>
    subst ho
    cases op <;> simp [writtenOperator] at hm <;>
      exact ⟨.function (by simp), by simp [Meaning.Shifting]⟩
  | power hn hl =>
    cases op <;> simp only [writtenOperator, reduceCtorEq] at ho
    rcases hn with rfl | rfl <;> rcases hl with rfl | rfl <;>
      exact ⟨.power (by simp [Meaning.Kind.Numeric]) (by simp [Meaning.Kind.Numeric]),
        by simp [Meaning.Shifting]⟩
  | textLength =>
    cases op <;> simp only [writtenOperator, reduceCtorEq] at ho
    exact ⟨.textLength, by simp [Meaning.Shifting]⟩
  | toTime =>
    cases op <;> simp only [writtenOperator, reduceCtorEq] at ho
    exact ⟨.toTime, by simp [Meaning.Shifting]⟩

theorem comparison_means {op : Meaning.Operator}
    (h : Specification.Comparison (writtenOperator op)) : Meaning.Comparison op := by
  cases op <;> simp [writtenOperator, Specification.Comparison] at h <;>
    simp [Meaning.Comparison]

theorem scaling_means {op : Meaning.Operator}
    (h : Specification.Scaling (writtenOperator op)) : Meaning.Scaling op := by
  cases op <;> simp [writtenOperator, Specification.Scaling] at h <;>
    simp [Meaning.Scaling]

theorem operand_base {a : Usize} {t : Meaning.Term} (ho : OperandIs p P S Γ a t)
    {k : ir.types.Kind} (h : HasBase p a k) : ∃ E, Meaning.HasType P S Γ t (.item E) ∧
      E.plain = kindBase k ∧ ((∃ m, E = .measure m) ∨ E = kindBase k) := by
  rcases h with h | ⟨rfl, h⟩
  · exact ⟨_, operand_kind ho h, by cases k <;> rfl, .inr rfl⟩
  · obtain ⟨m, -, hm⟩ := operand_measure ho h
    exact ⟨_, hm, rfl, .inl ⟨_, rfl⟩⟩

theorem scales_typed {op : Meaning.Operator} {es : List Usize} {ts : List Meaning.Term}
    (ho : List.Forall₂ (OperandIs p P S Γ) es ts) (h : ScalesToNumber p (writtenOperator op) es) :
    ∃ Es, Meaning.HasTypes P S Γ ts Es ∧ Meaning.Table op (Es.map Meaning.Base.plain) .number ∧
      ((∃ m, Meaning.Base.measure m ∈ Es) ∨ Meaning.Table op Es .number) ∧
      ¬ Meaning.Shifting op := by
  obtain ⟨a, b, k, l, rfl, ha, hb, hr⟩ := h
  obtain ⟨ht, hs⟩ := row_table hr
  cases ho with
  | cons h1 ho =>
    cases ho with
    | cons h2 ho =>
      cases ho
      obtain ⟨A, hA, hA', hA''⟩ := operand_base h1 ha
      obtain ⟨B, hB, hB', hB''⟩ := operand_base h2 hb
      refine ⟨[A, B], .cons hA (.cons hB .nil), ?_, ?_, hs⟩
      · simp only [List.map_cons, List.map_nil, hA', hB']
        exact ht
      · rcases hA'' with ⟨m, rfl⟩ | rfl
        · exact .inl ⟨m, by simp⟩
        · rcases hB'' with ⟨m, rfl⟩ | rfl
          · exact .inl ⟨m, by simp⟩
          · exact .inr ht

/-- A primitive of the operator table, or one on measures whose result is none. -/
theorem table_typed (hP : WrittenProgram p P) {op : Meaning.Operator} {es : List Usize}
    {ts : List Meaning.Term} {T : Ty} (ho : List.Forall₂ (OperandIs p P S Γ) es ts)
    (h : (∃ ks k, List.Forall₂ (HasKind p) es ks ∧ Row (writtenOperator op) ks k ∧
      kindOfType T = some k) ∨ MeasuresTyped p (writtenOperator op) es T) :
    Meaning.HasType P S Γ (.primitive op ts) (writtenType (countOf p Γ) T) := by
  rcases h with ⟨ks, k, hk, hr, hT⟩ | ⟨hc, hT, a, b, rfl, hm⟩ | ⟨hc, hT, hn⟩
  · rw [kind_type hT]
    obtain ⟨ht, hs⟩ := row_table hr
    exact has_rule (.plain hs (kinds_typed ho hk) ht) (by cases k <;> trivial)
  · rw [kind_type hT]
    cases ho with
    | cons h1 ho =>
      cases ho with
      | cons h2 ho =>
        cases ho
        obtain ⟨m, hm, ht⟩ := operand_measure h1 hm
        obtain ⟨n, hn, ht'⟩ := operand_measure h2 hm
        obtain ⟨F, U, o₁, o₂, h3, h4⟩ := meet_typed hP hn ht ht'
        exact has_rule (.comparison (comparison_means hc) h3 h4) trivial
  · rw [kind_type hT]
    obtain ⟨Es, hEs, ht, hm, hs⟩ := scales_typed ho hn
    rcases hm with hm | hm
    · exact has_rule (.scaling (scaling_means hc) hEs hm ht) trivial
    · exact has_rule (.plain hs hEs hm) trivial

theorem key_base {c : Nat} {E : Base} {k : KeyKind} (h : keyKind E = some k) :
    (writtenBase c E).key = some (writtenKey k) := by
  cases E <;> simp only [keyKind, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

theorem part_is {c : Nat} {T : Ty} {part : KeyPart} (h : KeyPartType T part) : T.list = none ∧
    (writtenBase c T.base).IsPart (writtenPart part) := by
  unfold KeyPartType at h
  split at h
  · next hr =>
    obtain ⟨x, ⟨hl, hb⟩, hk⟩ := h
    refine ⟨hl, ?_⟩
    rw [hb]
    exact ⟨by rw [← end_base]; exact key_base hk, hr⟩
  · next hr =>
    obtain ⟨hl, hk⟩ := h
    refine ⟨hl, ?_⟩
    have hk' := key_base (c := c) hk
    have hr' : (writtenPart part).range = false := by simpa [writtenPart] using hr
    generalize T.base = E at *
    cases E <;> simp only [keyKind, reduceCtorEq] at hk <;> exact ⟨hk', hr'⟩

theorem parts_typed {es : List Usize} {ts : List Meaning.Term} {key : List KeyPart}
    (ho : List.Forall₂ (OperandIs p P S Γ) es ts)
    (h : List.Forall₂ (fun a part => ∃ n, p.terms.val[a.val]? = some n ∧ KeyPartType n.ty part)
      es key) : ∃ Es, Meaning.HasTypes P S Γ ts Es ∧
      List.Forall₂ Meaning.Base.IsPart Es (key.map writtenPart) := by
  induction ho generalizing key with
  | nil =>
    cases h
    exact ⟨[], .nil, .nil⟩
  | cons h1 _ ih =>
    cases h with
    | cons h2 h3 =>
      obtain ⟨Es, hE, hk⟩ := ih h3
      obtain ⟨n, hn, hp⟩ := h2
      obtain ⟨hl, hi⟩ := part_is (c := countOf p Γ) hp
      have ht := operand_node h1 hn
      rw [item_type hl] at ht
      exact ⟨_, .cons ht hE, .cons hi hk⟩

theorem matches_typed {es : List Usize} {ts : List Meaning.Term} {key : List KeyPart}
    (ho : List.Forall₂ (OperandIs p P S Γ) es ts)
    (h : List.Forall₂ (fun a part => ∃ n, p.terms.val[a.val]? = some n ∧ KeyValueType n.ty part)
      es key) : ∃ Es, Meaning.HasTypes P S Γ ts Es ∧
      List.Forall₂ Meaning.Base.MatchesPart Es (key.map writtenPart) := by
  induction ho generalizing key with
  | nil =>
    cases h
    exact ⟨[], .nil, .nil⟩
  | cons h1 _ ih =>
    cases h with
    | cons h2 h3 =>
      obtain ⟨Es, hE, hk⟩ := ih h3
      obtain ⟨n, hn, hl, hp⟩ := h2
      have ht := operand_node h1 hn
      rw [item_type hl] at ht
      exact ⟨_, .cons ht hE, .cons (key_base hp) hk⟩

/-- The two operands of a primitive that has two. -/
theorem two {A B : Type} {R : A → B → Prop} {a b : A} {ts : List B}
    (h : List.Forall₂ R [a, b] ts) : ∃ x y, ts = [x, y] ∧ R a x ∧ R b y := by
  cases h with
  | cons h1 h =>
    cases h with
    | cons h2 h =>
      cases h
      exact ⟨_, _, rfl, h1, h2⟩

theorem single {A B : Type} {R : A → B → Prop} {a : A} {ts : List B}
    (h : List.Forall₂ R [a] ts) : ∃ x, ts = [x] ∧ R a x := by
  cases h with
  | cons h1 h =>
    cases h
    exact ⟨_, rfl, h1⟩

theorem end_in {R : Meaning.EndType} (h : Meaning.BaseIn P Γ (.range R)) :
    Meaning.BaseIn P Γ R.base := by
  cases R with
  | scalar => trivial
  | measure m => exact h

theorem family_kind (hS : WrittenSignature p S) {F : Usize} {kind : FamilyKind}
    (h : FamilyIs p F kind) : S.kind F.val = writtenKind kind := by
  obtain ⟨f, hf, rfl⟩ := h
  exact hS.kind _ _ hf

/-- 6.3: a primitive. -/
theorem primitive_typed (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    {op : Meaning.Operator} {es : List Usize} {ts : List Meaning.Term} {T : Ty}
    (hw : Meaning.WellFormed P Γ (writtenType (countOf p Γ) T))
    (ho : List.Forall₂ (OperandIs p P S Γ) es ts)
    (h : PrimitiveTyped p (writtenOperator op) es T) :
    Meaning.HasType P S Γ (.primitive op ts) (writtenType (countOf p Γ) T) := by
  have hT := type_base (countOf p Γ) T
  have hB : Meaning.BaseIn P Γ (writtenBase (countOf p Γ) T.base) := by
    unfold Meaning.WellFormed at hw
    rwa [hT] at hw
  cases op
  case append =>
    obtain ⟨a, b, n, m, rfl, hn, hm, hl, hl1, hl2, hb1, hb2, hle⟩ := h
    obtain ⟨x, y, rfl, h1, h2⟩ := two ho
    have t1 := operand_node h1 hn
    have t2 := operand_node h2 hm
    rw [list_type hl1] at t1
    rw [list_type hl2] at t2
    rw [list_type hl]
    exact .fits (.append (has_fits t1 (.list (base_fits hb1) le_rfl) hB)
      (has_fits t2 (.list (base_fits hb2) le_rfl) hB)) hB (.list .same hle) hB
  case top =>
    obtain ⟨a, b, rfl, hl, ha, hb⟩ := h
    obtain ⟨x, y, rfl, h1, h2⟩ := two ho
    have t1 := operand_type h1 ha hw
    rw [list_type hl] at t1 hw ⊢
    exact has_rule (.top t1 (operand_kind h2 hb)) hw
  case entry =>
    obtain ⟨x, e, es', node, hx, hle, rfl, hn, hl, hb, hk⟩ := h
    cases ho with
    | cons h1 ho =>
      obtain ⟨Es, hE, hp⟩ := parts_typed ho hk
      have t1 := operand_node h1 hn
      rw [item_type hl] at t1
      rw [hx.2] at hB
      rw [index_type hx] at hw ⊢
      exact .fits (.entry (has_fits t1 (.item (base_fits hb)) hB.1) hE hp) hB
        (.item (.index (fun _ h => h) hle)) hw
  case lookup =>
    obtain ⟨x, e, es', node, rfl, hn, hx, hl, hb, hk⟩ := h
    cases ho with
    | cons h1 ho =>
      obtain ⟨Es, hE, hp⟩ := matches_typed ho hk
      have t1 := operand_node h1 hn
      rw [index_type hx] at t1
      rw [item_type hl] at hw ⊢
      exact .fits (.lookup t1 hE hp) (has_formed t1).1 (.item (base_fits (c := countOf p Γ) hb)) hw
  case range =>
    obtain ⟨a, b, x, rfl, hx, ha, hb⟩ := h
    obtain ⟨ta, tb, rfl, h1, h2⟩ := two ho
    rw [hx.2] at hB
    have he : writtenType (countOf p Γ) ⟨none, endBase x⟩ =
        .item (writtenEnd (countOf p Γ) x).base := by
      rw [item_type rfl, end_base]
    have hwe : Meaning.WellFormed P Γ (writtenType (countOf p Γ) ⟨none, endBase x⟩) := by
      rw [he]
      exact end_in hB
    have t1 := operand_type h1 ha hwe
    have t2 := operand_type h2 hb hwe
    rw [he] at t1 t2
    rw [range_type hx] at hw ⊢
    exact has_rule (.range t1 t2) hw
  case lower =>
    obtain ⟨e, rfl, hl, hr⟩ := h
    obtain ⟨t, rfl, h1⟩ := single ho
    obtain ⟨x, hf, t1⟩ := operand_range h1 hr
    rw [item_type hl] at hw ⊢
    exact .fits (.lower t1) (end_in (has_formed t1))
      (.item (by rw [← end_base]; exact base_fits hf)) hw
  case upper =>
    obtain ⟨e, rfl, hl, hr⟩ := h
    obtain ⟨t, rfl, h1⟩ := single ho
    obtain ⟨x, hf, t1⟩ := operand_range h1 hr
    rw [item_type hl] at hw ⊢
    exact .fits (.upper t1) (end_in (has_formed t1))
      (.item (by rw [← end_base]; exact base_fits hf)) hw
  case member =>
    obtain ⟨hk, a, b, rfl, hm⟩ := h
    obtain ⟨ta, tb, rfl, h1, h2⟩ := two ho
    rw [kind_type hk]
    rcases hm with ⟨k, x, hka, hord, hr⟩ | hm
    · obtain ⟨y, ⟨rfl, hx⟩, t2⟩ := operand_range h2 hr
      have t1 := operand_kind h1 hka
      have he : ∃ j, kindBase k = .scalar j ∧ writtenEnd (countOf p Γ) y = .scalar j := by
        cases y <;> simp only [endBase, baseKind, Option.some.injEq, reduceCtorEq] at hx <;>
          subst hx <;> exact ⟨_, rfl, rfl⟩
      obtain ⟨j, hj, hj'⟩ := he
      rw [hj] at t1
      rw [hj'] at t2
      exact has_rule (.member t1 t2) trivial
    · obtain ⟨m, hm, t1⟩ := operand_measure h1 hm
      obtain ⟨x, ⟨n, rfl, hmn⟩, t2⟩ := operand_range h2 hm
      obtain ⟨hf, u, h3, h4, h5, h6⟩ := meets hP hmn (countOf p Γ)
      have t1 := measure_at t1 h3 (by simp) h5
      have t2 := range_at t2 h4 (by simp) (by rw [← hf]; exact h6)
      rw [← hf] at t2
      exact has_rule (.memberMeasure t1 t2) trivial
  case shiftDuration =>
    obtain ⟨hk, a, b, rfl, hd, hm⟩ := h
    obtain ⟨ta, tb, rfl, h1, h2⟩ := two ho
    obtain ⟨m, hm, t2⟩ := operand_measure h2 hm
    rw [kind_type hk]
    exact has_rule (.shiftDuration (operand_kind h1 hd) t2 (family_kind hS hm)) trivial
  case shiftCalendar =>
    obtain ⟨hk, a, b, rfl, hd, hm⟩ := h
    obtain ⟨ta, tb, rfl, h1, h2⟩ := two ho
    obtain ⟨m, hm, t2⟩ := operand_measure h2 hm
    rw [kind_type hk]
    exact has_rule (.shiftCalendar (operand_kind h1 hd) t2 (family_kind hS hm)) trivial
  case calendarYear =>
    obtain ⟨e, rfl, hd, hr⟩ := h
    obtain ⟨t, rfl, h1⟩ := single ho
    rw [range_type hr] at hw ⊢
    exact has_rule (.plain (by simp [Meaning.Shifting]) (.cons (operand_kind h1 hd) .nil)
      (.calendar (by simp))) hw
  case calendarMonth =>
    obtain ⟨e, rfl, hd, hr⟩ := h
    obtain ⟨t, rfl, h1⟩ := single ho
    rw [range_type hr] at hw ⊢
    exact has_rule (.plain (by simp [Meaning.Shifting]) (.cons (operand_kind h1 hd) .nil)
      (.calendar (by simp))) hw
  case calendarWeek =>
    obtain ⟨e, rfl, hd, hr⟩ := h
    obtain ⟨t, rfl, h1⟩ := single ho
    rw [range_type hr] at hw ⊢
    exact has_rule (.plain (by simp [Meaning.Shifting]) (.cons (operand_kind h1 hd) .nil)
      (.calendar (by simp))) hw
  all_goals exact table_typed hP ho h

/-! ## Measures -/

/-- A term that spells a path has its origin. -/
theorem owner_spells {e : Usize} {ω : Meaning.Term} {π : Path}
    (ho : OperandIs p P S Γ e ω) (h : OwnerSpells p e π)
    (hd : Meaning.DefinitionsIn P (numbersOf π.definitions.val)) :
    ω.path = some (writtenPath (countOf p Γ) π) ∧
      Meaning.HasType P S Γ ω (.item (.inst (numbersOf π.definitions.val))) := by
  obtain ⟨⟨node, hn, hl, hb⟩, hs⟩ := h
  refine ⟨spelled hs ho.1, ?_⟩
  have ht := operand_node ho hn
  rw [item_type hl] at ht
  exact has_fits ht (.item (base_fits (c := countOf p Γ) hb)) hd

theorem path_definitions (hP : WrittenProgram p P) {m : MeasureType} {π : Path}
    (hm : MeasureIn p s m) (ho : m.owned = .By π) :
    Meaning.DefinitionsIn P (numbersOf π.definitions.val) := by
  obtain ⟨-, -, h⟩ := hm
  simp only [OwnedIn, ho] at h
  exact definitions_in hP h.2.1 fun d hd => (h.2.2 d hd).1

/-- 6.3: the origin of an owner. -/
theorem owner_typed (hP : WrittenProgram p P) (hs : ScopeIs p P s Γ r) {m : MeasureType}
    {owner : Option Usize} {ω : Option Meaning.Term}
    (ho : List.Forall₂ (OperandIs p P S Γ) owner.toList ω.toList)
    (hm : MeasureIn p s m) (h : Specification.OriginOf p owner m.owned) :
    ∃ o, Meaning.OriginOf P S Γ ω o ∧
      Meaning.MeasureIn P Γ ⟨m.family.val, numbersOf m.units.val, o⟩ ∧
      o.Fits (writtenOrigin (countOf p Γ) m.owned) ∧ (ω = none → ¬ IsBy m.owned) ∧
      (ω ≠ none → o = writtenOrigin (countOf p Γ) m.owned) := by
  have hm' := measure_in hP hs hm
  cases owner with
  | none =>
    cases ω with
    | some t => cases ho
    | none =>
      have hl : ∃ u ∈ numbersOf m.units.val, Meaning.IsLiteralUnit P m.family.val u := by
        have := hm'.origin
        simp only [writtenMeasure] at this
        rcases h with h | h <;> rw [h] at this <;> exact this
      refine ⟨.none, .nobody, ⟨hm'.some, hm'.units, hl⟩, ?_, fun _ => ?_, by simp⟩
      · rcases h with h | h <;> rw [h]
        · exact .none
        · exact .several
      · rintro ⟨π, hπ⟩
        rcases h with h | h <;> rw [h] at hπ <;> cases hπ
  | some e =>
    cases ω with
    | none => cases ho
    | some t =>
      obtain ⟨t', ht', ho⟩ := single ho
      obtain rfl : t = t' := by simpa using ht'
      obtain ⟨π, hπ, hsp⟩ := h
      obtain ⟨h1, h2⟩ := owner_spells ho hsp (path_definitions hP hm hπ)
      refine ⟨_, .path h1 h2, ?_, ?_, by simp, fun _ => by rw [hπ]; rfl⟩
      · have := hm'
        unfold writtenMeasure at this
        rwa [hπ] at this
      · rw [hπ]
        exact origin_refl _

theorem measure_operand {a : Usize} {t : Meaning.Term} {m : MeasureType}
    (ho : OperandIs p P S Γ a t) (h : Specification.HasMeasure p a fun n => MeasureFits n m)
    (hm : Meaning.MeasureIn P Γ (writtenMeasure (countOf p Γ) m)) :
    Meaning.HasType P S Γ t (.item (.measure (writtenMeasure (countOf p Γ) m))) := by
  obtain ⟨n, hn, ht⟩ := operand_measure ho h
  exact has_fits ht (.item (.measure (measure_fits hn))) hm

theorem keep_operand (hP : WrittenProgram p P) {a : Usize} {t : Meaning.Term} {m : MeasureType}
    (ho : OperandIs p P S Γ a t)
    (h : Specification.HasMeasure p a fun n => UnitsFit n m ∧
      (n.owned = .None ∨ OwnedFits n.owned m.owned) ∧ Meet p n m)
    (hm : Meaning.MeasureIn P Γ (writtenMeasure (countOf p Γ) m)) :
    ∃ o, Meaning.HasType P S Γ t
        (.item (.measure ⟨m.family.val, numbersOf m.units.val, o⟩)) ∧
      (o = writtenOrigin (countOf p Γ) m.owned ∨ o = .none) := by
  obtain ⟨n, ⟨hu, hn, hmeet⟩, ht⟩ := operand_measure ho h
  rcases hn with hn | hn
  · obtain ⟨hf, -, u, h1, h2, h3⟩ := hmeet
    have hl : Meaning.IsLiteralUnit P n.family.val u.val := by
      rcases h3 with ⟨⟨π, hπ⟩, -⟩ | h3
      · rw [hn] at hπ
        cases hπ
      · exact literal_unit hP h3
    unfold writtenMeasure at ht
    rw [hn] at ht
    have := measure_at ht (numbers_subset hu.2) hm.some (.inr ⟨_, mem_numbers.mpr h2, hl⟩)
    rw [hu.1] at this
    exact ⟨_, this, .inr rfl⟩
  · exact ⟨_, has_fits ht (.item (.measure (measure_fits ⟨hu, hn⟩))) hm, .inl rfl⟩

theorem numeric_operand {a : Usize} {t : Meaning.Term} (ho : OperandIs p P S Γ a t)
    (h : NumericTerm p a) : ∃ k, Meaning.HasType P S Γ t (.item (.scalar k)) ∧ k.Numeric := by
  rcases h with h | h
  · exact ⟨_, operand_kind ho h, .inl rfl⟩
  · exact ⟨_, operand_kind ho h, .inr rfl⟩

theorem not_several {c : Nat} {o : Owned} (h : o ≠ .Several) :
    writtenOrigin c o ≠ .several := by
  cases o <;> simp [writtenOrigin] at h ⊢

theorem add_means {op : Meaning.Operator} (h : writtenOperator op ∈ [Operator.Add, .Subtract]) :
    op ∈ [Meaning.Operator.add, .subtract] := by
  cases op <;> simp [writtenOperator] at h <;> simp

theorem round_means {op : Meaning.Operator}
    (h : writtenOperator op ∈ [Operator.Round, .Floor, .Ceiling]) :
    op ∈ [Meaning.Operator.round, .floor, .ceiling] := by
  cases op <;> simp [writtenOperator] at h <;> simp

theorem absolute_means {op : Meaning.Operator} (h : writtenOperator op = .Absolute) :
    op = .absolute := by
  cases op <;> simp [writtenOperator] at h ⊢

theorem multiply_means {op : Meaning.Operator} (h : writtenOperator op = .Multiply) :
    op = .multiply := by
  cases op <;> simp [writtenOperator] at h ⊢

theorem factor_means {op : Meaning.Operator}
    (h : writtenOperator op ∈ [Operator.Multiply, .Divide]) :
    op ∈ [Meaning.Operator.multiply, .divide] := by
  cases op <;> simp [writtenOperator] at h <;> simp

/-- 6.3, `keep`. -/
theorem keep_typed (hP : WrittenProgram p P) {op : Meaning.Operator} {es : List Usize}
    {ts : List Meaning.Term} {j : Usize} {m : MeasureType}
    (hm : Meaning.MeasureIn P Γ (writtenMeasure (countOf p Γ) m))
    (ho : List.Forall₂ (OperandIs p P S Γ) es ts) (h : KeepTyped p (writtenOperator op) es j m) :
    Meaning.HasType P S Γ (.keep op ts j.val)
      (.item (.measure (writtenMeasure (countOf p Γ) m))) := by
  obtain ⟨hsev, ⟨e, hj, he⟩, h⟩ := h
  have hsev' := not_several (c := countOf p Γ) hsev
  refine has_rule ?_ hm
  rcases h with ⟨hf, hj0, hall⟩ | ⟨a, b, rfl, ⟨hj0, hop, hn⟩ | ⟨hj1, hop, hn⟩⟩
  · rcases hf with ⟨hop, hl⟩ | ⟨hop, hl⟩ | ⟨hop, hl⟩
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
      obtain ⟨x, y, rfl, h1, h2⟩ := two ho
      obtain ⟨o₁, t1, e1⟩ := keep_operand hP h1 (hall a (by simp)) hm
      obtain ⟨o₂, t2, e2⟩ := keep_operand hP h2 (hall b (by simp)) hm
      have hjl := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_cons, List.length_nil] at hjl
      have hj' : j.val = 0 ∨ j.val = 1 := by omega
      rcases hj' with hj' | hj'
      · rw [hj'] at hj ⊢
        obtain rfl : a = e := by simpa using hj
        exact .keepSum (add_means hop) (measure_operand h1 he hm) t2 (.inl ⟨rfl, rfl⟩) hsev'
          (.inl rfl) e2
      · rw [hj'] at hj ⊢
        obtain rfl : b = e := by simpa using hj
        exact .keepSum (add_means hop) t1 (measure_operand h2 he hm) (.inr ⟨rfl, rfl⟩) hsev'
          e1 (.inl rfl)
    · have hj' : j.val = 0 := by
        rcases hj0 with hj0 | hj0
        · exact hj0
        · revert hop hj0
          cases writtenOperator op <;> simp
      rw [hj'] at hj ⊢
      rcases hl with hl | hl
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
        obtain ⟨x, rfl, h1⟩ := single ho
        obtain rfl : a = e := by simpa using hj
        exact .keepRound (round_means hop) (measure_operand h1 he hm) hsev'
      · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
        obtain ⟨x, y, rfl, h1, h2⟩ := two ho
        obtain rfl : a = e := by simpa using hj
        obtain ⟨o₂, t2, e2⟩ := keep_operand hP h2 (hall b (by simp)) hm
        exact .keepStep (round_means hop) (measure_operand h1 he hm) t2 hsev' e2
    · have hj' : j.val = 0 := by
        rcases hj0 with hj0 | hj0
        · exact hj0
        · rw [hop] at hj0
          simp at hj0
      rw [hj'] at hj ⊢
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
      obtain ⟨x, rfl, h1⟩ := single ho
      obtain rfl : a = e := by simpa using hj
      rw [absolute_means hop]
      exact .keepAbsolute (measure_operand h1 he hm) hsev'
  · obtain ⟨x, y, rfl, h1, h2⟩ := two ho
    rw [hj0] at hj ⊢
    obtain rfl : a = e := by simpa using hj
    obtain ⟨k, t2, hk⟩ := numeric_operand h2 hn
    exact .keepLeft (factor_means hop) (measure_operand h1 he hm) t2 hk hsev'
  · obtain ⟨x, y, rfl, h1, h2⟩ := two ho
    rw [hj1] at hj ⊢
    obtain rfl : b = e := by simpa using hj
    obtain ⟨k, t1, hk⟩ := numeric_operand h1 hn
    rw [multiply_means hop]
    exact .keepRight t1 hk (measure_operand h2 he hm) hsev'

theorem loose_operand {a : Usize} {t : Meaning.Term} {m : MeasureType}
    (ho : OperandIs p P S Γ a t) (h : Specification.HasMeasure p a fun n => UnitsFit n m)
    (hm : Meaning.MeasureIn P Γ (writtenMeasure (countOf p Γ) m)) (hs : ¬ IsBy m.owned) :
    ∃ o, Meaning.HasType P S Γ t
      (.item (.measure ⟨m.family.val, numbersOf m.units.val, o⟩)) := by
  obtain ⟨n, hn, ht⟩ := operand_measure ho h
  exact ⟨_, units_typed hn ht hm hs⟩

/-- 6.3, `loose`, `fresh` and the spans. -/
theorem fresh_typed (hP : WrittenProgram p P) (hS : WrittenSignature p S)
    (hs : ScopeIs p P s Γ r) {op : Meaning.Operator} {es : List Usize}
    {ts : List Meaning.Term} {owner : Option Usize} {ω : Option Meaning.Term} {m : MeasureType}
    (hm : MeasureIn p s m) (ho : List.Forall₂ (OperandIs p P S Γ) es ts)
    (hω : List.Forall₂ (OperandIs p P S Γ) owner.toList ω.toList)
    (h : MadeTyped p (writtenOperator op) es owner m) :
    Meaning.HasType P S Γ (.fresh op ts m.family.val ω)
      (.item (.measure (writtenMeasure (countOf p Γ) m))) := by
  have hm' := measure_in hP hs hm
  have span : ∀ {kind}, SpanTyped p es owner kind m → ∃ t, ts = [t] ∧
      Meaning.HasType P S Γ t (.item (.range (.scalar .date))) ∧
      S.kind m.family.val = writtenKind kind ∧ Specification.OriginOf p owner m.owned := by
    rintro kind ⟨⟨e, rfl, hr⟩, hk, hor⟩
    obtain ⟨t, rfl, h1⟩ := single ho
    obtain ⟨x, rfl, ht⟩ := operand_range h1 hr
    exact ⟨t, rfl, ht, family_kind hS hk, hor⟩
  have made : FreshTyped p (writtenOperator op) es owner m → Meaning.HasType P S Γ
      (.fresh op ts m.family.val ω) (.item (.measure (writtenMeasure (countOf p Γ) m))) := by
    rintro (⟨hsev, rfl, hf, hall⟩ | ⟨hop, hn, hor⟩)
    · have hω' : ω = none := by
        cases ω with
        | none => rfl
        | some t => cases hω
      subst hω'
      have hb : ¬ IsBy m.owned := by
        rintro ⟨π, hπ⟩
        rw [hsev] at hπ
        cases hπ
      have hwm : writtenMeasure (countOf p Γ) m =
          ⟨m.family.val, numbersOf m.units.val, .several⟩ := by
        unfold writtenMeasure
        rw [hsev]
        rfl
      have at' : ∀ {a t}, a ∈ es → OperandIs p P S Γ a t → ∃ o, Meaning.HasType P S Γ t
          (.item (.measure ⟨m.family.val, numbersOf m.units.val, o⟩)) :=
        fun ha ho => loose_operand ho (hall _ ha) hm' hb
      rw [hwm]
      refine has_rule ?_ (hwm ▸ hm')
      rcases hf with ⟨hop, hl⟩ | ⟨hop, hl⟩ | ⟨hop, hl⟩
      · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
        obtain ⟨x, y, rfl, h1, h2⟩ := two ho
        obtain ⟨_, t1⟩ := at' (by simp) h1
        obtain ⟨_, t2⟩ := at' (by simp) h2
        exact .looseSum (add_means hop) t1 t2
      · rcases hl with hl | hl
        · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
          obtain ⟨x, rfl, h1⟩ := single ho
          obtain ⟨_, t1⟩ := at' (by simp) h1
          exact .looseRound (round_means hop) t1
        · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
          obtain ⟨x, y, rfl, h1, h2⟩ := two ho
          obtain ⟨_, t1⟩ := at' (by simp) h1
          obtain ⟨_, t2⟩ := at' (by simp) h2
          exact .looseStep (round_means hop) t1 t2
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
        obtain ⟨x, rfl, h1⟩ := single ho
        obtain ⟨_, t1⟩ := at' (by simp) h1
        rw [absolute_means hop]
        exact .looseAbsolute t1
    · obtain ⟨o, h1, h2, h3, -⟩ := owner_typed hP hs hω hm hor
      obtain ⟨Es, hE, ht, -, -⟩ := scales_typed ho hn
      exact .fits (.fresh (scaling_means hop) hE ht h1) h2
        (.item (.measure ⟨rfl, fun _ h => h, h3⟩)) hm'
  cases op
  case spanDuration =>
    obtain ⟨t, rfl, ht, hk, hor⟩ := span h
    obtain ⟨o, h1, h2, h3, -⟩ := owner_typed hP hs hω hm hor
    exact .fits (.spanDuration ht hk h1) h2 (.item (.measure ⟨rfl, fun _ h => h, h3⟩)) hm'
  case spanCalendar =>
    obtain ⟨t, rfl, ht, hk, hor⟩ := span h
    obtain ⟨o, h1, h2, h3, -⟩ := owner_typed hP hs hω hm hor
    exact .fits (.spanCalendar ht hk h1) h2 (.item (.measure ⟨rfl, fun _ h => h, h3⟩)) hm'
  all_goals exact made h

/-! ## Fields -/

theorem written_label {definition : Definition} {D : Meaning.Definition}
    (hD : WrittenDefinition p definition D) {label : Usize} {f : Usize × Ty × Usize}
    (hf : fieldOf definition label = some f) :
    (∃ (x : Nat) (q : Parameter), definition.parameters.val[x]? = some q ∧
      f = (q.label, q.declared, q.term) ∧ D.field label.val = some (.parameter x)) ∨
    (∃ (r : Nat) (o : Outlet), definition.outlets.val[r]? = some o ∧
      f = (o.label, o.declared, o.body) ∧ D.field label.val = some (.result r)) := by
  have hlabels : ∀ {A B : Type} {R : A → B → Prop} {la : A → Usize} {lb : B → Nat} {xs : List A}
      {ys : List B}, List.Forall₂ R xs ys → (∀ a b, R a b → (la a).val = lb b) →
      xs.findIdx? (fun a => la a = label) = ys.findIdx? (fun b => lb b = label.val) := by
    intro A B R la lb xs ys hall hl
    induction hall with
    | nil => rfl
    | cons hab _ ih =>
      have := hl _ _ hab
      simp only [List.findIdx?_cons, ih]
      simp only [← this, UScalar.eq_equiv]
  have hps := hlabels (la := fun x => x.label) (lb := fun q => q.label) hD.parameters
    fun a b hab => hab.label
  have hrs := hlabels (la := fun o => o.label) (lb := fun q => q.label) hD.results
    fun a b hab => hab.1
  unfold fieldOf fields at hf
  rw [List.find?_append] at hf
  unfold Meaning.Definition.field
  rw [← hps, ← hrs]
  cases hx : definition.parameters.val.findIdx? (fun x => x.label = label) with
  | some x =>
    obtain ⟨hlt, hlab, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp hx
    left
    refine ⟨x, definition.parameters.val[x], List.getElem?_eq_getElem hlt, ?_, rfl⟩
    have : (definition.parameters.val.map fun x => (x.label, x.declared, x.term)).find?
        (fun f => f.1 = label) = some ((definition.parameters.val[x]).label,
          (definition.parameters.val[x]).declared, (definition.parameters.val[x]).term) := by
      rw [List.find?_map, List.find?_eq_some_iff_getElem.mpr ⟨by simpa using hlab, x, hlt, rfl,
        fun j hj => by simpa using hbefore j hj⟩]
      rfl
    rw [this] at hf
    simp only [Option.some_or, Option.some.injEq] at hf
    exact hf.symm
  | none =>
    right
    have : (definition.parameters.val.map fun x => (x.label, x.declared, x.term)).find?
        (fun f => f.1 = label) = none := by
      rw [List.find?_map, Option.map_eq_none_iff, List.find?_eq_none]
      intro a ha
      have := List.findIdx?_eq_none_iff.mp hx a ha
      simpa using this
    rw [this, Option.none_or, List.find?_map] at hf
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨hlab, r, hr, hor, hbefore⟩ := List.find?_eq_some_iff_getElem.mp ho
    have hidx : definition.outlets.val.findIdx? (fun o => o.label = label) = some r :=
      List.findIdx?_eq_some_iff_getElem.mpr ⟨hr, by rw [hor]; simpa using hlab,
        fun j hj => by simpa using hbefore j hj⟩
    exact ⟨r, o, by rw [← hor]; exact List.getElem?_eq_getElem hr, rfl, by rw [hidx]; rfl⟩

/-- 6.3: what a path of a definition adds to a term of its instance. -/
theorem joined_labels {definition : Definition} {D : Meaning.Definition}
    (hD : WrittenDefinition p definition D) {π : Path} {after : List Usize}
    (h : joined definition π = some after) : ∃ labels,
      D.labelsTo (writtenRoot definition.parameters.val.length π.root) = some labels ∧
      after.map (·.val) = labels ++ π.labels.val.map (·.val) := by
  unfold joined at h
  cases hr : π.root with
  | Own =>
    rw [hr] at h
    obtain rfl := Option.some.inj h
    exact ⟨[], rfl, rfl⟩
  | Variable k =>
    rw [hr] at h
    simp at h
  | Field l =>
    rw [hr] at h
    obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
    unfold fields at hf
    simp only [writtenRoot]
    by_cases hl : l.val < definition.parameters.val.length
    · rw [ite_eq_left hl]
      rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map,
        List.getElem?_eq_getElem hl] at hf
      obtain ⟨q, hq, hw⟩ := written_parameter hD (List.getElem?_eq_getElem hl)
      simp only [Option.map_some, Option.some.injEq] at hf
      refine ⟨[q.label], by simp only [Meaning.Definition.labelsTo, hq, Option.map_some], ?_⟩
      rw [← hf]
      simp [hw.label]
    · rw [ite_eq_right hl]
      rw [List.getElem?_append_right (by simpa using hl), List.getElem?_map,
        List.length_map] at hf
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp hf
      obtain ⟨q, hq, hw, -⟩ := written_result hD ho
      refine ⟨[q.label], by simp only [Meaning.Definition.labelsTo, hq, Option.map_some], ?_⟩
      simp [hw]

/-- 6.3: `lift` of an origin. -/
theorem lift_origin {definition : Definition} {D : Meaning.Definition}
    (hD : WrittenDefinition p definition D) {c : Nat} {e : Usize} {t : Meaning.Term}
    (ht : WrittenTerm p c e t) {inner owned : Owned} (h : LiftOwned p e definition inner owned) :
    ((writtenOrigin definition.parameters.val.length inner).lift D t.path).Fits
      (writtenOrigin c owned) := by
  cases inner with
  | None => cases h with
    | none => exact .none
    | several => exact .several
  | Several => cases h with
    | several => exact .several
  | By π =>
    rcases h with rfl | ⟨π', before, after, rfl, hd, hj, hl, hs⟩
    · exact .several
    · obtain ⟨labels, h1, h2⟩ := joined_labels hD hj
      have h3 := spelled hs ht
      simp only [writtenOrigin, writtenPath, Meaning.Origin.lift, h1, h3, hl, List.map_append, h2,
        List.append_assoc]
      exact .one (numbers_subset hd)

theorem rest_lift {c c' : Nat} {D : Meaning.Definition} {π : Option Meaning.Path} {E E' : Base}
    (h : BaseFits E E') (hm : ∀ m, E ≠ .Measure m) (hr : ∀ m, E ≠ .Range (.Measure m))
    (hd : ∀ d, E' ≠ .Row d) :
    ((writtenBase c E).lift D π).Fits (writtenBase c' E') := by
  cases h with
  | row => exact absurd rfl (hd _)
  | rowInstance h => exact .inst (by simpa using mem_numbers.mpr h)
  | measure => exact absurd rfl (hm _)
  | range h =>
    cases h with
    | measure => exact absurd rfl (hr _)
    | _ => exact .same
  | instance' h => exact .inst (numbers_subset h)
  | index hi =>
    obtain ⟨hl, hs, hk⟩ := hi
    simp only [writtenBase, hk]
    exact .index (numbers_subset hs) hl
  | _ => exact .same

theorem list_fits {E : Meaning.Base} {T T' : Ty} {c : Nat} (hl : ListFits T.list T'.list)
    (hb : E.Fits (writtenBase c T'.base)) :
    (match T.list with
      | none => Meaning.Ty.item E
      | some n => Meaning.Ty.list E n.val).Fits (writtenType c T') := by
  unfold writtenType
  cases ha : T.list <;> cases hb' : T'.list <;> rw [ha, hb'] at hl <;> simp only [ListFits] at hl
  · exact .item hb
  · exact .list hb hl

theorem lift_type (c : Nat) (D : Meaning.Definition) (π : Option Meaning.Path) (T : Ty) :
    (writtenType c T).lift D π = match T.list with
      | none => .item ((writtenBase c T.base).lift D π)
      | some n => .list ((writtenBase c T.base).lift D π) n.val := by
  unfold writtenType
  generalize T.list = l
  cases l <;> rfl

/-- 6.3: `lift_e(T) ≼ T'`. -/
theorem lift_fits {definition : Definition} {D : Meaning.Definition}
    (hD : WrittenDefinition p definition D) {c : Nat} {e : Usize} {t : Meaning.Term}
    (ht : WrittenTerm p c e t) {T T' : Ty} (h : LiftFits p e definition T T') :
    ((writtenType definition.parameters.val.length T).lift D t.path).Fits (writtenType c T') := by
  rw [lift_type]
  unfold LiftFits at h
  have rest : (∀ m, T.base ≠ .Measure m) → (∀ m, T.base ≠ .Range (.Measure m)) →
      Subtype T T' ∧ Rowless T' → _ := fun h1 h2 h3 =>
    list_fits h3.1.1
      (rest_lift (c := definition.parameters.val.length) (c' := c) (D := D) (π := t.path)
        h3.1.2 h1 h2 h3.2)
  split at h
  · next m hb =>
    obtain ⟨hl, m', hb', hu, ho⟩ := h
    refine list_fits hl ?_
    rw [hb, hb']
    exact .measure ⟨congrArg (·.val) hu.1, numbers_subset hu.2, lift_origin hD ht ho⟩
  · next m hb =>
    obtain ⟨hl, m', hb', hu, ho⟩ := h
    refine list_fits hl ?_
    rw [hb, hb']
    exact .range ⟨congrArg (·.val) hu.1, numbers_subset hu.2, lift_origin hD ht ho⟩
  · next h1 h2 => exact rest h1 h2 h

/-! ## Parts of terms -/

/-- The term has its type in every scope that it is written for, read above it. -/
def Thesis (p : Program) (P : Meaning.Program) (S : Meaning.Signature) (count : Nat) (e : Usize)
    (t : Meaning.Term) : Prop :=
  ∀ node Γ r, p.terms.val[e.val]? = some node → ScopeIs p P node.scope Γ r → count = countOf p Γ →
    (low p e).Below r.level → Meaning.HasType P S Γ t (writtenType count node.ty)

theorem part_typed {s : Usize} {a : Usize} {t : Meaning.Term} (hΓ : ScopeIs p P s Γ r)
    (hs : HasScope p a s) (hb : (low p a).Below r.level) (hw : WrittenTerm p (countOf p Γ) a t)
    (ih : Thesis p P S (countOf p Γ) a t) : OperandIs p P S Γ a t := by
  obtain ⟨node, hn, rfl, -⟩ := hs
  exact ⟨hw, node, hn, ih node Γ r hn hΓ rfl hb⟩

theorem parts_are {s : Usize} {es : List Usize} {ts : List Meaning.Term} (hΓ : ScopeIs p P s Γ r)
    (hs : ∀ a ∈ es, HasScope p a s) (hb : ∀ a ∈ es, (low p a).Below r.level)
    (h : List.Forall₂ (fun a t => WrittenTerm p (countOf p Γ) a t ∧
      Thesis p P S (countOf p Γ) a t) es ts) : List.Forall₂ (OperandIs p P S Γ) es ts := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (part_typed hΓ (hs _ (by simp)) (hb _ (by simp)) h.1 h.2)
      (ih (fun a ha => hs a (by simp [ha])) fun a ha => hb a (by simp [ha]))

/-- What is said of a node that a term is written for. -/
structure At (p : Program) (P : Meaning.Program) (e : Usize) (node : Node) (Γ : Meaning.Scope)
    (r : Meaning.Reader) : Prop where
  premises : Premises p
  written : WrittenProgram p P
  found : p.terms.val[e.val]? = some node
  scope : ScopeIs p P node.scope Γ r
  below : (low p e).Below r.level

variable {e : Usize} {node : Node}

theorem At.formed (h : At p P e node Γ r) :
    Meaning.WellFormed P Γ (writtenType (countOf p Γ) node.ty) :=
  well_formed h.written h.scope (premises_term h.premises h.found).2.2.1

theorem At.part (h : At p P e node Γ r) {a : Usize} (ha : a ∈ parts node.term) {t : Meaning.Term}
    (hw : WrittenTerm p (countOf p Γ) a t) (ih : Thesis p P S (countOf p Γ) a t) :
    OperandIs p P S Γ a t := by
  obtain ⟨⟨-, -, h1, -⟩, ⟨h2, -⟩, -⟩ := premises_term h.premises h.found
  exact part_typed h.scope (h1 a ha) (below_trans (low_below (h2 a ha)) h.below) hw ih

theorem At.parts (h : At p P e node Γ r) {es : List Usize}
    (hs : ∀ a ∈ es, a ∈ Specification.parts node.term) {ts : List Meaning.Term}
    (ht : List.Forall₂ (fun a t => WrittenTerm p (countOf p Γ) a t ∧
      Thesis p P S (countOf p Γ) a t) es ts) : List.Forall₂ (OperandIs p P S Γ) es ts := by
  obtain ⟨⟨-, -, h1, -⟩, ⟨h2, -⟩, -⟩ := premises_term h.premises h.found
  exact parts_are h.scope (fun a ha => h1 a (hs a ha))
    (fun a ha => below_trans (low_below (h2 a (hs a ha))) h.below) ht

/-! ## Scopes of definitions -/

theorem no_variables {s : Usize} (h : variablesOf p s = []) (k : Nat) (v : Variable) :
    (variablesOf p s)[k]? ≠ some v := by
  rw [h]
  simp

/-- The scope of a definition, for the terms of it and for its provider terms. -/
theorem definition_scope (hp : Premises p) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) (L : Meaning.Level) :
    ScopeIs p P definition.scope
      ((Meaning.Scope.of d.val).ranked (some (ranks p)) false fun _ => L)
      ⟨ranks p, [], false, L⟩ := by
  obtain ⟨⟨h1, h2, h3, h4, -⟩, -⟩ := premises_definition hp hd
  refine ⟨⟨_, h1, rfl, fun _ => rfl, rfl, fun _ h => (Scope.noConfusion h), rfl, by simp⟩, ?_, rfl,
    by rw [h3]; rfl, ?_, ?_⟩
  · intro d' hd'
    obtain rfl := Option.some.inj hd'
    exact (List.getElem?_eq_some_iff.mp hd).1
  · intro k T v hT
    simp [Meaning.Scope.ranked, Meaning.Scope.of] at hT
  · intro k T hT
    simp [Meaning.Scope.ranked, Meaning.Scope.of] at hT

theorem provider_scope (hp : Premises p) {d : Usize} {definition : Definition}
    (hd : p.definitions.val[d.val]? = some definition) (L : Meaning.Level) :
    ScopeIs p P definition.provider_scope
      ((Meaning.Scope.of d.val).ranked (some (ranks p)) true fun _ => L)
      ⟨ranks p, [], true, L⟩ := by
  obtain ⟨⟨h1, h2, h3, h4, -⟩, -⟩ := premises_definition hp hd
  refine ⟨⟨_, h2, rfl, fun _ => rfl, rfl, fun _ _ => rfl, rfl, by simp⟩, ?_, rfl,
    by rw [h4]; rfl, ?_, ?_⟩
  · intro d' hd'
    obtain rfl := Option.some.inj hd'
    exact (List.getElem?_eq_some_iff.mp hd).1
  · intro k T v hT
    simp [Meaning.Scope.ranked, Meaning.Scope.of] at hT
  · intro k T hT
    simp [Meaning.Scope.ranked, Meaning.Scope.of] at hT

theorem root_scope (hp : Premises p) (L : Meaning.Level) :
    ScopeIs p P 0#usize (Meaning.Scope.root.ranked (some (ranks p)) false fun _ => L)
      ⟨ranks p, [], false, L⟩ := by
  obtain ⟨⟨h1, -, h2, -⟩, -⟩ := premises_root hp
  refine ⟨⟨_, h1, rfl, fun _ => rfl, rfl, fun _ h => (Scope.noConfusion h), rfl, by simp⟩, ?_, rfl,
    by rw [h2]; rfl, ?_, ?_⟩
  · intro d' hd'
    simp [Meaning.Scope.ranked, Meaning.Scope.root] at hd'
  · intro k T v hT
    simp [Meaning.Scope.ranked, Meaning.Scope.root] at hT
  · intro k T hT
    simp [Meaning.Scope.ranked, Meaning.Scope.root] at hT

theorem count_of {d : Usize} {definition : Definition} {Γ : Meaning.Scope}
    (hd : p.definitions.val[d.val]? = some definition) (h : Γ.definition = some d.val) :
    countOf p Γ = definition.parameters.val.length := by
  simp only [countOf, h, Option.bind_some, hd]

/-- The scope of a term, read at another level, but for the body of a list operator. -/
theorem at_scope {s : Usize} (h : ScopeIs p P s Γ r) (hb : ∀ scope, p.scopes.val[s.val]? = some scope →
    ∀ t d, scope ≠ .Body t d) (L : Meaning.Level) :
    ScopeIs p P s (Γ.at L) { r with level := L } := by
  obtain ⟨⟨scope, h1, h2, h3, h4⟩, h5, h6, h7, h8, h9⟩ := h
  refine ⟨⟨scope, h1, h2, h3, h4.ranking, h4.provider, h4.count, ?_⟩, h5, ?_, h7, h8,
    fun k T hk => type_more (Γ := Γ) (Γ' := Γ.at L) rfl le_rfl (h9 k T hk)⟩
  · intro k b hk
    rcases h4.bound k b hk with h | ⟨⟨t, d, ht⟩, -⟩
    · exact .inl h
    · exact absurd ht (hb scope h1 t d)
  · simp only [Meaning.Scope.at, h6, Option.map_some]

/-! ## Applications -/

theorem find_sorted {A : Type} {g : A → Nat} {b : A} : ∀ {l : List A},
    l.Pairwise (fun x y => g x < g y) → b ∈ l → l.find? (fun x => g x = g b) = some b := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro hp hb
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hb with rfl | hb
    · simp
    · have := hp.1 b hb
      rw [List.find?_cons]
      split
      · next h =>
        simp only [decide_eq_true_eq] at h
        omega
      · exact ih hp.2 hb

theorem sorted_nodup {A : Type} {g : A → Nat} {l : List A}
    (h : l.Pairwise (fun x y => g x < g y)) : (l.map g).Nodup :=
  List.pairwise_map.mpr (h.imp fun h => h.ne)

theorem forall_mem {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (h : List.Forall₂ R xs ys) {y : B} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at hy
  | cons h _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, by simp, h⟩
    · obtain ⟨x, hx, hr⟩ := ih hy
      exact ⟨x, by simp [hx], hr⟩

theorem forall_mem' {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (h : List.Forall₂ R xs ys) {x : A} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp at hx
  | cons h _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, by simp, h⟩
    · obtain ⟨y, hy, hr⟩ := ih hx
      exact ⟨y, by simp [hy], hr⟩

theorem forall_map {A B C : Type} {R : A → B → Prop} {f : A → C} {g : B → C} {xs : List A}
    {ys : List B} (h : List.Forall₂ R xs ys) (hr : ∀ x y, R x y → f x = g y) :
    xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, hr _ _ h, ih]

/-- A literal argument is written for one. -/
theorem quantity_written {count : Nat} {a : Usize} {t : Meaning.Term} (h : Specification.IsQuantity p a)
    (hw : WrittenTerm p count a t) : Meaning.IsQuantity t := by
  obtain ⟨node, q, hn, ht⟩ := h
  have hf := form_at hw hn
  rw [ht] at hf
  cases hf
  exact ⟨_, _, _, _, rfl⟩

theorem literal_written {count : Nat} {a : Usize} {t : Meaning.Term} (h : LiteralTerm p a)
    (hw : WrittenTerm p count a t) : Meaning.IsLiteralArgument t := by
  rcases h with h | ⟨node, es, x, y, hn, ht, he, hx, hy⟩
  · exact .inl (quantity_written h hw)
  · have hf := form_at hw hn
    rw [ht] at hf
    cases hf with
    | @primitive _ op _ ts ho hts =>
      rw [he] at hts
      obtain ⟨u, v, rfl, h1, h2⟩ := two hts
      have : op = .range := by cases op <;> simp [writtenOperator] at ho ⊢
      rw [this]
      exact .inr ⟨u, v, rfl, quantity_written hx h1, quantity_written hy h2⟩

theorem veto_written {count : Nat} {a : Usize} {t : Meaning.Term} {n : Node} {k : VetoKind}
    {m : Usize} (hn : p.terms.val[a.val]? = some n) (ht : n.term = .Veto k m)
    (hw : WrittenTerm p count a t) : Meaning.IsVeto t := by
  have hf := form_at hw hn
  rw [ht] at hf
  cases hf
  exact ⟨_, _, rfl⟩

theorem not_literal {a : Usize} {n : Node} {k : VetoKind} {m : Usize}
    (hn : p.terms.val[a.val]? = some n) (ht : n.term = .Veto k m) : ¬ LiteralTerm p a := by
  rintro (⟨node, q, hn', ht'⟩ | ⟨node, es, x, y, hn', ht', -⟩) <;> rw [hn] at hn' <;>
    obtain rfl := Option.some.inj hn' <;> rw [ht] at ht' <;> cases ht'

theorem apply_typed (hS : WrittenSignature p S) (h : At p P e node Γ r) {a : Application}
    (ht : node.term = .Apply a) {args : List (Nat × Bool × Meaning.Term)}
    {providers : List (Nat × Meaning.Term)}
    (hargs : List.Forall₂ (fun b (x : Nat × Bool × Meaning.Term) =>
      b.literal = x.2.1 ∧ b.parameter.val = x.1 ∧
      (x.2.1 = false → WrittenTerm p (countOf p Γ) b.term x.2.2 ∧
        Thesis p P S (countOf p Γ) b.term x.2.2) ∧
      (x.2.1 = true → ∀ definition : Definition,
        p.definitions.val[a.definition.val]? = some definition →
        WrittenTerm p definition.parameters.val.length b.term x.2.2 ∧
        Thesis p P S definition.parameters.val.length b.term x.2.2)) a.arguments.val args)
    (hprov : List.Forall₂ (fun b x => b.implicit.val = x.1 ∧
      WrittenTerm p (countOf p Γ) b.term x.2 ∧ Thesis p P S (countOf p Γ) b.term x.2)
        a.providers.val providers) :
    Meaning.HasType P S Γ (.apply a.definition.val a.name.val args providers)
      (writtenType (countOf p Γ) node.ty) := by
  have hp := h.premises
  have hP := h.written
  obtain ⟨⟨scope, hs, -, hsc⟩, ⟨-, hrk⟩, -, hty⟩ := premises_term hp h.found
  unfold Typed at hty
  rw [ht] at hsc hrk hty
  obtain ⟨⟨hbody, hbefore⟩, ⟨hps, hpsorted⟩, callee, hc, hasc, hasorted⟩ := hsc
  obtain ⟨hpr, callee', hc', har⟩ := hrk
  rw [hc] at hc'
  obtain rfl := Option.some.inj hc'
  obtain ⟨⟨hl, ds, hb, hd⟩, hpt, callee', hc', -, hat⟩ := hty
  rw [hc] at hc'
  obtain rfl := Option.some.inj hc'
  obtain ⟨D, hD, hDw⟩ := written_definition hP hc
  obtain ⟨-, -, hct, -⟩ := premises_definition hp hc
  have hnobody : ∀ scope, p.scopes.val[node.scope.val]? = some scope →
      ∀ t d, scope ≠ .Body t d := by
    intro scope' hs'
    rw [hs] at hs'
    obtain rfl := Option.some.inj hs'
    exact hbody
  have hbodyΓ : Γ.body = false := by
    obtain ⟨scope', hs', -, h3, -⟩ := h.scope.scope
    exact h3 (hnobody scope' hs')
  have hreader := h.scope.reader
  have hranking := h.scope.ranking
  -- The levels of the arguments and of the providers.
  let as' : Nat → Meaning.Level := fun x =>
    match a.arguments.val.find? (fun b => b.parameter.val = x) with
    | some b => high p b.term
    | none => ⟨0, 0⟩
  let bs : Nat → Meaning.Level := fun g =>
    match a.providers.val.find? (fun b => b.implicit.val = g) with
    | some b => high p b.term
    | none => ⟨0, 0⟩
  have has : ∀ b ∈ a.arguments.val, as' b.parameter.val = high p b.term := by
    intro b hb
    simp only [as', find_sorted (g := fun b : Argument => b.parameter.val) hasorted hb]
  have hbs : ∀ b ∈ a.providers.val, bs b.implicit.val = high p b.term := by
    intro b hb
    simp only [bs, find_sorted (g := fun b : Provider => b.implicit.val) hpsorted hb]
  -- The parameter that an argument binds.
  have hparam : ∀ b ∈ a.arguments.val, ∃ q, callee.parameters.val[b.parameter.val]? = some q ∧
      S.parameter a.definition.val b.parameter.val =
        writtenType callee.parameters.val.length q.declared ∧ Rowless q.declared ∧
      ((Specification.HasType p b.term q.declared ∧
        (b.literal = true ∨ Specification.Free q.declared)) ∨
        ∃ n k m, p.terms.val[b.term.val]? = some n ∧ n.term = .Veto k m) ∧
      ArgumentRanked p (rankingOf p) node q b ∧ WellFormedType p callee.scope q.declared := by
    intro b hb
    obtain ⟨q, hq, hr, hor⟩ := hat b hb
    obtain ⟨q', hq', hrank⟩ := har b hb
    rw [hq] at hq'
    obtain rfl := Option.some.inj hq'
    exact ⟨q, hq, hS.parameter _ _ _ _ hc hq, hr, hor, hrank,
      (hct q (List.mem_of_getElem? hq)).1.1⟩
  -- An argument of the scope has the type of its parameter, unless it is a veto.
  have hplain : ∀ x t, (x, false, t) ∈ args → ¬ Meaning.IsVeto t →
      Meaning.Pathless (S.parameter a.definition.val x) ∧
      Meaning.HasType P S (Γ.at (as' x)) t (S.parameter a.definition.val x) := by
    intro x t hx hv
    obtain ⟨b, hb, hlit, hbx, hwi, -⟩ := forall_mem hargs hx
    obtain ⟨hw, ih⟩ := hwi rfl
    clear hwi
    simp only at hbx hlit hw ih
    subst hbx
    obtain ⟨q, hq, hSq, hr, hor, -, hwf⟩ := hparam b hb
    rcases hor with ⟨hT, hf⟩ | ⟨n, k, m, hn, hveto⟩
    · have hf : Specification.Free q.declared := by
        rcases hf with hf | hf
        · rw [hlit] at hf
          cases hf
        · exact hf
      rw [hSq]
      refine ⟨pathless_type hf.2, ?_⟩
      rw [has b hb]
      have hΓ' := at_scope h.scope hnobody (high p b.term)
      have hop : OperandIs p P S (Γ.at (high p b.term)) b.term t :=
        part_typed hΓ' (by have := (hasc b hb).1; rwa [hlit] at this) (below_high _) hw ih
      rw [pathless_count (c' := countOf p Γ) hf.2]
      refine operand_type hop hT ?_
      have := well_formed hP (definition_scope (P := P) hp hc ⟨0, 0⟩) hwf
      have := free_in (Γ' := Γ.at (high p b.term)) (free_type hf) this
      rwa [pathless_count (c' := countOf p (Γ.at (high p b.term))) hf.2] at this
    · exact absurd (veto_written hn hveto hw) hv
  have hfalse : ∀ x t, (x, false, t) ∈ args → ∀ b ∈ a.arguments.val, b.parameter.val = x →
      b.literal = false := by
    intro x t hx b hb hbx
    obtain ⟨b', hb', hlit, hbx', -⟩ := forall_mem hargs hx
    have h1 := find_sorted (g := fun b : Argument => b.parameter.val) hasorted hb
    have h2 := find_sorted (g := fun b : Argument => b.parameter.val) hasorted hb'
    simp only at h1 h2 hbx'
    rw [hbx] at h1
    rw [hbx'] at h2
    rw [h1] at h2
    obtain rfl := Option.some.inj h2
    exact hlit
  rw [item_type hl, hb]
  refine .fits (T' := .item (.inst {a.definition.val})) (.apply as' bs hD hbodyΓ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_) ?_ (.item (.inst (by simpa using mem_numbers.mpr hd))) ?_
  · intro d hΓd
    have := h.scope.definition hs
    rw [hΓd] at this
    cases hds : definitionOf scope with
    | none => simp [hds] at this
    | some d' =>
      rw [hds] at hbefore this
      obtain rfl := Option.some.inj this
      exact hbefore.1
  · rw [← forall_map (f := fun b : Argument => b.parameter.val) hargs fun b x hbx => hbx.2.1]
    exact sorted_nodup hasorted
  · rw [← forall_map (f := fun b : Provider => b.implicit.val) hprov fun b x hbx => hbx.1]
    exact sorted_nodup hpsorted
  · intro x literal t hx
    obtain ⟨b, hb, -, hbx, -⟩ := forall_mem hargs hx
    simp only at hbx
    subst hbx
    obtain ⟨q, hq, hSq, hr, -⟩ := hparam b hb
    refine ⟨?_, by rw [hSq]; exact rowless_type hr⟩
    rw [← hDw.parameters.length_eq]
    exact (List.getElem?_eq_some_iff.mp hq).1
  · exact fun x t hx hv => (hplain x t hx hv).1
  · exact fun x t hx hv => (hplain x t hx hv).2
  · intro x t hx
    obtain ⟨b, hb, hlit, -, -, hw⟩ := forall_mem hargs hx
    exact literal_written ((hasc b hb).2.1 hlit) (hw rfl callee hc).1
  · intro x t hx
    obtain ⟨b, hb, hlit, hbx, -, hwi⟩ := forall_mem hargs hx
    obtain ⟨hw, ih⟩ := hwi rfl callee hc
    clear hwi
    simp only at hbx hlit hw ih
    subst hbx
    obtain ⟨q, hq, hSq, hr, hor, -, hwf⟩ := hparam b hb
    have hliteral := (hasc b hb).2.1 hlit
    rcases hor with ⟨hT, -⟩ | ⟨n, k, m, hn, hveto⟩
    · have hΓ' := definition_scope (P := P) hp hc (high p b.term)
      have hcount : countOf p ((Meaning.Scope.of a.definition.val).ranked (some (ranks p)) false
          fun _ => high p b.term) = callee.parameters.val.length := count_of hc rfl
      have hop : OperandIs p P S _ b.term t :=
        part_typed hΓ' (by have := (hasc b hb).1; rwa [hlit] at this) (below_high _)
          (hcount ▸ hw) (hcount ▸ ih)
      have := operand_type hop hT (well_formed hP hΓ' hwf)
      rw [hcount] at this
      rw [hSq, has b hb]
      simpa only [Meaning.Scope.literal, hreader, Option.map_some, hranking] using this
    · exact absurd hliteral (not_literal hn hveto)
  · intro x literal t hx r' hr'
    rw [hreader] at hr'
    obtain rfl := Option.some.inj hr'
    obtain ⟨b, hb, hlit, hbx, -⟩ := forall_mem hargs hx
    simp only at hbx hlit
    subst hbx
    obtain ⟨q, hq, -, -, -, hrank, -⟩ := hparam b hb
    rw [has b hb, hranking, ranks_parameter hc hq]
    obtain ⟨l, hl, hrank⟩ := hrank
    have hlev : (low p q.term).rank = l.rank.val := by
      simp only [low, levelAt_eq hl]
    rw [hlev]
    rcases hrank with hrank | ⟨⟨d, hin⟩, hnl, x, hx, hle⟩
    · exact .inl (rank_below hrank)
    · refine .inr ⟨hlit ▸ hnl, (h.scope.reads hin).provider d rfl, ?_⟩
      simp only [high, levelAt_eq hx]
      exact hle
  · intro g t hx
    obtain ⟨b, hb, hbx, -⟩ := forall_mem hprov hx
    simp only at hbx
    subst hbx
    obtain ⟨-, i, hi, hfix⟩ := hps b hb
    refine ⟨?_, fun hfixed => ?_⟩
    · rw [implicits_length hP]
      exact (List.getElem?_eq_some_iff.mp hi).1
    · have := (hS.fixed _ _ hi).mp hfixed
      rw [hfix] at this
      cases this
  · intro g t hx
    obtain ⟨b, hb, hbx, hw, ih⟩ := forall_mem hprov hx
    simp only at hbx hw ih
    subst hbx
    obtain ⟨i, hi, hT⟩ := hpt b hb
    obtain ⟨-, -, hfree, hwf, -⟩ := premises_implicit hp hi
    rw [hbs b hb, hS.implicit _ _ hi]
    have hΓ' := at_scope h.scope hnobody (high p b.term)
    have hop : OperandIs p P S (Γ.at (high p b.term)) b.term t :=
      part_typed hΓ' (hps b hb).1 (below_high _) hw ih
    rw [pathless_count (c' := countOf p Γ) hfree.2]
    refine operand_type hop hT ?_
    have := well_formed hP (root_scope (P := P) hp ⟨0, 0⟩) hwf
    have := free_in (Γ' := Γ.at (high p b.term)) (free_type hfree) this
    rwa [pathless_count (c' := countOf p (Γ.at (high p b.term))) hfree.2] at this
  · intro g t hx r' hr'
    rw [hreader] at hr'
    obtain rfl := Option.some.inj hr'
    obtain ⟨b, hb, hbx, -⟩ := forall_mem hprov hx
    simp only at hbx
    subst hbx
    obtain ⟨i, hi, hrank, -⟩ := hpr b hb
    rw [hbs b hb, hranking, ranks_implicit hi]
    exact rank_below hrank
  · refine ⟨by simp, fun d hd' => ?_⟩
    obtain rfl := Finset.mem_singleton.mp hd'
    rw [definitions_length hP]
    exact (List.getElem?_eq_some_iff.mp hc).1
  · have := h.formed
    rwa [item_type hl, hb] at this

end WrittenTypes

end Lemma.Proofs
