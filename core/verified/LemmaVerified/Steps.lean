import LemmaVerified.Choice
import LemmaVerified.FrameFunctions
import LemmaVerified.Primitives
import LemmaVerified.Premises

/-! The rules of places (`core/src/evaluation.rs`): what each does next. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

/-- The operands of a term that is a walk, and its mode. -/
def walkOf : Term → Option (Mode × List Usize)
  | .Primitive _ es => some (.Strict, es.val)
  | .Junction β es => some (.Junction β, es.val)
  | _ => none

/-- A parameter whose value is being refined: its predicates are read in a frame. -/
structure RefiningAt (p : Program) (request : Request) (frames : List Frame) (es : List Entry)
    (place : Place) (x : Usize) (r : Refining) : Prop where
  at_ : ∃ frame definition parameter v, frames[place.frame.val]? = some frame ∧
    definitionAt p frames place.frame = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧ parameter.predicates.val ≠ [] ∧
    (∀ α, Agree es α → (Rules.raw p request α frame parameter place x).reading.outcome = .value v) ∧
    IsPredicate frames r.frame place parameter.scope v ∧
    WalkAt .Checks es (parameter.predicates.val.map fun c => ⟨r.frame, c.condition⟩) r.walk

/-- The state a rule is suspended in, and goes on from. -/
def StateOk (p : Program) (request : Request) (frames : List Frame) (es : List Entry)
    (place : Place) (node : Node) : State → Prop
  | .Start => True
  | .Walk w => ∃ mode terms, walkOf node.term = some (mode, terms) ∧
      WalkAt mode es (terms.map (⟨place.frame, ·⟩)) w
  | .Choice c => ∃ d bs, node.term = .Choose d bs ∧ c.«end» = none ∧
      ChoiceAt p frames node.ty es (branchPlaces place.frame bs.val) ⟨place.frame, d⟩ c
  | .Refining r => ∃ x, node.term = .Parameter x ∧ RefiningAt p request frames es place x r

/-- A parameter is being refined. -/
def isRefining : State → Bool
  | .Refining _ => true
  | _ => false

/-- The rank of a term. -/
def rankOf (p : Program) (e : Usize) : Nat :=
  match p.terms.val[e.val]? with
  | some node => node.rank.val
  | none => 0

theorem rank_lt {p : Program} {e : Usize} {rank : Usize} (h : HasRankBelow p e rank) :
    rankOf p e < rank.val := by
  obtain ⟨node, hn, hr⟩ := h
  unfold rankOf
  rw [hn]
  exact hr

/-- What the rule of a place does next. -/
def StepOk (plan : Plan) (request : Request) (t : tables.Table) (place : Place) (node : Node)
    (state : State) : Step → Prop
  | .Need pl s => Valid plan.program t.frames.val pl ∧ rankOf plan.program pl.term < node.rank.val ∧
      Absent plan t pl ∧ StateOk plan.program request t.frames.val t.entries.val place node s ∧
      isRefining s = isRefining state
  | .Done c => Wf (placesOf plan.program t.frames.val) c.analysis ∧
      OutcomeIs plan.program t.frames.val c.analysis.outcome node.ty ∧
      Ruled plan.program request t.frames.val t.entries.val place (reading c.analysis)
        c.reads.val node.term
  | .Instance => ∃ application, node.term = .Apply application
  | .Refine scope v => isRefining state = false ∧ ∃ x d frame definition parameter,
      node.term = .Parameter x ∧ t.frames.val[place.frame.val]? = some frame ∧
      scopeAt plan.program frame = some (.Definition d) ∧
      plan.program.definitions.val[d.val]? = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧ place.term = parameter.term ∧
      scope = parameter.scope ∧ parameter.predicates.val ≠ [] ∧
      ValueIs plan.program t.frames.val v parameter.declared ∧
      ∀ α, Agree t.entries.val α →
        (Rules.raw plan.program request α frame parameter place x).reading.outcome = .value (val v)

/-- What is known where the rule of a place is applied. -/
structure At (plan : Plan) (request : Request) (owners : List intake.Owner) (pending : List Place)
    (t : tables.Table) (place : Place) (frame : Frame) (node : Node) (scope : Scope) : Prop where
  setting : Setting plan request owners
  ok : TableIs plan request owners pending t
  frameAt : t.frames.val[place.frame.val]? = some frame
  nodeAt : plan.program.terms.val[place.term.val]? = some node
  same : frame.scope = node.scope
  scopeIs : plan.program.scopes.val[node.scope.val]? = some scope
  frameOk : FrameOk plan.program request owners t.frames.val place.frame.val frame scope
  inScope : Scoped plan.program place.term node
  ranked : Ranked plan.program node
  typed : Typed plan.program node

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

theorem at_place (hs : Setting plan request owners) (hok : TableIs plan request owners pending t)
    (hv : Valid plan.program t.frames.val place) :
    ∃ frame node scope, At plan request owners pending t place frame node scope := by
  obtain ⟨frame, node, hf, hn, hsc⟩ := hv
  obtain ⟨scope, hfo⟩ := hok.made.each _ _ hf
  obtain ⟨h1, h2, h3⟩ := premises_term hs.premises hn
  refine ⟨frame, node, scope, hs, hok, hf, hn, hsc, ?_, hfo, h1, h2, h3⟩
  have := hfo.atScope
  unfold scopeAt at this
  rwa [hsc] at this

/-- A part of a term is a valid place of its frame. -/
theorem At.part (h : At plan request owners pending t place frame node scope) {a : Usize}
    (ha : a ∈ parts node.term) : Valid plan.program t.frames.val ⟨place.frame, a⟩ ∧
      rankOf plan.program a < node.rank.val := by
  obtain ⟨s, -, hparts, -⟩ := h.inScope
  obtain ⟨n, hn, hns⟩ := hparts a ha
  exact ⟨⟨frame, n, h.frameAt, hn, h.same.trans hns.symm⟩, rank_lt (h.ranked.1 a ha)⟩

/-- The entry of a place of a type has an outcome of the type. -/
theorem entry_typed (hok : TableIs plan request owners pending t) {e : Entry}
    (he : e ∈ t.entries.val) {T : Ty} (hT : HasType plan.program e.place.term T) :
    OutcomeIs plan.program t.frames.val e.analysis.outcome T := by
  obtain ⟨n, hn, hsub⟩ := hT
  exact (hok.typed e he n hn).subtype hsub

theorem entry_kind (hok : TableIs plan request owners pending t) {e : Entry}
    (he : e ∈ t.entries.val) {k : Rules.Kind} (hT : HasKind plan.program e.place.term k) :
    OfKind e.analysis.outcome k := by
  obtain ⟨n, hn, hk⟩ := hT
  intro v hv
  have := hok.typed e he n hn v hv
  cases this with
  | boolean h => rw [hk] at h; injection h with h; subst h; exact .boolean
  | number h hr => rw [hk] at h; injection h with h; subst h; exact .number hr
  | ratio h hr => rw [hk] at h; injection h with h; subst h; exact .ratio hr
  | instance' hl hb _ _ _ => unfold kindOfType at hk; simp [hl, hb, baseKind] at hk

/-- The value of a kind has the type of the kind. -/
theorem of_kind {p : Program} {frames : List Frame} {o : Outcome} {k : Rules.Kind} {T : Ty}
    (h : OfKind o k) (hk : kindOfType T = some k) : OutcomeIs p frames o T := by
  intro v hv
  cases h v hv with
  | boolean => exact .boolean hk
  | number hr => exact .number hk hr
  | ratio hr => exact .ratio hk hr

/-- The instance frame of the instance of a frame. -/
theorem At.instance' (h : At plan request owners pending t place frame node scope) {d : Usize}
    (hd : definitionOf scope = some d) : ∃ inst definition,
      t.frames.val[frame.instance.val]? = some inst ∧
      plan.program.definitions.val[d.val]? = some definition ∧
      inst.scope = definition.scope ∧ scopeAt plan.program inst = some (.Definition d) := by
  obtain ⟨inst, definition, h1, h2, h3, h4, -⟩ := h.frameOk.instance' d hd
  refine ⟨inst, definition, h1, h3, h4, ?_⟩
  unfold scopeAt
  rw [h4]
  exact (premises_definition h.setting.premises h3).1.1

theorem definitionAt_of {p : Program} {frames : List Frame} {φ : Usize} {inst : Frame} {d : Usize}
    {definition : Definition} (h1 : frames[φ.val]? = some inst)
    (h2 : scopeAt p inst = some (.Definition d)) (h3 : p.definitions.val[d.val]? = some definition) :
    definitionAt p frames φ = some definition := by
  unfold definitionAt
  unfold scopeAt at h2
  simp [h1, h2, definitionOf, h3]

theorem definition_of_scope (s : Scope) :
    checking.definition_of s ⦃ r => r = definitionOf s ⦄ := by
  unfold checking.definition_of
  cases s <;> simp [definitionOf]

theorem definition_at_spec {φ : Usize} {inst : Frame} {d : Usize}
    (h1 : t.frames.val[φ.val]? = some inst)
    (h2 : scopeAt plan.program inst = some (.Definition d)) :
    evaluation.definition_at plan.program t φ ⦃ r => r = d ⦄ := by
  unfold evaluation.definition_at
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h1
  step as ⟨f, hf⟩
  rw [he] at hf
  subst hf
  unfold scopeAt at h2
  obtain ⟨hl2, he2⟩ := List.getElem?_eq_some_iff.mp h2
  step as ⟨s, hsc⟩
  rw [he2] at hsc
  subst hsc
  have hd := definition_of_scope (.Definition d)
  step with hd as ⟨r, hr⟩
  rw [hr]
  simp [definitionOf]

theorem field_place_spec {φ : Usize} {inst : Frame} {d l : Usize} {definition : Definition}
    {f : Usize × Ty × Usize} (h1 : t.frames.val[φ.val]? = some inst)
    (h2 : scopeAt plan.program inst = some (.Definition d))
    (h3 : plan.program.definitions.val[d.val]? = some definition)
    (h4 : (fields definition)[l.val]? = some f) :
    evaluation.field_place plan.program t φ l ⦃ r => r = ⟨φ, f.2.2⟩ ⦄ := by
  unfold evaluation.field_place
  have hd := definition_at_spec (plan := plan) h1 h2
  step with hd as ⟨d', hd'⟩
  subst hd'
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h3
  step as ⟨def', hdef⟩
  rw [he] at hdef
  subst hdef
  have hft := field_term_spec h4
  step with hft as ⟨r, hr⟩
  simp [hr]

/-- A field of an instance is a valid place, of its type. -/
theorem field_valid (hs : Setting plan request owners) {φ : Usize} {inst : Frame} {d : Usize}
    {definition : Definition} {f : Usize × Ty × Usize}
    (h1 : t.frames.val[φ.val]? = some inst)
    (h2 : inst.scope = definition.scope)
    (h3 : plan.program.definitions.val[d.val]? = some definition) (h4 : f ∈ fields definition) :
    Valid plan.program t.frames.val ⟨φ, f.2.2⟩ ∧ HasType plan.program f.2.2 f.2.1 := by
  obtain ⟨⟨-, -, -, hps, hos, -⟩, -, ⟨hpt, hot, -⟩⟩ := premises_definition hs.premises h3
  unfold fields at h4
  rw [List.mem_append, List.mem_map, List.mem_map] at h4
  rcases h4 with ⟨x, hx, rfl⟩ | ⟨o, ho, rfl⟩
  · obtain ⟨i, hi, hxe⟩ := List.getElem_of_mem hx
    obtain ⟨u, hu⟩ := exists_index definition.parameters hi
    obtain ⟨⟨n, hn, hns, -⟩, -⟩ := hps u x (by rw [hu, List.getElem?_eq_getElem hi, hxe])
    exact ⟨⟨inst, n, h1, hn, h2.trans hns.symm⟩, (hpt x hx).2.1⟩
  · obtain ⟨n, hn, hns⟩ := hos o ho
    exact ⟨⟨inst, n, h1, hn, h2.trans hns.symm⟩, (hot o ho).2⟩

/-- 10.3: the analysis of another place. -/
theorem following_spec (h : At plan request owners pending t place frame node scope) {pl : Place}
    (hv : Valid plan.program t.frames.val pl) (hr : rankOf plan.program pl.term < node.rank.val)
    (hT : HasType plan.program pl.term node.ty) (hst : isRefining state = false)
    (hrule : ∀ α a reads, Follows α pl a reads →
      Rule plan.program request t.frames.val α place a reads node.term) :
    evaluation.following plan.layout t pl ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.following
  have hfind := find_spec h.setting h.ok hv
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    exact ⟨hv, hr, ho, trivial, hst.symm⟩
  | some u =>
    obtain ⟨e, he, hp⟩ := ho
    simp only
    have hix := index_entry he
    step with hix as ⟨e', he'⟩
    subst he'
    step as ⟨a, ha⟩
    subst ha
    have hroom : (alloc.vec.Vec.new Read).length < Usize.max := by simp; scalar_tac
    step as ⟨rs, hrs⟩
    have hmem := List.mem_of_getElem? he
    refine ⟨h.ok.wf e' hmem, ?_, [(pl, true)], ?_, fun α hα => hrule α _ _ ⟨?_, rfl⟩⟩
    · exact entry_typed h.ok hmem (hp ▸ hT)
    · have := (Reads.nil t.entries.val).push he true
      rw [hp] at this
      simpa [hrs] using this
    · rw [← hp, hα e' hmem]

end Lemma.Proofs
