import Proofs.Choice
import Proofs.Folds
import Proofs.FrameFunctions
import Proofs.Checking

/-! The rules of places (`core/src/evaluation/steps.rs`): what each does next. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation.walks evaluation.choices evaluation evaluation.steps evaluation.rules evaluation.parameters evaluation.elements evaluation.quantities evaluation.machine Specification

/-- The operands of a term that is a walk, and its mode. -/
def walkOf : Term → Option (Mode × List Usize)
  | .Primitive _ es => some (.Strict, es.val)
  | .Junction β es => some (.Junction β, es.val)
  | .Sized _ es (.Keep _) => some (.Strict, es.val)
  | .Sized _ es (.Fresh _ none) => some (.Strict, es.val)
  | _ => none

/-- The operands that depend on a place that is read before them (7.11). -/
def HeadedAt (p : Program) (request : Request) (frames : List Frame) (es : List Entry)
    (place : Place) (ps : List Place) : Term → Prop
  | .Quantity q => ∃ e w d, q.owner = some e ∧
      (∀ α, Agree es α → instanceOf (α ⟨place.frame, e⟩) = some w) ∧ OwnedBy p frames w d ∧
      ps = scalePlaces p d q.family (dynamicUnits p q.family [q.unit]) w
  | .Magnitude m => ∃ q family owner,
      (∀ α, Agree es α → (α ⟨place.frame, m.measure⟩).outcome = .value (.measure q family owner)) ∧
      ((owner = none ∧ ps = []) ∨ ∃ w d, owner = some w ∧ OwnedBy p frames w d ∧
        ps = scalePlaces p d m.family (dynamicUnits p m.family [m.unit]) w)
  | .Sized _ terms (.Fresh _ (some e)) => ps = terms.val.map (⟨place.frame, ·⟩) ∧
      ∃ w, ∀ α, Agree es α → instanceOf (α ⟨place.frame, e⟩) = some w
  | .Given x => ∃ frame definition parameter g m e w d, frames[place.frame.val]? = some frame ∧
      definitionAt p frames place.frame = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧ provided request frame x = some g ∧
      measureOf parameter.declared = some m ∧ parameter.owner = some e ∧
      (∀ α, Agree es α → instanceOf (α ⟨place.frame, e⟩) = some w) ∧ OwnedBy p frames w d ∧
      ps = scalePlaces p d m.family (dynamicUnits p m.family (givenUnits g)) w
  | _ => False

/-- A parameter whose value is being refined: its predicates are read in a frame. -/
structure RefiningAt (p : Program) (request : Request) (frames : List Frame) (es : List Entry)
    (place : Place) (x : Usize) (r : Refining) : Prop where
  at_ : ∃ frame definition parameter v, frames[place.frame.val]? = some frame ∧
    definitionAt p frames place.frame = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧ parameter.predicates.val ≠ [] ∧
    (∀ α, Agree es α → (Specification.raw p request α frame parameter place x).reading.outcome = .value v) ∧
    IsPredicate frames r.frame place parameter.scope v ∧
    WalkAt .Checks es (parameter.predicates.val.map fun c => ⟨r.frame, c.condition⟩) r.walk

/-- A list operator whose frames are made: the thunks of its list, its frames, and how far it is
in them. -/
structure ElementsIn (p : Program) (frames : List Frame) (es : List Entry) (place : Place)
    (node : Node) (each : Each) (ts : List Thunk) (ks : List Usize) (s : Elements) : Prop where
  list : ∀ α, Agree es α → (α ⟨place.frame, each.list⟩).outcome = .value (.list ts)
  made : AreElements frames ks place each.scope ts
  consecutive : ∀ n : Usize, n.val = ts.length → AreFrames s.first n ks
  state : match each.operator with
    | .Map => s.walk.reads.val = []
    | .Find y => s.choosing.«end» = none ∧ ChoiceAt p frames (keyAt p frames place) node.ty es
        (ks.map fun k => (⟨k, each.body⟩, ⟨k, y⟩)) none s.choosing
    | .Junction β => WalkAt (.Junction β) es (ks.map (⟨·, each.body⟩)) s.walk
    | _ => WalkAt .Strict es (ks.map (⟨·, each.body⟩)) s.walk

/-- The state a rule is suspended in, and goes on from. -/
def StateOk (p : Program) (request : Request) (frames : List Frame) (es : List Entry)
    (place : Place) (node : Node) : State → Prop
  | .Start => True
  | .Walk w => ∃ mode terms, walkOf node.term = some (mode, terms) ∧
      WalkAt mode es (terms.map (⟨place.frame, ·⟩)) w
  | .Choice c => ∃ d bs, node.term = .Choose d bs ∧ c.«end» = none ∧
      ChoiceAt p frames (keyAt p frames place) node.ty es (branchPlaces place.frame bs.val)
        (some ⟨place.frame, d⟩) c
  | .Refining r => ∃ x, node.term = .Parameter x ∧ RefiningAt p request frames es place x r
  | .Elements s => ∃ each ts ks, node.term = .Each each ∧
      ElementsIn p frames es place node each ts ks s
  | .Headed w => ∃ ps, HeadedAt p request frames es place ps node.term ∧ WalkAt .Strict es ps w

/-- Frames are made for the place, which has no entry yet: a parameter is being refined, or the
elements of a list operator are being read. The first frame of no elements is 0. -/
def hasFrames : State → Bool
  | .Refining _ => true
  | .Elements s => decide (s.first.val ≠ 0)
  | _ => false

/-- The rule of a place reads the other, whatever is known of the places without an entry and
whatever frames are made later. -/
def Needs (plan : Plan) (request : Request) (t : evaluation.table.Table) (place : Place) (term : Term)
    (pl : Place) : Prop :=
  ∀ more α a reads, FrameTree plan.program request (t.frames.val ++ more) →
    Agree t.entries.val α →
    Rule plan.program request (t.frames.val ++ more) α place a reads term → ∃ b, (pl, b) ∈ reads

/-- What the rule of a place does next. -/
def StepOk (plan : Plan) (request : Request) (t : evaluation.table.Table) (place : Place) (node : Node)
    (state : State) : Step → Prop
  | .Need pl s => Valid plan.program t.frames.val pl ∧
      (keyAt plan.program t.frames.val pl).Below (keyAt plan.program t.frames.val place) ∧
      Absent plan t pl ∧ StateOk plan.program request t.frames.val t.entries.val place node s ∧
      hasFrames s = hasFrames state ∧ Needs plan request t place node.term pl
  | .Done c => Wf (placesOf plan.program t.frames.val) c.analysis ∧
      OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place)
        c.analysis.outcome node.ty ∧
      Ruled plan.program request t.frames.val t.entries.val place (reading c.analysis)
        c.reads.val node.term
  | .Instance => ∃ application, node.term = .Apply application
  | .Rows => ∃ x d caller definition parameter n d' rows, node.term = .Given x ∧
      t.frames.val[place.frame.val]? = some caller ∧
      scopeAt plan.program caller = some (.Definition d) ∧
      plan.program.definitions.val[d.val]? = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧ place.term = parameter.given ∧
      rowDefinition parameter.declared = some d' ∧ caller.part = some n ∧
      provided request caller x = some (.Rows rows) ∧
      rows.val.length ≤ lengthOf parameter.declared
  | .Refine scope v => hasFrames state = false ∧ ∃ x d frame definition parameter,
      node.term = .Parameter x ∧ t.frames.val[place.frame.val]? = some frame ∧
      scopeAt plan.program frame = some (.Definition d) ∧
      plan.program.definitions.val[d.val]? = some definition ∧
      definition.parameters.val[x.val]? = some parameter ∧ place.term = parameter.term ∧
      scope = parameter.scope ∧ parameter.predicates.val ≠ [] ∧
      ValueIs plan.program t.frames.val (rawKey plan.program parameter frame place) v
        parameter.declared ∧
      ∀ α, Agree t.entries.val α →
        (Specification.raw plan.program request α frame parameter place x).reading.outcome = .value (val v)
  | .Elements scope es => hasFrames state = false ∧ ∃ frame each list,
      scope = each.scope ∧ ElementsAt plan t place frame node each list es.val ∧
      ∀ α, Agree t.entries.val α →
        (α ⟨place.frame, each.list⟩).outcome = .value (.list (es.val.map element))

/-- What is known where the rule of a place is applied. -/
structure At (plan : Plan) (request : Request) (owners : List evaluation.intake.Owner) (pending : List Place)
    (t : evaluation.table.Table) (place : Place) (frame : Frame) (node : Node) (scope : Scope) : Prop where
  setting : Setting plan request owners
  ok : TableIs plan request pending t
  frameAt : t.frames.val[place.frame.val]? = some frame
  nodeAt : plan.program.terms.val[place.term.val]? = some node
  same : frame.scope = node.scope
  scopeIs : plan.program.scopes.val[node.scope.val]? = some scope
  frameOk : FrameOk plan.program t.frames.val place.frame.val frame scope
  inScope : Scoped plan.program place.term node
  ranked : RankedAt plan.program (rankingOf plan.program) node (levelAt plan.program place.term)
  formed : WellFormedType plan.program node.scope node.ty
  typed : Typed plan.program node

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {t : evaluation.table.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

theorem at_place (hs : Setting plan request owners) (hok : TableIs plan request pending t)
    (hv : Valid plan.program t.frames.val place) :
    ∃ frame node scope, At plan request owners pending t place frame node scope := by
  obtain ⟨frame, node, hf, hn, hsc⟩ := hv
  obtain ⟨scope, hfo⟩ := hok.made.each _ _ hf
  obtain ⟨h1, h2, h4, h3⟩ := premises_term hs.premises hn
  refine ⟨frame, node, scope, hs, hok, hf, hn, hsc, ?_, hfo, h1, h2, h4, h3⟩
  have := hfo.atScope
  unfold scopeAt at this
  rwa [hsc] at this

theorem At.key (h : At plan request owners pending t place frame node scope) :
    keyAt plan.program t.frames.val place =
      keyOf plan.program place.term frame := keyAt_eq h.frameAt

/-- A term of the same frame that is below the term. -/
theorem At.below (h : At plan request owners pending t place frame node scope) {φ : Usize}
    {other : Frame} (hf : t.frames.val[φ.val]? = some other)
    (hi : other.instance = frame.instance) (hdep : other.depth.val ≤ frame.depth.val) {a : Usize}
    (ha : IsBelow (rankingOf plan.program) a (levelOf (levelAt plan.program place.term))) :
    (keyAt plan.program t.frames.val ⟨φ, a⟩).Below (keyAt plan.program t.frames.val place) ∧
    (keyAt plan.program t.frames.val ⟨φ, a⟩).inst =
      (keyAt plan.program t.frames.val place).inst := by
  obtain ⟨n, hn, hb⟩ := ha
  rw [h.key, keyAt_eq (pl := ⟨φ, a⟩) hf]
  unfold Level.Below levelOf at hb
  have hl := levelAt_eq hn
  have hi' := congrArg UScalar.val hi
  unfold Key.Below keyOf
  simp only [hl] at hb ⊢
  omega

/-- A term of any frame that has a lower rank. -/
theorem At.lower (h : At plan request owners pending t place frame node scope) {φ : Usize}
    {other : Frame} (hf : t.frames.val[φ.val]? = some other) {a : Usize} {rank : Usize}
    (ha : HasRankBelow (rankingOf plan.program) a rank) 
    (hr : rank.val ≤ (levelAt plan.program place.term).rank.val) :
    (keyAt plan.program t.frames.val ⟨φ, a⟩).Below (keyAt plan.program t.frames.val place) := by
  obtain ⟨n, hn, hb⟩ := ha
  rw [h.key, keyAt_eq (pl := ⟨φ, a⟩) hf]
  have hl := levelAt_eq hn
  unfold Key.Below keyOf
  simp only [hl]
  omega

/-- A part of a term is a valid place of its frame, below it. -/
theorem At.part (h : At plan request owners pending t place frame node scope) {a : Usize}
    (ha : a ∈ parts node.term) : Valid plan.program t.frames.val ⟨place.frame, a⟩ ∧
      (keyAt plan.program t.frames.val ⟨place.frame, a⟩).Below
        (keyAt plan.program t.frames.val place) ∧
      (keyAt plan.program t.frames.val ⟨place.frame, a⟩).inst =
        (keyAt plan.program t.frames.val place).inst := by
  obtain ⟨s, -, hparts, -⟩ := h.inScope
  obtain ⟨n, hn, hns⟩ := hparts a ha
  exact ⟨⟨frame, n, h.frameAt, hn, h.same.trans hns.1.symm⟩,
    h.below h.frameAt rfl (le_refl _) (h.ranked.1 a ha)⟩

theorem rowless_subtype {T T' : Ty} (hs : Subtype T T') (h : Rowless T) : Rowless T' := by
  intro d hd
  have hb := hs.2
  rw [hd] at hb
  generalize hT : T.base = b at hb
  cases hb
  exact h d hT

/-- The entry of a place has an outcome of the type of its term. -/
theorem entry_own (hok : TableIs plan request pending t) {e : Entry}
    (he : e ∈ t.entries.val) {n : Node} (hn : plan.program.terms.val[e.place.term.val]? = some n) :
    OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val e.place)
      e.analysis.outcome n.ty := hok.typed e he n hn

/-- 7.13: the values of the term are values of the type, in any scope. -/
def HasValues (p : Program) (e : Usize) (T : Ty) : Prop :=
  ∃ node, p.terms.val[e.val]? = some node ∧ ListFits node.ty.list T.list ∧
    BaseWithin node.ty.base T.base

theorem hasType_values {p : Program} {e : Usize} {T : Ty} (h : HasType p e T) :
    HasValues p e T := by
  obtain ⟨n, hn, hs⟩ := h
  exact ⟨n, hn, hs.1, .fits hs.2⟩

/-- The entry of a place below another has an outcome there of a type that its values are within. -/
theorem entry_within (hok : TableIs plan request pending t) {e : Entry}
    (he : e ∈ t.entries.val) {T : Ty} (hT : HasValues plan.program e.place.term T) {k : Key}
    (hb : (keyAt plan.program t.frames.val e.place).Below k)
    (hi : Rowless T ∨ (keyAt plan.program t.frames.val e.place).inst = k.inst) :
    OutcomeIs plan.program t.frames.val k e.analysis.outcome T := by
  obtain ⟨n, hn, hl, hw⟩ := hT
  exact fun v hv => (hok.typed e he n hn v hv).within (fun _ hx => hx.trans hb) hl hw hi

/-- The entry of a place below another has an outcome of a greater type there. -/
theorem entry_typed (hok : TableIs plan request pending t) {e : Entry}
    (he : e ∈ t.entries.val) {T : Ty} (hT : HasType plan.program e.place.term T) {k : Key}
    (hb : (keyAt plan.program t.frames.val e.place).Below k)
    (hi : Rowless T ∨ (keyAt plan.program t.frames.val e.place).inst = k.inst) :
    OutcomeIs plan.program t.frames.val k e.analysis.outcome T :=
  entry_within hok he (hasType_values hT) hb hi

theorem entry_kind (hok : TableIs plan request pending t) {e : Entry}
    (he : e ∈ t.entries.val) {k : Specification.Kind} (hT : HasKind plan.program e.place.term k) :
    OfKind e.analysis.outcome k := by
  obtain ⟨n, hn, hk⟩ := hT
  exact fun v hv => (hok.typed e he n hn v hv).kind hk

/-- The value of a kind has the type of the kind. -/
theorem of_kind {p : Program} {frames : List Frame} {key : Key} {o : Outcome} {k : Specification.Kind}
    {T : Ty} (h : OfKind o k) (hk : kindOfType T = some k) : OutcomeIs p frames key o T :=
  fun v hv => (h v hv).valueIs hk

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
    ir.queries.definition_of s ⦃ r => r = definitionOf s ⦄ := by
  unfold ir.queries.definition_of
  cases s <;> simp [definitionOf]

theorem definition_at_spec {φ : Usize} {inst : Frame} {d : Usize}
    (h1 : t.frames.val[φ.val]? = some inst)
    (h2 : scopeAt plan.program inst = some (.Definition d)) :
    evaluation.steps.definition_at plan.program t φ ⦃ r => r = d ⦄ := by
  unfold evaluation.steps.definition_at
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
    evaluation.rules.field_place plan.program t φ l ⦃ r => r = ⟨φ, f.2.2⟩ ⦄ := by
  unfold evaluation.rules.field_place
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
  obtain ⟨⟨-, -, -, -, -, hps, hos, -⟩, -, ⟨hpt, hot, -⟩⟩ := premises_definition hs.premises h3
  unfold fields at h4
  rw [List.mem_append, List.mem_map, List.mem_map] at h4
  rcases h4 with ⟨x, hx, rfl⟩ | ⟨o, ho, rfl⟩
  · obtain ⟨i, hi, hxe⟩ := List.getElem_of_mem hx
    obtain ⟨u, hu⟩ := exists_index definition.parameters hi
    obtain ⟨⟨n, hn, hns, -⟩, -⟩ := hps u x (by rw [hu, List.getElem?_eq_getElem hi, hxe])
    exact ⟨⟨inst, n, h1, hn, h2.trans hns.symm⟩, (hpt x hx).2.2.2.2.2.1⟩
  · obtain ⟨n, hn, hns⟩ := hos o ho
    exact ⟨⟨inst, n, h1, hn, h2.trans hns.1.symm⟩, (hot o ho).2⟩

/-- 10.3: the analysis of another place. -/
theorem following_spec (h : At plan request owners pending t place frame node scope) {pl : Place}
    (hv : Valid plan.program t.frames.val pl)
    (hb : (keyAt plan.program t.frames.val pl).Below (keyAt plan.program t.frames.val place))
    (hT : HasValues plan.program pl.term node.ty)
    (hi : Rowless node.ty ∨ (keyAt plan.program t.frames.val pl).inst =
      (keyAt plan.program t.frames.val place).inst)
    (hst : hasFrames state = false)
    (hrule : ∀ α a reads, Follows α pl a reads →
      Rule plan.program request t.frames.val α place a reads node.term)
    (hneeds : Needs plan request t place node.term pl) :
    evaluation.steps.following plan.layout t pl ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.steps.following
  have hfind := find_spec h.setting h.ok hv
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    exact ⟨hv, hb, ho, trivial, hst.symm, hneeds⟩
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
    · exact entry_within h.ok hmem (hp ▸ hT) (hp ▸ hb) (hp ▸ hi)
    · have := (Reads.nil t.entries.val).push he true
      rw [hp] at this
      simpa [hrs] using this
    · rw [← hp, hα e' hmem]

end Lemma.Proofs
