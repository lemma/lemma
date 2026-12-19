module

public import Proofs.QueryRecordJoin

/-! The record that `compute` of
`world.rs` builds, as a Lean function `aCompute` of the rep `st` and the reads `sr` of the abstract
step, the places `ur` that reading the units a supplied value names reads, and the records `R` of the
places it recalls; and its reads.

- `aCompute`: `compute` field by field. The rep is `aComputeRep`. The elements are those that
  `supplied_rules`, `given_rows`, `body_rules` (`map`) and the lists of the rep give directly, and
  the elements and families of the records of the places `fallback_elements`, `pass_elements`,
  `member_elements`, `picked_elements`, `end_elements` and `found_elements` add (`srcs`). The reads
  are those of the abstract step, of the units a supplied value names, of `element_rules`,
  `pick_rules`, `body_rules` and `key_rules`. `global` is `OpenGiven`, which `supplies` decides.
- `Uses`: the records that `compute` recalls are exact (the places it asks the world for).
- `reads_own`, `reads_iff`: the fields `readsOwn` and `reads` of `ARec.Rep`. -/

@[expose] public section

namespace Lemma.Ir

namespace Record

open Classical
open QueryDepthW Family RecordJoin

variable {w : Late.World}

/-! ## Helpers -/

/-- The lists of a rep that is not `Top`: `lists_of`. -/
def listsOf : ARep → List Value
  | .plain _ p => p.lists
  | _ => []

/-- The elements of the lists among some values: `add_elements` over each. -/
def elemsOfVals (vs : List Value) : List Thunk := vs.flatMap fun v => (v.asList?).getD []

/-- The place of a pending thunk: `pending_place`. -/
def pendingPlace : Thunk → Option Place
  | .pending e Ψ => some ⟨Ψ, e⟩
  | .ready _ => none

/-- The places of the pending thunks among some. -/
def pendingPlaces (ts : List Thunk) : List Place := ts.filterMap pendingPlace

/-- The member `l` of the definition of an instance: `Ctx::member`. -/
def memberOf? (w : Late.World) (i : Instance) (l : Nat) : Option MemberDecl :=
  (w.ctx.prog.definitions[i.definition]?).bind fun D => D.member l

/-- The place of the member `l` of an instance: `member_place`. -/
def memberPlace? (w : Late.World) (l : Nat) (j : Instance) : Option Place :=
  (memberOf? w j l).map fun m => ⟨j.frame l, m.expr⟩

/-- The definition of the rows of a type of a list of rows: `Ctx::row_definition`. -/
noncomputable def rowDef? (T : Ty) : Option Nat :=
  if h : ∃ dd, T = .list (.inst {dd}) ∨ T = .list (.row dd) then some (Classical.choose h) else none

/-- What forcing a thunk may give of instances: `forced_insts`. -/
def forcedInsts (R : Place → ARec) : Thunk → List Instance
  | .ready (.inst j) => [j]
  | .ready _ => []
  | .pending e Ψ => (R ⟨Ψ, e⟩).rep.parts.insts

/-- What `key_reads` reads at one element of a `Top` list: its place, and the key places of every
instance it may force to. -/
def keyReadsOf (w : Late.World) (R : Place → ARec) (t : Thunk) : List Place :=
  (pendingPlace t).toList ++ (forcedInsts R t).flatMap fun j => (keyPlaces w.ctx.prog j).getD []

/-- Whether an element may be forced (`conditions`): a ready thunk, or a pending one whose place has
an outcome. -/
def forcedB (R : Place → ARec) : Thunk → Bool
  | .ready _ => true
  | .pending e Ψ => !(R ⟨Ψ, e⟩).rep.isEmptyB

/-- The place of the condition of `find` at the element `t` at the position `k` (from 0):
`element_place`. -/
def condPlace (π : Place) (c : Expr) (t : Thunk) (k : Nat) : Place :=
  ⟨π.frame.extend π.expr t (k + 1), c⟩

/-- The element at an end of a list: `first` or `last`. -/
def endOf (first : Bool) (ts : List Thunk) : Option Thunk := if first then ts.head? else ts.getLast?

/-! ## The parts of `compute` -/

/-- `supplied_rules`, elements: the instance that stands for the rows that a request may yet give
(`rowPath`) of a `given` of a list of rows whose value may still change. -/
noncomputable def suppliedEls (w : Late.World) (π : Place) : List Thunk :=
  match π.expr with
  | .given l _ =>
    match memberOf? w π.frame.instance l with
    | some m =>
      if π.frame.instance.argument l = none ∧ w.Unsettled π.frame l m.ty then
        match rowDef? m.ty with
        | some dd => [.ready (.inst (.mk dd rowPath []))]
        | none => []
      else []
    | none => []
  | _ => []

/-- `given_rows`: the elements of the lists of the abstract step at a `given` of a list of rows
whose rows the request gives. -/
noncomputable def givenRowsEls (w : Late.World) (st : ARep) (π : Place) : List Thunk :=
  match π.expr with
  | .given l _ =>
    match memberOf? w π.frame.instance l with
    | some m =>
      if π.frame.instance.argument l = none ∧ (∃ n, w.ctx.req (π.frame.keyOf l) = some (.rows n)) ∧
          rowDef? m.ty ≠ none then elemsOfVals (listsOf st)
      else []
    | none => []
  | _ => []

/-- `body_rules`, `ElemFrom.map`: `map` of a `Top` list has its body at the unknown element. -/
noncomputable def mapEls (R : Place → ARec) (π : Place) : List Thunk :=
  match π.expr with
  | .map l b =>
    if (R ⟨π.frame, l⟩).rep.isTop then [.pending b (bodyPlace π l b).frame] else []
  | _ => []

/-- The elements that `compute` gives directly: of `supplied_rules`, `given_rows`, `map`, and the
lists of the rep (`elements`, `add_list_elements`). -/
noncomputable def directEls (w : Late.World) (st : ARep) (R : Place → ARec) (π : Place) (rep : ARep) :
    List Thunk :=
  suppliedEls w π ++ givenRowsEls w st π ++ mapEls R π ++ elemsOfVals (listsOf rep)

/-- `element_rules`: the places of the pending elements of the list of an unknown element, which a
world with late reads does not read. -/
noncomputable def elemReads (w : Late.World) (R : Place → ARec) (π : Place) : List Place :=
  match elemList? π with
  | some lp => if w.cut then [] else pendingPlaces (R lp).elems
  | none => []

/-- `pick_rules`: the places of the pending elements of a `Top` list picked from, which a world with
late reads does not read. -/
noncomputable def pickReads (w : Late.World) (R : Place → ARec) (π : Place) : List Place :=
  match π.expr.picksFrom? with
  | some l => if ¬ w.cut ∧ (R ⟨π.frame, l⟩).rep.isTop then pendingPlaces (R ⟨π.frame, l⟩).elems else []
  | none => []

/-- `body_rules`: a list operator of a `Top` list reads its list and its body at the unknown
element. -/
def bodyReads (R : Place → ARec) (π : Place) : List Place :=
  match π.expr.bodyOp? with
  | some (l, b) => if (R ⟨π.frame, l⟩).rep.isTop then [⟨π.frame, l⟩, bodyPlace π l b] else []
  | none => []

/-- The list of `unique` and `index`. -/
def keyList? : Expr → Option Expr
  | .unique l => some l
  | .index l => some l
  | _ => none

/-- `key_rules`: `unique` and `index` of a `Top` list read each element and its key places,
except in a world with late reads. -/
noncomputable def keyReads (w : Late.World) (R : Place → ARec) (π : Place) : List Place :=
  match keyList? π.expr with
  | some l =>
    if ¬ w.cut ∧ (R ⟨π.frame, l⟩).rep.isTop then (R ⟨π.frame, l⟩).elems.flatMap (keyReadsOf w R) else []
  | none => []

/-- The reads of the record: the abstract step's `sr`, the units of a supplied value `ur`, and those
of `element_rules`, `pick_rules`, `body_rules` and `key_rules`. -/
noncomputable def readsOf (w : Late.World) (sr ur : List Place) (R : Place → ARec) (π : Place) : List Place :=
  sr ++ ur ++ elemReads w R π ++ pickReads w R π ++ bodyReads R π ++ keyReads w R π

/-- `fallback_elements`: the fallback of a `given` that no argument binds and the request does not
supply, when it has an outcome. -/
noncomputable def fallbackSrc (w : Late.World) (R : Place → ARec) (π : Place) : List Place :=
  match π.expr with
  | .given l (some e) =>
    if π.frame.instance.argument l = none ∧ w.ctx.req (π.frame.keyOf l) = none ∧
        (R ⟨π.frame, e⟩).rep.isEmptyB = false then [⟨π.frame, e⟩] else []
  | _ => []

/-- `pass_elements`: the places read whose value the place passes on. -/
noncomputable def passSrc (π : Place) (rd : List Place) : List Place :=
  rd.filter fun ρ => decide (Place.Flows π ρ)

/-- `member_elements`: the member of every instance a projection's operand may be, when read. -/
noncomputable def memberSrc (w : Late.World) (R : Place → ARec) (π : Place) (rd : List Place) :
    List Place :=
  match π.expr with
  | .project e l _ _ =>
    ((R ⟨π.frame, e⟩).rep.parts.insts.filterMap (memberPlace? w l)).filter fun p => decide (p ∈ rd)
  | _ => []

/-- `picked_elements`: the places of the pending elements of a `Top` list picked from. -/
noncomputable def pickedSrc (w : Late.World) (R : Place → ARec) (π : Place) : List Place := pickReads w R π

/-- `end_elements`: the first or last element of each list of `first` or `last`, when pending and its
place has an outcome. -/
noncomputable def endSrc (R : Place → ARec) (π : Place) : List Place :=
  let go (l : Expr) (first : Bool) : List Place :=
    ((listsOf (R ⟨π.frame, l⟩).rep).filterMap fun v =>
      ((v.asList?).bind (endOf first)).bind pendingPlace).filter fun p => (R p).rep.isEmptyB = false
  match π.expr with
  | .first l => go l true
  | .last l => go l false
  | _ => []

/-- `found_elements` over one list `ts` of `find l c`: the pending elements that may be found. -/
def foundIn (R : Place → ARec) (π : Place) (c : Expr) (ts : List Thunk) : List Place :=
  let reps := ts.mapIdx fun k t => (R (condPlace π c t k)).rep
  let fs := ts.map (forcedB R)
  (ts.mapIdx fun k t => if foundAt reps fs k then pendingPlace t else none).filterMap id

/-- `find_elements`: `found_elements` over each list of `find`. -/
def foundSrc (R : Place → ARec) (π : Place) : List Place :=
  match π.expr with
  | .find l c => (listsOf (R ⟨π.frame, l⟩).rep).flatMap fun v => foundIn R π c ((v.asList?).getD [])
  | _ => []

/-- `late_rules`, in a world with late reads: the places whose elements the round before gives. They
are the pending elements of the list of an unknown element and of a `Top` list picked from, and the member
of the instance at `rowPath` that a projection of a `Top` operand may be of. -/
noncomputable def lateSrc (w : Late.World) (R : Place → ARec) (π : Place) : List Place :=
  (match elemList? π with
    | some lp => pendingPlaces (R lp).elems
    | none => []) ++
  (match π.expr.picksFrom? with
    | some l => if (R ⟨π.frame, l⟩).rep.isTop then pendingPlaces (R ⟨π.frame, l⟩).elems else []
    | none => []) ++
  (match π.expr with
    | .project e l _ _ =>
      if (R ⟨π.frame, e⟩).rep.isTop then
        ((R ⟨π.frame, e⟩).rep.parts.insts.filter fun j => decide (j.path = rowPath)).filterMap
          (memberPlace? w l)
      else []
    | _ => [])

/-- The elements that the round before gives. -/
noncomputable def lateEls (w : Late.World) (R E : Place → ARec) (π : Place) : List Thunk :=
  if w.cut then ((lateSrc w R π).filter fun p => (E p).rep.isEmptyB = false).flatMap fun p => (E p).elems
  else []

/-- The places whose records' elements and families `compute` adds. -/
noncomputable def srcs (w : Late.World) (R : Place → ARec) (π : Place) (rd : List Place) : List Place :=
  fallbackSrc w R π ++ passSrc π rd ++ memberSrc w R π rd ++ pickedSrc w R π ++ endSrc R π ++
    foundSrc R π

/-- **The record of `π`** that `compute` builds. -/
noncomputable def aCompute (w : Late.World) (st : ARep) (sr ur : List Place) (R E : Place → ARec)
    (π : Place) : ARec :=
  let rep := aComputeRep w st R E π
  let rd := readsOf w sr ur R π
  let ss := srcs w R π rd
  { rep := rep
    elems := (directEls w st R π rep ++ lateEls w R E π) ++ ss.flatMap fun ρ => (R ρ).elems
    families := ss.flatMap (fun ρ => (R ρ).families) ++
      (if rep.isTop ∧ ¬ RowsGiven w π then [π] else [])
    reads := rd
    global := decide (Late.OpenGiven w π) }

/-! ## What is asked of the inputs -/

/-- `MayRead'.supplied` at a place: what reading a unit that a supplied value of its shape names
reads. -/
def SupRead (w : Late.World) (π ρ : Place) : Prop :=
  ∃ Φ l fb D m rv f rs, π = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
    w.ctx.req (Φ.keyOf l) = some rv ∧ Shape w.ctx Φ.instance.definition l m.ty rv ∧
    rv.Names f ∧ Late.UnitReads w f rs ∧ ρ ∈ rs

/-- The records of the lists that the rules of `compute` recall (`element_rules`, `pick_rules`,
`body_rules`, `key_rules`) are exact: what the reads of the record need (`reads_complete`). -/
structure UsesL (w : Late.World) (R : Place → ARec) (π : Place) : Prop where
  elemList : ∀ lp, elemList? π = some lp → Late.ARec.Rep w lp (R lp)
  elemElems : ¬ w.cut → ∀ lp, elemList? π = some lp → ∀ e Ψ, Thunk.pending e Ψ ∈ (R lp).elems →
    Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)
  pickList : ∀ l, π.expr.picksFrom? = some l → Late.ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩)
  pickElems : ¬ w.cut → ∀ l, π.expr.picksFrom? = some l → Late.MayBePresent w ⟨π.frame, l⟩ →
    ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨π.frame, l⟩).elems → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)
  bodyList : ∀ l b, π.expr.bodyOp? = some (l, b) → Late.ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩)
  body : ∀ l b, π.expr = .product l b → Late.MayBePresent w ⟨π.frame, l⟩ →
    Late.ARec.Rep w (bodyPlace π l b) (R (bodyPlace π l b))
  keyList : ¬ w.cut → ∀ l, keyList? π.expr = some l → Late.ARec.Rep w ⟨π.frame, l⟩ (R ⟨π.frame, l⟩)
  keyElems : ¬ w.cut → ∀ l, keyList? π.expr = some l → Late.MayBePresent w ⟨π.frame, l⟩ →
    ∀ e Ψ, Thunk.pending e Ψ ∈ (R ⟨π.frame, l⟩).elems → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)

/-- The records of pending elements and of the members read late: in a world with late reads those
that the round before found, else those of the round. -/
structure LateTable (w : Late.World) (R E : Place → ARec) : Prop where
  same : ¬ w.cut → E = R
  late : w.cut → ∀ p, LateRep w p (E p)

theorem LateTable.pRep {R E : Place → ARec} (h : LateTable w R E) {p : Place}
    (hR : ¬ w.cut → Late.ARec.Rep w p (R p)) : PRep w p (E p) :=
  ⟨fun hc => by rw [h.same hc]; exact hR hc, fun hc => h.late hc p⟩

/-- The records that `compute` recalls (`recall`, `rep`, `force_rep`) are exact. -/
structure Uses (w : Late.World) (R : Place → ARec) (π : Place) : Prop extends UsesL w R π where
  pass : ∀ ρ, Late.MayRead' w π ρ → Place.Flows π ρ → Late.ARec.Rep w ρ (R ρ)
  operand : ∀ e l ds ty, π.expr = .project e l ds ty → Late.ARec.Rep w ⟨π.frame, e⟩ (R ⟨π.frame, e⟩)
  member : ∀ e l ds ty j m, π.expr = .project e l ds ty →
    Late.MayOut w ⟨π.frame, e⟩ (.val (.inst j)) → memberOf? w j l = some m →
    Late.MayRead' w π ⟨j.frame l, m.expr⟩ → Late.ARec.Rep w ⟨j.frame l, m.expr⟩ (R ⟨j.frame l, m.expr⟩)
  fallback : ∀ l e, π.expr = .given l (some e) → π.frame.instance.argument l = none →
    w.ctx.req (π.frame.keyOf l) = none → Late.ARec.Rep w ⟨π.frame, e⟩ (R ⟨π.frame, e⟩)
  endElem : ∀ l first v ts e Ψ, (π.expr = .first l ∧ first = true ∨ π.expr = .last l ∧ first = false) →
    ¬ Late.MayBePresent w ⟨π.frame, l⟩ → Late.MayOut w ⟨π.frame, l⟩ (.val v) → v.asList? = some ts →
    endOf first ts = some (.pending e Ψ) → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)
  findCond : ∀ l c v ts k t, π.expr = .find l c → ¬ Late.MayBePresent w ⟨π.frame, l⟩ →
    Late.MayOut w ⟨π.frame, l⟩ (.val v) → v.asList? = some ts → ts[k]? = some t →
    (∀ k' t', k' < k → ts[k']? = some t' → Late.MayOut w (condPlace π c t' k') (.val (.bool false))) →
    Late.ARec.Rep w (condPlace π c t k) (R (condPlace π c t k))
  findElem : ∀ l c v ts k e Ψ, π.expr = .find l c → ¬ Late.MayBePresent w ⟨π.frame, l⟩ →
    Late.MayOut w ⟨π.frame, l⟩ (.val v) → v.asList? = some ts → ts[k]? = some (.pending e Ψ) →
    (∀ k' t', k' < k → ts[k']? = some t' → Late.MayOut w (condPlace π c t' k') (.val (.bool false))) →
    Late.MayOut w (condPlace π c (.pending e Ψ) k) (.val (.bool true)) → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)

/-! ## Basic facts -/

theorem mem_pendingPlaces {ts : List Thunk} {ρ : Place} :
    ρ ∈ pendingPlaces ts ↔ Thunk.pending ρ.expr ρ.frame ∈ ts := by
  simp only [pendingPlaces, List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, hp⟩
    cases t with
    | ready v => cases hp
    | pending e Ψ =>
      simp only [pendingPlace, Option.some.injEq] at hp
      subst hp
      exact ht
  · intro h
    exact ⟨_, h, rfl⟩

theorem mem_elemsOfVals {vs : List Value} {t : Thunk} :
    t ∈ elemsOfVals vs ↔ ∃ v ∈ vs, ∃ ts, v.asList? = some ts ∧ t ∈ ts := by
  simp only [elemsOfVals, List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, ht⟩
    rcases h : v.asList? with _ | ts
    · rw [h] at ht
      simp at ht
    · rw [h] at ht
      exact ⟨v, hv, ts, h, ht⟩
  · rintro ⟨v, hv, ts, h, ht⟩
    exact ⟨v, hv, by rw [h]; exact ht⟩

theorem listLike_of {v : Value} {ts : List Thunk} (h : v.asList? = some ts) : v.IsListLike :=
  ⟨ts, h⟩

/-- The lists of an exact rep that is not `Top` are the list values of the set. -/
theorem listsOf_exact {S : Outcome → Prop} {a : ARep} (h : Exact S a) {v : Value} :
    v ∈ listsOf a ↔ S (.val v) ∧ v.IsListLike ∧ ¬ ∃ o, S o ∧ o.HasPresent := by
  rcases a with p | r | ⟨f, p⟩
  · simp only [listsOf, List.not_mem_nil, false_iff]
    rintro ⟨-, -, hn⟩
    exact hn (h.top.mp ⟨p, rfl⟩)
  · simp only [listsOf, List.not_mem_nil, false_iff]
    rintro ⟨hs, hl, -⟩
    have := ((h.single r rfl).2 _).mp hs
    cases this
    exact rigid_not_listLike (h.single v rfl).1 hl
  · simp only [listsOf]
    constructor
    · intro hv
      have hl := h.listsLike v (by simpa [ARep.parts] using hv)
      refine ⟨(h.lists f p rfl v hl).mpr hv, hl, fun hp => ?_⟩
      obtain ⟨q, hq⟩ := h.top.mpr hp
      cases hq
    · rintro ⟨hs, hl, -⟩
      exact (h.lists f p rfl v hl).mp hs

theorem listsOf_rep {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) {v : Value} :
    v ∈ listsOf a.rep ↔ Late.MayOut w ρ (.val v) ∧ v.IsListLike ∧ ¬ Late.MayBePresent w ρ :=
  listsOf_exact (rep_exact h)

theorem isTop_iff {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) :
    a.rep.isTop = true ↔ Late.MayBePresent w ρ := AbsStep.rep_isTop h

theorem isEmptyB_false {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) :
    a.rep.isEmptyB = false ↔ ∃ o, Late.MayOut w ρ o := by
  have := Decide.rep_isEmpty h
  cases hb : a.rep.isEmptyB
  · simp only [hb, Bool.false_eq_true, false_iff, not_not, true_iff] at this ⊢
    exact this
  · simp only [hb, true_iff, Bool.true_eq_false, false_iff] at this ⊢
    exact this

/-- A pending element of a record's place is one of its elements. -/
theorem pending_mem {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) {e : Expr} {Ψ : Frame}
    (ht : Late.ElemFrom w ρ (.pending e Ψ)) : Thunk.pending e Ψ ∈ a.elems := by
  rcases (h.elems _).mp ht with h' | ⟨-, σ, -, hr⟩
  · exact h'
  · exact absurd hr readyOf_pending

theorem elem_of_mem {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) {t : Thunk} (ht : t ∈ a.elems) :
    Late.ElemFrom w ρ t := (h.elems t).mpr (Or.inl ht)

/-! ## `AStepOwn`, `MayReadOwn` -/

/-- A rule but `openReads` is a rule. -/
theorem aStepOwn_aStep {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (h : Late.AStepOwn w M π rs o) : Late.AStep w M π rs o := by
  cases h with
  | step h he hc hl => exact .step h he hc hl
  | supplied hb hD hm hs ho => exact .supplied hb hD hm hs ho
  | member hj hD hm h hl => exact .member hj hD hm h hl
  | head hl hv h => exact .head hl hv h
  | tail hl hv ht h => exact .tail hl hv ht h
  | found hl hv ht hf hc h hch => exact .found hl hv ht hf hc h hch
  | keys hx hl hv h ho => exact .keys hx hl hv h ho

/-- A global read is a read. -/
theorem openRead_mayRead {π ρ : Place} (hc : ¬ w.cut) (h : Late.OpenRead w π ρ) : Late.MayRead' w π ρ := by
  obtain ⟨Φ, l, fb, D, m, rv, f, us, rfl, hb, hD, hm, hs, hsh, hf, hu, hρ⟩ := h
  exact .step (M := fun _ => none) (.openReads hb hD hm hs hsh hf hu hc) (fun _ _ _ h => by cases h) hρ

theorem mayReadOwn_mayRead {π ρ : Place} (h : Late.MayReadOwn w π ρ) : Late.MayRead' w π ρ := by
  cases h with
  | step h hr hρ => exact .step (aStepOwn_aStep h) hr hρ
  | listOf hb hc => exact .listOf hb hc
  | body hb h₁ hp => exact .body hb h₁ hp
  | element hk ht hn => exact .element hk ht hn
  | pick hx h₁ hp ht hn => exact .pick hx h₁ hp ht hn
  | keyElem hx h₁ hp ht hn => exact .keyElem hx h₁ hp ht hn
  | keyPlace hx h₁ hp ht hj hk hρ hn => exact .keyPlace hx h₁ hp ht hj hk hρ hn
  | supplied hb hD hm hr hsh hf hu hρ => exact .supplied hb hD hm hr hsh hf hu hρ

/-- An abstract step that is not `openReads` is an `AStepOwn`, or it reads what `openReads` reads. -/
theorem aStep_cases {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (h : Late.AStep w M π rs o)
    {ρ : Place} (hρ : ρ ∈ rs) : Late.AStepOwn w M π rs o ∨ (¬ w.cut ∧ Late.OpenRead w π ρ) := by
  cases h with
  | step h he hc hl => exact Or.inl (.step h he hc hl)
  | supplied hb hD hm hs ho => exact Or.inl (.supplied hb hD hm hs ho)
  | openReads hb hD hm hs hsh hf hu hc =>
    exact Or.inr ⟨hc, _, _, _, _, _, _, _, _, rfl, hb, hD, hm, hs, hsh, hf, hu, hρ⟩
  | member hj hD hm h hl => exact Or.inl (.member hj hD hm h hl)
  | head hl hv h => exact Or.inl (.head hl hv h)
  | tail hl hv ht h => exact Or.inl (.tail hl hv ht h)
  | found hl hv ht hf hc h hch => exact Or.inl (.found hl hv ht hf hc h hch)
  | keys hx hl hv h ho => exact Or.inl (.keys hx hl hv h ho)

theorem openRead_openGiven {π ρ : Place} (h : Late.OpenRead w π ρ) : Late.OpenGiven w π := by
  obtain ⟨Φ, l, fb, D, m, rv, f, rs, rfl, hb, hD, hm, hs, -⟩ := h
  exact ⟨Φ, l, fb, D, m, rfl, hb, hD, hm, hs⟩

/-! ## Reads -/

section Reads

variable {sr ur : List Place} {R : Place → ARec} {π : Place} {A : Annotations}

/-- A place that the abstract step of a pick from a list that may be present reads besides the
list: the place of a pending element of the list (`PickRead`; `pick_rules` reads it,
`MayRead'.pick`). -/
def PickElemRead (w : Late.World) (π ρ : Place) : Prop :=
  ¬ w.cut ∧ ∃ l e Ψ, π.expr.picksFrom? = some l ∧ Late.MayBePresent w ⟨π.frame, l⟩ ∧ ρ = ⟨Ψ, e⟩ ∧
    Late.ElemFrom w ⟨π.frame, l⟩ (.pending e Ψ)

/-- A place that the abstract step of `unique` or `index` of a list that may be present reads
besides the list: an element of the list, or a key place of an instance that an element may be
(`KeyRead` but the list; `key_rules` reads it, `MayRead'.keyElem`, `MayRead'.keyPlace`). The list
itself is not one: the abstract step reads it, so it is in `sr`. -/
def KeyElemRead (w : Late.World) (π ρ : Place) : Prop :=
  ¬ w.cut ∧ ∃ l, keyList? π.expr = some l ∧ Late.MayBePresent w ⟨π.frame, l⟩ ∧ KeyRead w ⟨π.frame, l⟩ ρ ∧
    ρ ≠ ⟨π.frame, l⟩

theorem elemReads_own (hU : UsesL w R π) {ρ : Place} (h : ρ ∈ elemReads w R π) : Late.MayReadOwn w π ρ := by
  unfold elemReads at h
  rcases hl : elemList? π with _ | lp
  · rw [hl] at h
    cases h
  · rw [hl] at h
    obtain ⟨k, l, Ψ, op, he, hk, rfl⟩ := elemList?_spec hl
    obtain ⟨Φ, x⟩ := π
    simp only at he hk
    subst he
    have hr := hU.elemList _ hl
    by_cases hc : w.cut
    · simp only [hc, ↓reduceIte, List.not_mem_nil] at h
    · simp only [hc, ↓reduceIte] at h
      exact .element hk (elem_of_mem hr (mem_pendingPlaces.mp h)) hc

theorem top_present {ρ : Place} {a : ARec} (h : Late.ARec.Rep w ρ a) (ht : a.rep.isTop = true) :
    ∃ o, Late.MayOut w ρ o ∧ o.HasPresent := (isTop_iff h).mp ht

theorem pickReads_own (hU : UsesL w R π) {ρ : Place} (h : ρ ∈ pickReads w R π) : Late.MayReadOwn w π ρ := by
  unfold pickReads at h
  rcases hx : π.expr.picksFrom? with _ | l
  · rw [hx] at h
    cases h
  · rw [hx] at h
    have hr := hU.pickList l hx
    by_cases ht : ¬ w.cut ∧ (R ⟨π.frame, l⟩).rep.isTop = true
    · simp only [ht, not_false_eq_true, and_self, ↓reduceIte] at h
      obtain ⟨o, ho, hp⟩ := top_present hr ht.2
      obtain ⟨Φ, x⟩ := π
      exact .pick hx ho hp (elem_of_mem hr (mem_pendingPlaces.mp h)) ht.1
    · simp only [ht, ↓reduceIte, List.not_mem_nil] at h

theorem bodyReads_own (F : FamWorld w A) (hg : Late.GoodP w A π) (hU : UsesL w R π) {ρ : Place}
    (h : ρ ∈ bodyReads R π) : Late.MayReadOwn w π ρ := by
  unfold bodyReads at h
  rcases hb : π.expr.bodyOp? with _ | ⟨l, b⟩
  · rw [hb] at h
    cases h
  · rw [hb] at h
    have hr := hU.bodyList l b hb
    by_cases ht : (R ⟨π.frame, l⟩).rep.isTop = true
    · simp only [ht, ↓reduceIte] at h
      have hm := top_present hr ht
      obtain ⟨Φ, x⟩ := π
      have hgl := (F.ranked.operand (l := l) hg (Or.inl (by simp only at hb; simp [hb]))).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact .listOf hb ((F.fix _ hgl).mpr hm)
      · obtain ⟨o, ho, hp⟩ := hm
        exact .body hb ho hp
    · simp [ht] at h

theorem keyList?_spec {x l : Expr} (h : keyList? x = some l) : x = .unique l ∨ x = .index l := by
  cases x <;> simp [keyList?] at h <;> subst h <;> simp

theorem forcedInsts_force {R : Place → ARec} {t : Thunk}
    (hR : ∀ e Ψ, t = .pending e Ψ → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)) {j : Instance} :
    j ∈ forcedInsts R t ↔ Late.ForceOut w t (.val (.inst j)) := by
  cases t with
  | ready v =>
    constructor
    · intro h
      cases v <;> simp [forcedInsts] at h
      subst h
      exact .ready
    · intro h
      cases h
      simp [forcedInsts]
  | pending e Ψ =>
    simp only [forcedInsts]
    rw [← ((hR e Ψ rfl).insts j)]
    exact ⟨fun h => .pending h, fun h => by cases h with | pending h => exact h⟩

theorem keyReads_own (hU : UsesL w R π) {ρ : Place} (h : ρ ∈ keyReads w R π) :
    Late.MayReadOwn w π ρ := by
  unfold keyReads at h
  rcases hx : keyList? π.expr with _ | l
  · rw [hx] at h
    cases h
  · rw [hx] at h
    by_cases ht : ¬ w.cut ∧ (R ⟨π.frame, l⟩).rep.isTop = true
    · have hr := hU.keyList ht.1 l hx
      simp only [ht, not_false_eq_true, and_self, ↓reduceIte] at h
      have hm := top_present hr ht.2
      obtain ⟨hc, ht⟩ := ht
      obtain ⟨o, ho, hp⟩ := hm
      obtain ⟨t, htm, hρ⟩ := List.mem_flatMap.mp h
      have hte := elem_of_mem hr htm
      obtain ⟨Φ, x⟩ := π
      have hxs := keyList?_spec hx
      simp only [keyReadsOf, List.mem_append, List.mem_flatMap] at hρ
      rcases hρ with hρ | ⟨j, hj, hρ⟩
      · cases t with
        | ready v => simp [pendingPlace] at hρ
        | pending e Ψ =>
          simp only [pendingPlace, Option.toList_some, List.mem_singleton] at hρ
          subst hρ
          exact .keyElem hxs ho hp hte hc
      · have hj' := (forcedInsts_force (fun e Ψ he => hU.keyElems hc l hx ⟨o, ho, hp⟩ e Ψ
          (he ▸ htm))).mp hj
        rcases hk : keyPlaces w.ctx.prog j with _ | ps
        · rw [hk] at hρ
          cases hρ
        · rw [hk] at hρ
          exact .keyPlace hxs ho hp hte hj' hk hρ hc
    · simp only [ht, ↓reduceIte, List.not_mem_nil] at h

/-- **`readsOwn`**: every place of the reads is read by a rule other than `AStep.openReads`. -/
theorem reads_own (F : FamWorld w A) (hg : Late.GoodP w A π) (hU : Uses w R π)
    (hsr : ∀ ρ ∈ sr, ∃ M rs o, Late.AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs)
    (hur : ∀ ρ, ρ ∈ ur ↔ SupRead w π ρ) :
    ∀ ρ ∈ readsOf w sr ur R π, Late.MayReadOwn w π ρ := by
  intro ρ h
  simp only [readsOf, List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · obtain ⟨M, rs, o, hA, hV, hρ⟩ := hsr ρ h
    exact .step hA hV hρ
  · obtain ⟨Φ, l, fb, D, m, rv, f, rs, rfl, hb, hD, hm, hr, hsh, hf, hu, hρ⟩ := (hur ρ).mp h
    exact .supplied hb hD hm hr hsh hf hu hρ
  · exact elemReads_own hU.toUsesL h
  · exact pickReads_own hU.toUsesL h
  · exact bodyReads_own F hg hU.toUsesL h
  · exact keyReads_own hU.toUsesL h

/-- A place `KeyElemRead` is one of `key_rules`. -/
theorem keyElemRead_mem (hU : UsesL w R π) {ρ : Place} (h : KeyElemRead w π ρ) :
    ρ ∈ keyReads w R π := by
  obtain ⟨hc, l, hkl, hm, hk, hne⟩ := h
  obtain ⟨Φ, x⟩ := π
  dsimp only at hkl hm hk hne
  have hr := hU.keyList hc l hkl
  have htop := (isTop_iff hr).mpr hm
  simp only [keyReads, hkl, htop, hc, not_false_eq_true, and_self, ↓reduceIte, List.mem_flatMap]
  rcases hk with h | ⟨e, Ψ', rfl, ht⟩ | ⟨t, j, ps, ht, hj, hk, hρ⟩
  · exact absurd h hne
  · exact ⟨_, pending_mem hr ht, by simp [keyReadsOf, pendingPlace]⟩
  · have hE : ∀ e Ψ t', t' ∈ (R ⟨Φ, l⟩).elems → t' = .pending e Ψ →
        Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) :=
      fun e Ψ t' ht' he => hU.keyElems hc l hkl hm e Ψ (he ▸ ht')
    have hin : ∃ t' ∈ (R ⟨Φ, l⟩).elems, Late.ForceOut w t' (.val (.inst j)) := by
      rcases (hr.elems t).mp ht with h' | ⟨-, σ, -, v, ts, x', -, -, rfl, -⟩
      · exact ⟨t, h', hj⟩
      · cases hj
        rcases hr.readyCovered hc _ ht with h' | h'
        · exact absurd h' (not_rigid_inst' j)
        · exact h'
    obtain ⟨t', ht', hf⟩ := hin
    refine ⟨t', ht', ?_⟩
    simp only [keyReadsOf, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨j, (forcedInsts_force (fun e Ψ he => hE e Ψ t' ht' he)).mpr hf, by simp [hk, hρ]⟩

/-- Every read of a place is a read of the record, or one of the global reads. -/
theorem reads_complete (F : FamWorld w A) (hU : UsesL w R π)
    (hsr : ∀ M rs o ρ, Late.AStepOwn w M π rs o → Valid w M rs → ρ ∈ rs →
      ρ ∈ sr ∨ PickElemRead w π ρ ∨ KeyElemRead w π ρ)
    (hur : ∀ ρ, ρ ∈ ur ↔ SupRead w π ρ) {ρ : Place} (h : Late.MayRead' w π ρ) :
    ρ ∈ readsOf w sr ur R π ∨ (¬ w.cut ∧ Late.OpenRead w π ρ) := by
  simp only [readsOf, List.mem_append]
  cases h with
  | step hA hr hρ =>
    rcases aStep_cases hA hρ with hA | ho
    · rcases hsr _ _ _ _ hA hr hρ with h | ⟨hc, l, e, Ψ', hx, hm, rfl, ht⟩ | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · have hr := hU.pickList l hx
        have htop := (isTop_iff hr).mpr hm
        refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
        simp only [pickReads, hx, htop, hc, not_false_eq_true, and_self, ↓reduceIte]
        exact mem_pendingPlaces.mpr (pending_mem hr ht)
      · exact Or.inl (Or.inr (keyElemRead_mem hU h))
    · exact Or.inr ho
  | @listOf Φ e l b hb hc =>
    have hr := hU.bodyList l b hb
    have ht := (isTop_iff hr).mpr (F.changes _ hc)
    refine Or.inl (Or.inl (Or.inr ?_))
    simp [bodyReads, hb, ht]
  | @body Φ e l b o₁ hb h₁ hp =>
    have hr := hU.bodyList l b hb
    have ht := (isTop_iff hr).mpr ⟨o₁, h₁, hp⟩
    refine Or.inl (Or.inl (Or.inr ?_))
    simp [bodyReads, hb, ht, bodyPlace]
  | @element Φ k l Ψ op e Ψ' hk ht hc =>
    have hl : elemList? ⟨Φ, .binder k⟩ = some ⟨Ψ, l⟩ := by simp [elemList?, hk]
    have hr := hU.elemList _ hl
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))
    simp only [elemReads, hl, hc, ↓reduceIte]
    exact mem_pendingPlaces.mpr (pending_mem hr ht)
  | @pick Φ x l e Ψ' o₁ hx h₁ hp ht hc =>
    have hr := hU.pickList l hx
    have htop := (isTop_iff hr).mpr ⟨o₁, h₁, hp⟩
    refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
    simp only [pickReads, hx, htop, hc, not_false_eq_true, and_self, ↓reduceIte]
    exact mem_pendingPlaces.mpr (pending_mem hr ht)
  | @keyElem Φ x l e Ψ' o₁ hx h₁ hp ht hc =>
    have hk : keyList? x = some l := by rcases hx with rfl | rfl <;> rfl
    have hr := hU.keyList hc l hk
    have htop := (isTop_iff hr).mpr ⟨o₁, h₁, hp⟩
    refine Or.inl (Or.inr ?_)
    simp only [keyReads, hk, htop, hc, not_false_eq_true, and_self, ↓reduceIte, List.mem_flatMap]
    exact ⟨_, pending_mem hr ht, by simp [keyReadsOf, pendingPlace]⟩
  | @keyPlace Φ x l o₁ t j ps ρ hx h₁ hp ht hj hk hρ hc =>
    have hkl : keyList? x = some l := by rcases hx with rfl | rfl <;> rfl
    have hr := hU.keyList hc l hkl
    have hm : Late.MayBePresent w ⟨Φ, l⟩ := ⟨o₁, h₁, hp⟩
    have htop := (isTop_iff hr).mpr hm
    refine Or.inl (Or.inr ?_)
    simp only [keyReads, hkl, htop, hc, not_false_eq_true, and_self, ↓reduceIte, List.mem_flatMap]
    have hE : ∀ e Ψ t', t' ∈ (R ⟨Φ, l⟩).elems → t' = .pending e Ψ → Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩) :=
      fun e Ψ t' ht' he => hU.keyElems hc l hkl hm e Ψ (he ▸ ht')
    have hin : ∃ t' ∈ (R ⟨Φ, l⟩).elems, Late.ForceOut w t' (.val (.inst j)) := by
      rcases (hr.elems t).mp ht with h' | ⟨-, σ, -, v, ts, x', -, -, rfl, -⟩
      · exact ⟨t, h', hj⟩
      · cases hj
        rcases hr.readyCovered hc _ ht with h' | h'
        · exact absurd h' (not_rigid_inst' j)
        · exact h'
    obtain ⟨t', ht', hf⟩ := hin
    refine ⟨t', ht', ?_⟩
    simp only [keyReadsOf, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨j, (forcedInsts_force (fun e Ψ he => hE e Ψ t' ht' he)).mpr hf, by simp [hk, hρ]⟩
  | supplied hb hD hm hr hsh hf hu hρ =>
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ((hur _).mpr
      ⟨_, _, _, _, _, _, _, _, rfl, hb, hD, hm, hr, hsh, hf, hu, hρ⟩))))))

/-- **`reads`**: the reads of a place are the reads of the record and, when it has them, its global
reads. -/
theorem reads_iff (F : FamWorld w A) (hg : Late.GoodP w A π) (hU : Uses w R π)
    (hsr : ∀ ρ ∈ sr, ∃ M rs o, Late.AStepOwn w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs)
    (hsr' : ∀ M rs o ρ, Late.AStepOwn w M π rs o → Valid w M rs → ρ ∈ rs →
      ρ ∈ sr ∨ PickElemRead w π ρ ∨ KeyElemRead w π ρ)
    (hur : ∀ ρ, ρ ∈ ur ↔ SupRead w π ρ) (ρ : Place) :
    Late.MayRead' w π ρ ↔ ρ ∈ readsOf w sr ur R π ∨
      (¬ w.cut ∧ decide (Late.OpenGiven w π) = true ∧ Late.OpenRead w π ρ) := by
  constructor
  · intro h
    rcases reads_complete F hU.toUsesL hsr' hur h with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, decide_eq_true (openRead_openGiven h'.2), h'.2⟩
  · rintro (h | ⟨hc, -, h⟩)
    · exact mayReadOwn_mayRead (reads_own F hg hU hsr hur ρ h)
    · exact openRead_mayRead hc h

end Reads

end Record

end Lemma.Ir
