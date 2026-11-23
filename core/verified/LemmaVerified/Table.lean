import LemmaVerified.Analyses
import LemmaVerified.Slots

/-! The table of frames and entries (`core/src/tables.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables Rules

/-! ## Entries -/

/-- Analyses that agree with the entries. -/
def Agree (entries : List Entry) (α : Analyses) : Prop :=
  ∀ e ∈ entries, α e.place = reading e.analysis

/-- The reads are these places, with this demand. -/
def Reads (entries : List Entry) (reads : List Read) (places : List (Place × Bool)) : Prop :=
  readPlaces entries reads = places.map (fun r => (some r.1, r.2))

theorem Agree.extend {es : List Entry} {e : Entry} {α : Analyses} (h : Agree (es ++ [e]) α) :
    Agree es α := fun x hx => h x (List.mem_append_left _ hx)

theorem readPlaces_extend {es : List Entry} (e : Entry) {rs : List Read}
    (h : ∀ r ∈ rs, r.entry.val < es.length) :
    readPlaces (es ++ [e]) rs = readPlaces es rs := by
  apply List.map_congr_left
  intro r hr
  rw [List.getElem?_append_left (h r hr)]

theorem Reads.scope {es : List Entry} {rs : List Read} {ps : List (Place × Bool)}
    (h : Reads es rs ps) : ∀ r ∈ rs, r.entry.val < es.length := by
  intro r hr
  have hm : ((es[r.entry.val]?).map (·.place), r.demanded) ∈ readPlaces es rs :=
    List.mem_map_of_mem hr
  rw [h, List.mem_map] at hm
  obtain ⟨x, -, hx⟩ := hm
  by_contra hn
  rw [List.getElem?_eq_none (by omega)] at hx
  simp at hx

theorem Reads.extend {es : List Entry} (e : Entry) {rs : List Read} {ps : List (Place × Bool)}
    (h : Reads es rs ps) : Reads (es ++ [e]) rs ps := by
  unfold Reads
  rw [readPlaces_extend e h.scope]
  exact h

theorem Reads.nil (es : List Entry) : Reads es [] [] := rfl

theorem Reads.push {es : List Entry} {rs : List Read} {ps : List (Place × Bool)}
    (h : Reads es rs ps) {u : Usize} {e : Entry} (he : es[u.val]? = some e) (b : Bool) :
    Reads es (rs ++ [⟨u, b⟩]) (ps ++ [(e.place, b)]) := by
  unfold Reads readPlaces at *
  rw [List.map_append, List.map_append, h]
  simp [he]

theorem Reads.append {es : List Entry} {rs rs' : List Read} {ps ps' : List (Place × Bool)}
    (h : Reads es rs ps) (h' : Reads es rs' ps') : Reads es (rs ++ rs') (ps ++ ps') := by
  unfold Reads readPlaces at *
  rw [List.map_append, List.map_append, h, h']

/-- The analysis of an entry is what any agreeing analyses give its place. -/
theorem Agree.at {es : List Entry} {α : Analyses} (h : Agree es α) {i : Nat} {e : Entry}
    (he : es[i]? = some e) : α e.place = readingAt es i := by
  rw [h e (List.mem_of_getElem? he), readingAt, he]

/-! ## Values (7.13) -/

/-- A value of a type. Its numbers are within the limit. -/
inductive ValueIs (p : Program) (frames : List Frame) : Value → Ty → Prop
  | boolean {b T} : kindOfType T = some .Boolean → ValueIs p frames (.Boolean b) T
  | number {r T} : kindOfType T = some .Number → Exact r → ValueIs p frames (.Number r) T
  | ratio {r T} : kindOfType T = some .Ratio → Exact r → ValueIs p frames (.Ratio r) T
  | instance' {i T ds frame d} : T.lists.val = 0 → T.base = .Instance ds →
      frames[i.val]? = some frame → scopeAt p frame = some (.Definition d) → d ∈ ds.val →
      ValueIs p frames (.Instance i) T

/-- An outcome of a type: a value of the type, or any veto. -/
def OutcomeIs (p : Program) (frames : List Frame) (o : Outcome) (T : Ty) : Prop :=
  ∀ v, o = .Value v → ValueIs p frames v T

/-- The outcome has the type of the term. -/
def WellTyped (p : Program) (frames : List Frame) (e : Usize) (o : Outcome) : Prop :=
  ∀ node, p.terms.val[e.val]? = some node → OutcomeIs p frames o node.ty

theorem baseKind_fits {a b : Base} (h : BaseFits a b) : baseKind a = baseKind b := by
  cases h <;> rfl

theorem kindOfType_subtype {T T' : Ty} (h : Subtype T T') : kindOfType T = kindOfType T' := by
  unfold kindOfType
  rw [h.1, baseKind_fits h.2]

theorem ValueIs.subtype {p : Program} {frames : List Frame} {v : Value} {T T' : Ty}
    (h : ValueIs p frames v T) (hs : Subtype T T') : ValueIs p frames v T' := by
  cases h with
  | boolean hk => exact .boolean (kindOfType_subtype hs ▸ hk)
  | number hk hr => exact .number (kindOfType_subtype hs ▸ hk) hr
  | ratio hk hr => exact .ratio (kindOfType_subtype hs ▸ hk) hr
  | instance' hl hb hf hsc hd =>
    obtain ⟨h1, h2⟩ := hs
    rw [hb] at h2
    generalize hb' : T'.base = b' at h2
    cases h2 with
    | instance' hsub => exact .instance' (h1 ▸ hl) hb' hf hsc (hsub _ hd)

theorem ValueIs.extend {p : Program} {frames : List Frame} {v : Value} {T : Ty}
    (more : List Frame) (h : ValueIs p frames v T) : ValueIs p (frames ++ more) v T := by
  cases h with
  | boolean hk => exact .boolean hk
  | number hk hr => exact .number hk hr
  | ratio hk hr => exact .ratio hk hr
  | instance' hl hb hf hsc hd =>
    refine .instance' hl hb ?_ hsc hd
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

theorem OutcomeIs.subtype {p : Program} {frames : List Frame} {o : Outcome} {T T' : Ty}
    (h : OutcomeIs p frames o T) (hs : Subtype T T') : OutcomeIs p frames o T' :=
  fun v hv => (h v hv).subtype hs

theorem OutcomeIs.extend {p : Program} {frames : List Frame} {o : Outcome} {T : Ty}
    (more : List Frame) (h : OutcomeIs p frames o T) : OutcomeIs p (frames ++ more) o T :=
  fun v hv => (h v hv).extend more

theorem OutcomeIs.veto {p : Program} {frames : List Frame} {r : Reason} {T : Ty} :
    OutcomeIs p frames (.Veto r) T := fun v hv => by simp at hv

/-! ## Frames -/

/-- The owners of the parts of a request (7.2). -/
structure OwnersOk (p : Program) (request : Request) (owners : List intake.Owner) : Prop where
  length : owners.length = request.parts.val.length
  root : owners[0]? = some ⟨none, none⟩
  instance' : owners[1]? = some ⟨some p.root, none⟩
  fits : ∀ (n : Nat) part owner, request.parts.val[n]? = some part → owners[n]? = some owner →
    PartFits p owner part
  child : ∀ (n k : Nat) (c : Usize) owner, childOf request n k = some c →
    owners[n]? = some owner → ∃ e d, (ownApplications p owner)[k]? = some e ∧
      appliedBy p e = some d ∧ owners[c.val]? = some ⟨some d, some e⟩

/-- The application that makes the instance of a frame. -/
def originTerm : Origin → Option Usize
  | .Application place => some place.term
  | _ => none

/-- What every frame satisfies. -/
structure FrameOk (p : Program) (request : Request) (owners : List intake.Owner)
    (frames : List Frame) (i : Nat) (frame : Frame) (scope : Scope) : Prop where
  atScope : scopeAt p frame = some scope
  /-- The instance frame of its instance. -/
  instance' : ∀ d, definitionOf scope = some d → ∃ inst definition,
    frames[frame.instance.val]? = some inst ∧ inst.instance = frame.instance ∧
    p.definitions.val[d.val]? = some definition ∧ inst.scope = definition.scope ∧
    inst.part = frame.part
  own : ∀ d, scope = .Definition d → frame.instance.val = i
  count : frame.implicits.val.length = p.implicits.val.length
  implicits : ∀ (g : Nat) pl, frame.implicits.val[g]? = some (.Place pl) → ∃ implicit,
    p.implicits.val[g]? = some implicit ∧ Valid p frames pl ∧
    HasType p pl.term implicit.declared ∧ HasRankBelow p pl.term implicit.rank
  part : ∀ n, frame.part = some n → ∃ part owner, request.parts.val[n.val]? = some part ∧
    owners[n.val]? = some owner ∧ owner.definition = definitionOf scope ∧
    ∀ d, scope = .Definition d → owner.application = originTerm frame.origin
  origin : ∀ place, frame.origin = .Application place → ∃ node application,
    p.terms.val[place.term.val]? = some node ∧ node.term = .Apply application ∧
    Valid p frames place ∧ ∀ d, scope = .Definition d → application.definition = d
  binder : ∀ d x, scope = .Predicate d x → ∃ w definition parameter,
    frame.binder = some w ∧ p.definitions.val[d.val]? = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧ ValueIs p frames w parameter.declared

/-- The invariant of the frames. -/
structure FramesOk (p : Program) (request : Request) (owners : List intake.Owner)
    (frames : List Frame) : Prop where
  root : IsRoot p frames
  each : ∀ (i : Nat) frame, frames[i]? = some frame →
    ∃ scope, FrameOk p request owners frames i frame scope
  tree : FrameTree p frames

/-! ## The table -/

/-- What an entry is under any analyses that agree with the entries. -/
def Ruled (p : Program) (request : Request) (frames : List Frame) (entries : List Entry)
    (place : Place) (a : Reading) (reads : List Read) (term : Term) : Prop :=
  ∃ places, Reads entries reads places ∧
    ∀ α, Agree entries α → Rule p request frames α place a places term

/-- The invariant of the table. `pending` are the places without an entry for which frames are
made: of the parameters whose predicates are being read, and of an application. -/
structure TableOk (p : Program) (layout : Layout) (request : Request)
    (owners : List intake.Owner) (pending : List Place) (frames : List Frame)
    (entries : List Entry) (slots : List (Option Usize)) : Prop where
  made : FramesOk p request owners frames
  bases : BasesOk p frames
  count : frames.length ≤ 3 + 2 * (entries.length + pending.length)
  length : slots.length = (frames.map fun frame => sizeOf p frame.scope.val).sum
  valid : ∀ e ∈ entries, Valid p frames e.place
  slot : ∀ (i : Nat) (e : Entry), entries[i]? = some e →
    ∃ u : Usize, u.val = i ∧ slots[slotOf layout frames e.place]? = some (some u)
  entry : ∀ (n : Nat) (u : Usize), slots[n]? = some (some u) →
    ∃ e, entries[u.val]? = some e ∧ slotOf layout frames e.place = n
  wf : ∀ e ∈ entries, Wf (placesOf p frames) e.analysis
  typed : ∀ e ∈ entries, WellTyped p frames e.place.term e.analysis.outcome
  before : ∀ (i : Nat) (e : Entry), entries[i]? = some e → ∀ r ∈ e.reads.val, r.entry.val < i
  ruled : ∀ e ∈ entries, ∃ node, p.terms.val[e.place.term.val]? = some node ∧
    Ruled p request frames entries e.place (reading e.analysis) e.reads.val node.term
  instances : ∀ (i : Nat) frame place, frames[i]? = some frame →
    frame.origin = .Application place → (∃ e ∈ entries, e.place = place) ∨ place ∈ pending
  predicates : ∀ (i : Nat) frame place, frames[i]? = some frame →
    frame.origin = .Predicate place → (∃ e ∈ entries, e.place = place) ∨ place ∈ pending

/-- What is known of the program, the plan and the request. -/
structure Setting (plan : Plan) (request : Request) (owners : List intake.Owner) : Prop where
  size : Sized plan.program
  premises : ∀ site, failing plan.program site = none
  layout : IsLayout plan.program plan.layout
  bound : IsBound plan.program plan.bound.val
  small : plan.bound.val ≤ 1073741823
  owners : OwnersOk plan.program request owners

abbrev TableIs (plan : Plan) (request : Request) (owners : List intake.Owner)
    (pending : List Place) (t : tables.Table) : Prop :=
  TableOk plan.program plan.layout request owners pending t.frames.val t.entries.val t.slots.val

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table}

theorem TableOk.unique (h : TableIs plan request owners pending t)
    {i j : Nat} {e e' : Entry}
    (hi : t.entries.val[i]? = some e) (hj : t.entries.val[j]? = some e')
    (hp : e.place = e'.place) : i = j := by
  obtain ⟨u, rfl, hu⟩ := h.slot i e hi
  obtain ⟨v, rfl, hv⟩ := h.slot j e' hj
  rw [hp, hv] at hu
  simp at hu
  rw [hu]

/-- The slots of all frames are within the bound. -/
theorem TableOk.room (hs : Setting plan request owners)
    (h : TableIs plan request owners pending t) : t.slots.val.length ≤ plan.bound.val := by
  rw [h.length]
  exact places_bound hs.premises h.made.tree hs.bound

theorem TableOk.card (h : TableIs plan request owners pending t) :
    (placesOf plan.program t.frames.val).card ≤ Usize.max := by
  refine le_trans (placesOf_card _ _) ?_
  rw [← h.length]
  exact t.slots.property

theorem TableOk.agree (h : TableIs plan request owners pending t) :
    Agree t.entries.val (analysisAt t.entries.val) := by
  intro e he
  unfold analysisAt
  cases hf : t.entries.val.find? (fun x => x.place = e.place) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf e he)
  | some e' =>
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
    have := TableOk.unique h (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hp.symm
    subst this
    rfl

@[step]
theorem slot_spec (hs : Setting plan request owners) (h : TableIs plan request owners pending t)
    {pl : Place} (hv : Valid plan.program t.frames.val pl) :
    tables.slot plan.layout t pl ⦃ r => r.val = slotOf plan.layout t.frames.val pl ∧
      r.val < t.slots.val.length ⦄ := by
  unfold tables.slot
  obtain ⟨f, k, hf, hk, hsl, hlt⟩ := slot_bounds hs.layout hv
  have hb := slot_lt hs.layout h.bases hv
  rw [← h.length] at hb
  have hcap := t.slots.property
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨hkl, hke⟩ := List.getElem?_eq_some_iff.mp hk
  step as ⟨f', hf'⟩
  step as ⟨k', hk'⟩
  rw [hfe] at hf'
  rw [hke] at hk'
  subst hf' hk'
  step as ⟨r, hr⟩
  exact ⟨by rw [hr, hsl], by rw [hr, ← hsl]; exact hb⟩

/-- What `find` gives. -/
theorem find_spec (hs : Setting plan request owners) (h : TableIs plan request owners pending t)
    {pl : Place} (hv : Valid plan.program t.frames.val pl) :
    tables.find plan.layout t pl ⦃ r =>
      match r with
      | none => t.slots.val[slotOf plan.layout t.frames.val pl]? = some none
      | some u => ∃ e, t.entries.val[u.val]? = some e ∧ e.place = pl ⦄ := by
  unfold tables.find
  have hsp := slot_spec hs h hv
  step with hsp as ⟨s, hse, hlt⟩
  step as ⟨o, ho⟩
  have ho' : t.slots.val[slotOf plan.layout t.frames.val pl]? = some o := by
    rw [← hse, List.getElem?_eq_getElem hlt, ho]
  cases o with
  | none => simpa using ho'
  | some u =>
    simp only
    obtain ⟨e, he, hn⟩ := h.entry _ _ ho'
    refine ⟨e, he, ?_⟩
    exact slot_inj hs.layout h.bases (h.valid e (List.mem_of_getElem? he)) hv hn

@[step]
theorem with_read_spec (rs : alloc.vec.Vec Read) (u : Usize) (b : Bool)
    (h : rs.length < Usize.max) :
    tables.with_read rs u b ⦃ r => r.val = rs.val ++ [⟨u, b⟩] ⦄ := by
  unfold tables.with_read
  step*

/-- Reading the analysis of an entry. -/
theorem entry_index {u : Usize} {e : Entry} (h : t.entries.val[u.val]? = some e) :
    ∃ hl : u.val < t.entries.val.length, t.entries.val[u.val] = e := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨hl, he⟩

theorem index_entry {u : Usize} {e : Entry} (h : t.entries.val[u.val]? = some e) :
    alloc.vec.Vec.index_usize t.entries u ⦃ r => r = e ⦄ := by
  obtain ⟨hl, he⟩ := entry_index h
  step as ⟨r, hr⟩
  rw [hr, he]

end Lemma.Proofs
