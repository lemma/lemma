import Specification.Types

/-! Typing of values as far as it is trusted, in which the proofs about the types work.

`CORE.md` 7.13 says of an owner that it has the outcomes that its path has in a frame. The typing here
says the outcomes of a path only where the path is trusted: its root is no variable, or a variable
below a bound that goes with the frame. A frame with a variable more has no greater bound than the
number of variables that the frame had.

`strict` typing is what the typing of `Specification` gives, and every path is trusted in it, until
a frame is extended. `scoped` typing is that of frames in whose scopes the types of the variables are
well formed: every path stays trusted, and it gives the typing of `Specification`. `tidy` typing is
`scoped` typing in which no ready thunk holds an index: the sites that an evaluation reaches have
it, so that every index there is the value of a term. -/

namespace Lemma.Meaning

namespace MeaningTypes

variable {P : Program} {S : Signature} {σ : Request}

/-! ## Scopes in which the types of the variables are well formed -/

/-- The type of every variable of the scope is well formed in it, so that its paths are of variables
that are bound. -/
def BindersFormed (P : Program) (S : Signature) (Γ : Scope) : Prop :=
  ∀ (k : Nat) T, Γ.binders[k]? = some T → WellFormed P S Γ T

/-- A well-formed type stays one in a scope of the same definition that has the roots of the
other. -/
theorem base_in_mono {Γ Γ' : Scope} {E : Base} (hd : Γ'.definition = Γ.definition)
    (hroot : ∀ r, RootIn P Γ r → RootIn P Γ' r) (h : BaseIn P S Γ E) : BaseIn P S Γ' E := by
  have ho : ∀ G units o, OriginIn P Γ G units o → OriginIn P Γ' G units o := by
    intro G units o h
    cases o with
    | none => trivial
    | several => trivial
    | one π ds => exact ⟨hroot _ h.1, h.2⟩
  have hm : ∀ m, MeasureIn P Γ m → MeasureIn P Γ' m := fun m h =>
    ⟨h.some, h.units, h.static, h.reached, fun G => ho _ _ _ (h.origins G)⟩
  cases E with
  | boolean => trivial
  | scalar => trivial
  | measure m => exact hm m h
  | range R =>
    cases R with
    | scalar => exact h
    | measure m => exact hm m h
  | inst => exact h
  | row => exact hd.trans h
  | index => exact h
  | intermediate d O =>
    have h : IntermediateIn P S Γ d O := h
    exact ⟨h.nonempty, h.base, h.exponents, h.dynamic, fun G => ho _ _ _ (h.origins G)⟩

theorem base_in_bind {Γ : Scope} {E E' : Base} {R : Option Reader} (h : BaseIn P S Γ E') :
    BaseIn P S { Γ.bind E with reader := R } E' := by
  refine base_in_mono (Γ := Γ) rfl (fun r hr => ?_) h
  cases r with
  | self => exact hr
  | parameter => exact hr
  | result => exact hr
  | binder k =>
    simp only [RootIn, Scope.bind, List.length_append] at hr ⊢
    omega

theorem formed_in_bind {Γ : Scope} {E : Base} {T : Ty} (h : WellFormed P S Γ T) :
    WellFormed P S (Γ.bind E) T := by
  cases T with
  | item => exact base_in_bind (R := (Γ.bind E).reader) h
  | list => exact ⟨base_in_bind (R := (Γ.bind E).reader) h.1, h.2⟩

theorem formed_bind {Γ : Scope} {E : Base} (h : BindersFormed P S Γ) (hw : BaseIn P S Γ E) :
    BindersFormed P S (Γ.bind E) := by
  intro k T hT
  simp only [Scope.bind] at hT
  rcases Nat.lt_or_ge k Γ.binders.length with hk | hk
  · rw [List.getElem?_append_left hk] at hT
    exact formed_in_bind (h k T hT)
  · rw [List.getElem?_append_right hk] at hT
    rw [List.mem_singleton.mp (List.mem_of_getElem? hT)]
    exact base_in_bind (R := (Γ.bind E).reader) hw

/-- A reader of a scope changes nothing of what is well formed in it. -/
theorem formed_reader {Γ : Scope} {R : Option Reader} {T : Ty} (h : WellFormed P S Γ T) :
    WellFormed P S { Γ with reader := R } T := by
  have same : ∀ E, BaseIn P S Γ E → BaseIn P S { Γ with reader := R } E := fun E h =>
    base_in_mono (Γ := Γ) rfl (fun r hr => by cases r <;> exact hr) h
  cases T with
  | item => exact same _ h
  | list => exact ⟨same _ h.1, h.2⟩

/-! ## Trusted typing -/

/-- Which typing is meant. -/
inductive Mode where
  /-- Of an instance it is known that it is well typed, and of a frame that is not of a body that
  it is. -/
  | strict
  /-- Every path is trusted, and the type of every variable is well formed in its scope. -/
  | scoped
  /-- As `scoped`, and no ready thunk holds an index. -/
  | tidy
deriving DecidableEq

/-- A path of this root is trusted below the bound. -/
def Trusts (τ : ℕ∞) (r : Root) : Prop := ∀ k, r = .binder k → (k : ℕ∞) < τ

/-- The bound of a frame with a variable more, from that of a frame with `n` variables. -/
noncomputable def deeper (μ : Mode) (τ : ℕ∞) (n : Nat) : ℕ∞ :=
  match μ with
  | .strict => min τ n
  | .scoped => ⊤
  | .tidy => ⊤

theorem trusts_top (r : Root) : Trusts ⊤ r := fun k _ => ENat.natCast_lt_top k

variable (P S σ)

/-- The owner for a family of a value of an origin, in a frame: where the path is trusted, one that
has the outcomes that the path has there. -/
def OwnedT (τ : ℕ∞) (Φ : Frame) : Origin → Option Thunk → Prop
  | .none, w => w = none
  | .one π _, w => ∃ ℓ, w = some ℓ ∧
      (Trusts τ π.root → ∀ o, Forces P σ ℓ o ↔ Evaluates P σ Φ π.term o)
  | .several, _ => True

/-- An origin in a frame is transported to one in another: where the path there is trusted, so is
the path here, and it has the outcomes of that one. -/
inductive OriginMovesT (τ' τ : ℕ∞) (Φ' Φ : Frame) : Origin → Origin → Prop
  | none : OriginMovesT τ' τ Φ' Φ .none .none
  | one {π' π ds' ds} : ds' ⊆ ds →
      (Trusts τ π.root → Trusts τ' π'.root ∧
        ∀ o, Evaluates P σ Φ' π'.term o ↔ Evaluates P σ Φ π.term o) →
      OriginMovesT τ' τ Φ' Φ (.one π' ds') (.one π ds)
  | several {o} : OriginMovesT τ' τ Φ' Φ o .several

structure MeasureMovesT (τ' τ : ℕ∞) (Φ' Φ : Frame) (a b : MeasureType) : Prop where
  family : a.family = b.family
  units : b.units ⊆ a.units
  origins : ∀ G, OriginMovesT P σ τ' τ Φ' Φ (a.origins G) (b.origins G)

inductive BaseMovesT (τ' τ : ℕ∞) (Φ' Φ : Frame) : Base → Base → Prop
  | boolean : BaseMovesT τ' τ Φ' Φ .boolean .boolean
  | scalar {k} : BaseMovesT τ' τ Φ' Φ (.scalar k) (.scalar k)
  | measure {a b} : MeasureMovesT P σ τ' τ Φ' Φ a b →
      BaseMovesT τ' τ Φ' Φ (.measure a) (.measure b)
  | rangeScalar {k} : BaseMovesT τ' τ Φ' Φ (.range (.scalar k)) (.range (.scalar k))
  | rangeMeasure {a b} : MeasureMovesT P σ τ' τ Φ' Φ a b →
      BaseMovesT τ' τ Φ' Φ (.range (.measure a)) (.range (.measure b))
  | inst {ds ds'} : ds ⊆ ds' → BaseMovesT τ' τ Φ' Φ (.inst ds) (.inst ds')
  | row {d} : Φ'.inst = Φ.inst → BaseMovesT τ' τ Φ' Φ (.row d) (.row d)
  | index {ds ds' parts n} : ds ⊆ ds' →
      BaseMovesT τ' τ Φ' Φ (.index ds parts n) (.index ds' parts n)
  | intermediate {d O' O} : (∀ G, OriginMovesT P σ τ' τ Φ' Φ (O' G) (O G)) →
      BaseMovesT τ' τ Φ' Φ (.intermediate d O') (.intermediate d O)

inductive MovesT (τ' τ : ℕ∞) (Φ' Φ : Frame) : Ty → Ty → Prop
  | item {E E'} : BaseMovesT P σ τ' τ Φ' Φ E E' → MovesT τ' τ Φ' Φ (.item E) (.item E')
  | list {E E' n} : BaseMovesT P σ τ' τ Φ' Φ E E' → MovesT τ' τ Φ' Φ (.list E n) (.list E' n)

variable (μ : Mode)

mutual

/-- Value typing (7.13) at a frame with a bound, for a type that is not of lists. -/
inductive ItemT : ℕ∞ → Frame → Value → Base → Prop
  | boolean {τ Φ b} : ItemT τ Φ (.boolean b) .boolean
  | number {τ Φ q} : ItemT τ Φ (.number q) .number
  | ratio {τ Φ q} : ItemT τ Φ (.ratio q) (.scalar .ratio)
  | text {τ Φ s} : ItemT τ Φ (.text s) (.scalar .text)
  | date {τ Φ d} : ItemT τ Φ (.date d) .date
  | time {τ Φ t} : ItemT τ Φ (.time t) (.scalar .time)
  | measure {τ Φ q m W} (ds : Nat → Finset Nat) : (W.map (·.1)).Pairwise (· < ·) →
      (∀ x ∈ W, x.1 ∈ P.reach m.family) →
      (∀ x ∈ W, ThunkT τ Φ x.2 (.item (.inst (ds x.1)))) →
      (∀ x ∈ W, ∀ f ∈ ds x.1, Declares P x.1 (P.dyn m.family m.units x.1) f) →
      (∀ x ∈ W, ∀ π among, m.origins x.1 = .one π among → ds x.1 ⊆ among) →
      (∀ G, OwnedT P σ τ Φ (m.origins G) (ownerOf W G)) →
      ItemT τ Φ (.measure q (.family m.family) W) (.measure m)
  | intermediate {τ Φ q d O W} (ds : Nat → Finset Nat) : (W.map (·.1)).Pairwise (· < ·) →
      (∀ x ∈ W, ThunkT τ Φ x.2 (.item (.inst (ds x.1)))) →
      (∀ x ∈ W, ∀ f ∈ ds x.1, IsOwner P x.1 f) →
      (∀ x ∈ W, ∀ π among, O x.1 = .one π among → ds x.1 ⊆ among) →
      (∀ G, OwnedT P σ τ Φ (O G) (ownerOf W G)) →
      ItemT τ Φ (.measure q (.dimension d) W) (.intermediate d O)
  | range {τ Φ a b R} : ItemT τ Φ a (EndType.base R) → ItemT τ Φ b (EndType.base R) →
      ItemT τ Φ (.range a b) (.range R)
  | instance {τ Φ i ds} : InstT i → i.definition ∈ ds → ItemT τ Φ (.instance i) (.inst ds)
  | row {τ Φ i l j d} : Φ.inst = some i → InstT (.row i l j d) →
      ItemT τ Φ (.instance (.row i l j d)) (.row d)
  | index {τ Φ es ds parts n} : es.length ≤ n → Sortable es → Distinct es →
      (∀ e ∈ es, InstT e.1) → (∀ e ∈ es, e.1.definition ∈ ds) →
      (∀ e ∈ es, List.Forall₂ PartIs e.2 parts) → ItemT τ Φ (.index es) (.index ds parts n)

inductive ValueT : ℕ∞ → Frame → Value → Ty → Prop
  | item {τ Φ v E} : ItemT τ Φ v E → ValueT τ Φ v (.item E)
  | list {τ Φ ls E n} : ls.length ≤ n → (∀ ℓ ∈ ls, ThunkT τ Φ ℓ (.item E)) →
      ValueT τ Φ (.list ls) (.list E n)

inductive ThunkT : ℕ∞ → Frame → Thunk → Ty → Prop
  | ready {τ Φ v T} : (μ = .tidy → ∀ es, v ≠ .index es) → ValueT τ Φ v T →
      ThunkT τ Φ (.ready v) T
  | term {τ τ' Φ Φ' Γ t T T'} : FrameT τ' Φ' Γ → HasType P S Γ t T' → Native P Γ.definition t →
      MovesT P σ τ' τ Φ' Φ T' T → ThunkT τ Φ (.term Φ' t) T
  | veto {τ τ' Φ Φ' Γ message T} : FrameT τ' Φ' Γ → ThunkT τ Φ (.term Φ' (.veto message)) T

/-- In `strict` typing a well typed instance, and in any other one that is made in a frame of that
typing. -/
inductive InstT : Instance → Prop
  | spec {i} : μ = .strict → InstanceTyped P S σ i → InstT i
  | root : μ ≠ .strict → InstT (.root P.root)
  | applied {τ Φ Γ f n arguments providers} : μ ≠ .strict → FrameT τ Φ Γ →
      HasType P S Γ (.apply f n arguments providers) (.item (.inst {f})) →
      Native P Γ.definition (.apply f n arguments providers) →
      InstT (.applied Φ f n arguments providers)
  | row {i D x p d} (j : Nat) : μ ≠ .strict → InstT i → P.definitionOf i = some D →
      D.parameters[x]? = some p → i.argument x = none → RowsOf (S.parameter i.definition x) d →
      InstT (.row i p.label j d)

inductive FrameT : ℕ∞ → Frame → Scope → Prop
  | root {τ} : FrameT τ .root .root
  | mk {τ i ρ Γ} : InstT i → Γ.definition = some i.definition → ρ.length = Γ.binders.length →
      (∀ (k : Nat) ℓ T, ρ[k]? = some ℓ → Γ.binders[k]? = some T → ThunkT τ (.mk i ρ) ℓ T) →
      (μ = .strict → Γ.body = false → FrameTyped P S σ (.mk i ρ) Γ) →
      (μ ≠ .strict → τ = ⊤ ∧ BindersFormed P S Γ) →
      FrameT τ (.mk i ρ) Γ
  | provider {τ i ρ Γ} : InstT i → Γ.definition = some i.definition →
      ρ.length = Γ.binders.length →
      (∀ (k : Nat) ℓ T, ρ[k]? = some ℓ → Γ.binders[k]? = some T →
        ThunkT τ (.provider i ρ) ℓ T) →
      (μ = .strict → Γ.body = false → FrameTyped P S σ (.provider i ρ) Γ) →
      (μ ≠ .strict → τ = ⊤ ∧ BindersFormed P S Γ) →
      FrameT τ (.provider i ρ) Γ

end

/-- An outcome of a type: a value of the type, any veto, or waiting for any keys. -/
def OutcomeT (τ : ℕ∞) (Φ : Frame) (o : Outcome) (T : Ty) : Prop :=
  ∀ v, o = .value v → ValueT P S σ μ τ Φ v T

/-- A term of the program, typed in a typed frame. -/
structure TermT (τ : ℕ∞) (Φ : Frame) (Γ : Scope) (t : Term) (T : Ty) : Prop where
  frame : FrameT P S σ μ τ Φ Γ
  typed : HasType P S Γ t T
  native : Native P Γ.definition t

/-- A site is typed. -/
inductive SiteT : Site → Prop
  | term {τ Φ Γ t T} : TermT P S σ μ τ Φ Γ t T → SiteT (.term Φ t)
  | parameter {i D x} : InstT P S σ μ i → P.definitionOf i = some D →
      x < D.parameters.length → SiteT (.parameter i x)
  | given {i D x} : InstT P S σ μ i → P.definitionOf i = some D →
      x < D.parameters.length → i.argument x = none → SiteT (.given i x)

variable {P S σ μ}

/-! ## From the typing of `Specification` -/

theorem owned_strict {Φ : Frame} {o : Origin} {w : Option Thunk} (h : OwnedBy P σ Φ o w) :
    OwnedT P σ ⊤ Φ o w := by
  cases o with
  | none => exact h
  | several => trivial
  | one π ds =>
    obtain ⟨ℓ, e, h⟩ := h
    exact ⟨ℓ, e, fun _ => h⟩

theorem origin_moves_strict {Φ' Φ : Frame} {a b : Origin} (h : OriginMoves P σ Φ' Φ a b) :
    OriginMovesT P σ ⊤ ⊤ Φ' Φ a b := by
  cases h with
  | none => exact .none
  | one s e => exact .one s fun _ => ⟨trusts_top _, e⟩
  | several => exact .several

theorem measure_moves_strict {Φ' Φ : Frame} {a b : MeasureType} (h : MeasureMoves P σ Φ' Φ a b) :
    MeasureMovesT P σ ⊤ ⊤ Φ' Φ a b :=
  ⟨h.family, h.units, fun G => origin_moves_strict (h.origins G)⟩

theorem base_moves_strict {Φ' Φ : Frame} {a b : Base} (h : BaseMoves P σ Φ' Φ a b) :
    BaseMovesT P σ ⊤ ⊤ Φ' Φ a b := by
  cases h with
  | boolean => exact .boolean
  | scalar => exact .scalar
  | measure m => exact .measure (measure_moves_strict m)
  | rangeScalar => exact .rangeScalar
  | rangeMeasure m => exact .rangeMeasure (measure_moves_strict m)
  | inst s => exact .inst s
  | row e => exact .row e
  | index s => exact .index s
  | intermediate o => exact .intermediate fun G => origin_moves_strict (o G)

theorem moves_strict {Φ' Φ : Frame} {a b : Ty} (h : Moves P σ Φ' Φ a b) :
    MovesT P σ ⊤ ⊤ Φ' Φ a b := by
  cases h with
  | item h => exact .item (base_moves_strict h)
  | list h => exact .list (base_moves_strict h)

mutual

theorem item_strict {Φ : Frame} {v : Value} {E : Base} (h : ItemTyped P S σ Φ v E) :
    ItemT P S σ .strict ⊤ Φ v E :=
  match h with
  | .boolean => .boolean
  | .number => .number
  | .ratio => .ratio
  | .text => .text
  | .date => .date
  | .time => .time
  | .measure ds ascending reached typed declared within owned =>
    .measure ds ascending reached (fun x hx => thunk_strict (typed x hx)) declared within
      fun G => owned_strict (owned G)
  | .intermediate ds ascending typed owners within owned =>
    .intermediate ds ascending (fun x hx => thunk_strict (typed x hx)) owners within
      fun G => owned_strict (owned G)
  | .range a b => .range (item_strict a) (item_strict b)
  | .instance i d => .instance (.spec rfl i) d
  | .row e i => .row e (.spec rfl i)
  | .index length sortable distinct typed among parts =>
    .index length sortable distinct (fun e he => .spec rfl (typed e he)) among parts
termination_by structural h

theorem value_strict {Φ : Frame} {v : Value} {T : Ty} (h : ValueTyped P S σ Φ v T) :
    ValueT P S σ .strict ⊤ Φ v T :=
  match h with
  | .item h => .item (item_strict h)
  | .list length typed => .list length fun ℓ hℓ => thunk_strict (typed ℓ hℓ)
termination_by structural h

theorem thunk_strict {Φ : Frame} {ℓ : Thunk} {T : Ty} (h : ThunkTyped P S σ Φ ℓ T) :
    ThunkT P S σ .strict ⊤ Φ ℓ T :=
  match h with
  | .ready h => .ready (fun e => nomatch e) (value_strict h)
  | .term frame typed native moves =>
    .term (frame_strict frame) typed native (moves_strict moves)
  | .veto frame => .veto (frame_strict frame)
termination_by structural h

theorem frame_strict {Φ : Frame} {Γ : Scope} (h : FrameTyped P S σ Φ Γ) :
    FrameT P S σ .strict ⊤ Φ Γ :=
  match h with
  | .root => .root
  | .mk instanced defined length typed formed =>
    .mk (.spec rfl instanced) defined length
      (fun k ℓ T hk hT => thunk_strict (typed k ℓ T hk hT))
      (fun _ _ => .mk instanced defined length typed formed) (fun e => nomatch e)
  | .provider instanced defined length typed formed =>
    .provider (.spec rfl instanced) defined length
      (fun k ℓ T hk hT => thunk_strict (typed k ℓ T hk hT))
      (fun _ _ => .provider instanced defined length typed formed) (fun e => nomatch e)
termination_by structural h

end

/-! ## To the typing of `Specification` -/

theorem owned_spec {Φ : Frame} {o : Origin} {w : Option Thunk} (h : OwnedT P σ ⊤ Φ o w) :
    OwnedBy P σ Φ o w := by
  cases o with
  | none => exact h
  | several => trivial
  | one π ds =>
    obtain ⟨ℓ, e, h⟩ := h
    exact ⟨ℓ, e, h (trusts_top _)⟩

theorem origin_moves_spec {τ : ℕ∞} {Φ' Φ : Frame} {a b : Origin}
    (h : OriginMovesT P σ τ ⊤ Φ' Φ a b) : OriginMoves P σ Φ' Φ a b := by
  cases h with
  | none => exact .none
  | one s e => exact .one s (e (trusts_top _)).2
  | several => exact .several

theorem measure_moves_spec {τ : ℕ∞} {Φ' Φ : Frame} {a b : MeasureType}
    (h : MeasureMovesT P σ τ ⊤ Φ' Φ a b) : MeasureMoves P σ Φ' Φ a b :=
  ⟨h.family, h.units, fun G => origin_moves_spec (h.origins G)⟩

theorem base_moves_spec {τ : ℕ∞} {Φ' Φ : Frame} {a b : Base}
    (h : BaseMovesT P σ τ ⊤ Φ' Φ a b) : BaseMoves P σ Φ' Φ a b := by
  cases h with
  | boolean => exact .boolean
  | scalar => exact .scalar
  | measure m => exact .measure (measure_moves_spec m)
  | rangeScalar => exact .rangeScalar
  | rangeMeasure m => exact .rangeMeasure (measure_moves_spec m)
  | inst s => exact .inst s
  | row e => exact .row e
  | index s => exact .index s
  | intermediate o => exact .intermediate fun G => origin_moves_spec (o G)

theorem moves_spec {τ : ℕ∞} {Φ' Φ : Frame} {a b : Ty} (h : MovesT P σ τ ⊤ Φ' Φ a b) :
    Moves P σ Φ' Φ a b := by
  cases h with
  | item h => exact .item (base_moves_spec h)
  | list h => exact .list (base_moves_spec h)

mutual

theorem item_spec {τ : ℕ∞} {Φ : Frame} {v : Value} {E : Base} (h : ItemT P S σ .scoped τ Φ v E)
    (top : τ = ⊤) : ItemTyped P S σ Φ v E :=
  match h, top with
  | .boolean, _ => .boolean
  | .number, _ => .number
  | .ratio, _ => .ratio
  | .text, _ => .text
  | .date, _ => .date
  | .time, _ => .time
  | .measure ds ascending reached typed declared within owned, top =>
    .measure ds ascending reached (fun x hx => thunk_spec (typed x hx) top) declared within
      fun G => owned_spec (top ▸ owned G)
  | .intermediate ds ascending typed owners within owned, top =>
    .intermediate ds ascending (fun x hx => thunk_spec (typed x hx) top) owners within
      fun G => owned_spec (top ▸ owned G)
  | .range a b, top => .range (item_spec a top) (item_spec b top)
  | .instance i d, _ => .instance (inst_spec i) d
  | .row e i, _ => .row e (inst_spec i)
  | .index length sortable distinct typed among parts, _ =>
    .index length sortable distinct (fun e he => inst_spec (typed e he)) among parts
termination_by structural h

theorem value_spec {τ : ℕ∞} {Φ : Frame} {v : Value} {T : Ty} (h : ValueT P S σ .scoped τ Φ v T)
    (top : τ = ⊤) : ValueTyped P S σ Φ v T :=
  match h, top with
  | .item h, top => .item (item_spec h top)
  | .list length typed, top => .list length fun ℓ hℓ => thunk_spec (typed ℓ hℓ) top
termination_by structural h

theorem thunk_spec {τ : ℕ∞} {Φ : Frame} {ℓ : Thunk} {T : Ty} (h : ThunkT P S σ .scoped τ Φ ℓ T)
    (top : τ = ⊤) : ThunkTyped P S σ Φ ℓ T :=
  match h, top with
  | .ready _ h, top => .ready (value_spec h top)
  | .term frame typed native moves, top =>
    .term (frame_spec frame) typed native (moves_spec (top ▸ moves))
  | .veto frame, _ => .veto (frame_spec frame)
termination_by structural h

theorem inst_spec {i : Instance} (h : InstT P S σ .scoped i) : InstanceTyped P S σ i :=
  match h with
  | .spec e _ => nomatch e
  | .root _ => .root
  | .applied _ frame typed native => .applied (frame_spec frame) typed native
  | .row j _ owner defined parameter open_ rows =>
    .row j (inst_spec owner) defined parameter open_ rows
termination_by structural h

theorem frame_spec {τ : ℕ∞} {Φ : Frame} {Γ : Scope} (h : FrameT P S σ .scoped τ Φ Γ) :
    FrameTyped P S σ Φ Γ :=
  match h with
  | .root => .root
  | .mk instanced defined length typed _ formed => by
    have top := (formed nofun).1
    have thunks := fun k ℓ T hk hT => thunk_spec (typed k ℓ T hk hT) top
    have binders := (formed nofun).2
    have owner := inst_spec instanced
    constructor <;> assumption
  | .provider instanced defined length typed _ formed => by
    have top := (formed nofun).1
    have thunks := fun k ℓ T hk hT => thunk_spec (typed k ℓ T hk hT) top
    have binders := (formed nofun).2
    have owner := inst_spec instanced
    constructor <;> assumption
termination_by structural h

end

end MeaningTypes

end Lemma.Meaning
